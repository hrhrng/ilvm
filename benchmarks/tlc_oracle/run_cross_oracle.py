#!/usr/bin/env python3
"""
ILVM vs. Official TLC (TLA+ v1.7.4 / TLC 2.19) Cross-Oracle Verification & Random Differential Fuzzer.

Provides a reproducible, zero-cherry-picking, CAV/SOSP-grade cross-verification harness with 3 pillars:
  1. Authoritative Repository Suite (all 15 examples + spec/cegar_verifier.ilvm, incl. buggy & k=2 & WF)
  2. Independent Hand-Written Native TLA+ Anchors (breaking same-author translator bias, incl. 3-node Raft)
  3. Deterministic Seeded Random Differential Fuzzer (`--seed` + `--count`) spanning 5 families:
       - F1: Stateful multi-checkpoint flows (params, let, if/else, Ambiguous(applied), Cancel, monotonic)
       - F2: Structured concurrency `quorum(k of n)` + partial-write heal
       - F3: Value model (`map`/`struct`/`option`/pure `fn`/`forall`/`exists`), `StaleRead`, `lease @clock`,
             `on sig while @cp` interrupts, `idempotent(key)`
       - F4: Liveness & Fairness torture (`None` / `Weak` / `Strong` / mixed, adversarial stall, stuttering)
       - F5: Multi-frame concurrency (`--concurrency 2`) + triple check (`ILVM k=2` vs `ILVM k=2 --por` vs `TLC k=2`)

Zero third-party Python dependencies (standard library only).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import glob
import hashlib
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, asdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
DEFAULT_TLC_JAR = HERE / ".tools" / "tla2tools.jar"
HW_DIR = HERE / "handwritten"
RESULTS_DIR = HERE / "results"


def resolve_ilvm_bin(explicit: str | None) -> Path:
    if explicit:
        p = Path(explicit).resolve()
        if p.is_file():
            return p
        raise SystemExit(f"error: --ilvm-bin not found: {p}")
    for cand in [
        Path(os.environ.get("CARGO_TARGET_DIR", "")) / "release" / "ilvm",
        Path("/Volumes/Media/cargo-target/shared/release/ilvm"),
        REPO_ROOT / "target" / "release" / "ilvm",
    ]:
        if str(cand) and cand.is_file():
            return cand
    raise SystemExit("error: release `ilvm` binary not found; build with `cargo build --release -p ilvm-cli`")


def resolve_java_bin(explicit: str | None) -> str:
    if explicit:
        return explicit
    for cand in [
        "/opt/homebrew/opt/openjdk/bin/java",
        "/usr/local/opt/openjdk/bin/java",
        "java",
    ]:
        try:
            r = subprocess.run([cand, "-version"], capture_output=True, text=True)
            if r.returncode == 0:
                return cand
        except FileNotFoundError:
            continue
    raise SystemExit("error: Java runtime not found; install OpenJDK")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_tlc(java_bin: str, tlc_jar: Path, tla_path: Path, cfg_path: Path, timeout_s: int = 30) -> dict:
    t0 = time.perf_counter()
    try:
        r = subprocess.run(
            [
                java_bin,
                "-XX:+UseParallelGC",
                "-Xmx512m",
                f"-Djava.io.tmpdir={tla_path.parent}",
                "-cp",
                str(tlc_jar),
                "tlc2.TLC",
                "-deadlock",
                "-workers",
                "1",
                "-cleanup",
                "-config",
                str(cfg_path),
                str(tla_path),
            ],
            cwd=str(tla_path.parent),
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        ms = (time.perf_counter() - t0) * 1000.0
        out = r.stdout + "\n" + r.stderr
    except subprocess.TimeoutExpired:
        return {
            "tag": "TIMEOUT",
            "states": -1,
            "ms": (time.perf_counter() - t0) * 1000.0,
            "error_snippet": "TLC timed out",
        }

    all_m = re.findall(r"([\d,]+) distinct states found", out)
    states = int(all_m[-1].replace(",", "")) if all_m else -1

    if "Model checking completed. No error has been found." in out:
        tag = "OK"
    elif m := re.search(r"Error: Invariant (\S+) is violated", out):
        tag = f"INV:{m.group(1)}"
    elif "Error: Action property CALM_MONOTONIC is violated" in out:
        tag = "INV:CALM_MONOTONIC"
    elif "Error: Temporal properties were violated" in out:
        tag = "LIVE_FAIL"
    elif "Semantic errors:" in out or "Parsing or semantic analysis failed" in out:
        tag = "SANY_ERR"
    else:
        tag = f"ERR({r.returncode})"

    err_snip = ""
    if tag not in ("OK", "LIVE_FAIL") and not tag.startswith("INV:"):
        for ln in out.splitlines():
            if any(
                k in ln
                for k in (
                    "Error:",
                    "Unknown operator",
                    "Semantic",
                    "Encountered",
                    "Attempted",
                    "Exception",
                    "Parsing",
                )
            ):
                err_snip = ln.strip()[:160]
                break

    return {"tag": tag, "states": states, "ms": round(ms, 1), "error_snippet": err_snip}


def run_ilvm_check(
    ilvm_bin: Path, spec_path: Path, extra_args: list[str], emit_tla_dir: Path | None = None
) -> dict:
    cmd = [str(ilvm_bin), "check", str(spec_path), "--format", "json"] + list(extra_args)
    if emit_tla_dir is not None:
        cmd += ["--emit-tla", str(emit_tla_dir)]
    t0 = time.perf_counter()
    r = subprocess.run(cmd, capture_output=True, text=True)
    ms = (time.perf_counter() - t0) * 1000.0
    if not r.stdout.strip().startswith("{"):
        return {
            "tag": f"COMPILE_ERR({r.returncode})",
            "states": -1,
            "truncated": False,
            "ms": round(ms, 1),
            "stderr": (r.stderr or r.stdout).strip()[:200],
        }
    j = json.loads(r.stdout)
    if j["status"] == "OK":
        tag = "OK"
    elif j.get("violation"):
        tag = f"INV:{j['violation']['invariant_id']}"
    elif j.get("liveness_violation"):
        tag = f"LIVE:{j['liveness_violation']['property_id']}|{j['liveness_violation']['kind']}"
    else:
        tag = "FAIL"
    return {
        "tag": tag,
        "states": j.get("states_explored", -1),
        "truncated": bool(j.get("truncated", False)),
        "ms": round(ms, 1),
        "stderr": "",
    }


def run_ilvm_cluster_check(
    ilvm_bin: Path, spec_path: Path, extra_args: list[str], emit_tla_dir: Path | None = None
) -> dict:
    cmd = [str(ilvm_bin), "cluster-check", str(spec_path), "--format", "json"] + list(extra_args)
    if emit_tla_dir is not None:
        cmd += ["--emit-tla", str(emit_tla_dir)]
    t0 = time.perf_counter()
    r = subprocess.run(cmd, capture_output=True, text=True)
    ms = (time.perf_counter() - t0) * 1000.0
    if not r.stdout.strip().startswith("{"):
        return {
            "tag": f"COMPILE_ERR({r.returncode})",
            "states": -1,
            "truncated": False,
            "ms": round(ms, 1),
            "stderr": (r.stderr or r.stdout).strip()[:200],
        }
    j = json.loads(r.stdout)
    if j["status"] == "OK":
        tag = "OK"
    elif j.get("violation"):
        tag = f"INV:{j['violation']['invariant_id']}"
    elif j.get("liveness_violation"):
        tag = f"LIVE:{j['liveness_violation']['property_id']}|{j['liveness_violation']['kind']}"
    else:
        tag = "FAIL"
    return {
        "tag": tag,
        "states": j.get("states_explored", -1),
        "truncated": bool(j.get("truncated", False)),
        "ms": round(ms, 1),
        "stderr": "",
    }


def verdicts_agree(ilvm_tag: str, tlc_tag: str, allow_any_safety_id: bool = False) -> bool:
    if ilvm_tag == "OK" and tlc_tag == "OK":
        return True
    if ilvm_tag.startswith("INV:") and tlc_tag.startswith("INV:"):
        return True if allow_any_safety_id else (ilvm_tag == tlc_tag)
    if ilvm_tag.startswith("LIVE:") and tlc_tag == "LIVE_FAIL":
        return True
    return False


# =============================================================================
# Pillar 1: Authoritative Repo Examples & Spec Suite
# =============================================================================

def run_pillar1_examples(ilvm_bin: Path, java_bin: str, tlc_jar: Path, workers: int) -> list[dict]:
    cases = [
        (s, [])
        for s in sorted(glob.glob(str(REPO_ROOT / "examples/*.ilvm")) + [str(REPO_ROOT / "spec/cegar_verifier.ilvm")])
        if not s.endswith("distributed_leader_lease.ilvm")
    ]
    cases.append((str(REPO_ROOT / "examples/async_close_race.ilvm"), ["--concurrency", "2"]))
    cases.append((str(REPO_ROOT / "examples/liveness_retry_ok.ilvm"), ["--fairness", "weak"]))

    def check_one(item: tuple[str, list[str]]) -> dict:
        spec_str, extra = item
        spec_p = Path(spec_str)
        rel = str(spec_p.relative_to(REPO_ROOT))
        label = rel + (" " + " ".join(extra) if extra else "")
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            iv = run_ilvm_check(ilvm_bin, spec_p, extra, emit_tla_dir=td_p)
            tla_files = list(td_p.glob("*.tla"))
            if not tla_files:
                return {"label": label, "match": False, "ilvm": iv, "tlc": {"tag": "NO_TLA", "states": -1}}
            tla = tla_files[0]
            cfg = tla.with_suffix(".cfg")
            tv = run_tlc(java_bin, tlc_jar, tla, cfg)
        v_ok = verdicts_agree(iv["tag"], tv["tag"], allow_any_safety_id=False)
        s_ok = (iv["states"] == tv["states"]) if (iv["tag"] == "OK" or iv["tag"].startswith("LIVE:")) else True
        return {
            "label": label,
            "match": v_ok and s_ok,
            "verdict_match": v_ok,
            "state_match": s_ok,
            "ilvm": iv,
            "tlc": tv,
        }

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        results = list(ex.map(check_one, cases))

    # Authoritative Cluster Cases (triple-check: ILVM(S_3 sym) vs ILVM(no-sym) vs Official TLC 2.19)
    raft_path = REPO_ROOT / "examples/distributed_leader_lease.ilvm"
    raft_safe_src = raft_path.read_text()
    raft_vol_src = raft_safe_src.replace("durable term, voted_in_term;", "durable term;")
    cluster_cases = [
        ("examples/distributed_leader_lease.ilvm [cluster-check safe, S_3 sym vs no-sym vs TLC]", raft_safe_src, ["--no-dup", "--no-partition"]),
        ("examples/distributed_leader_lease.ilvm [cluster-check volatile split-brain]", raft_vol_src, ["--no-dup", "--no-partition"]),
    ]
    for label, src_text, cextra in cluster_cases:
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            sp = td_p / "cluster_case.ilvm"
            sp.write_text(src_text)
            tla_dir = td_p / "tla"
            tla_dir.mkdir()
            iv_sym = run_ilvm_cluster_check(ilvm_bin, sp, cextra)
            iv_nosym = run_ilvm_cluster_check(ilvm_bin, sp, cextra + ["--no-symmetry"], emit_tla_dir=tla_dir)
            tla_files = list(tla_dir.glob("*.tla"))
            if not tla_files:
                results.append({"label": label, "match": False, "ilvm": iv_nosym, "tlc": {"tag": "NO_TLA", "states": -1, "ms": 0.0}})
                continue
            tla = tla_files[0]
            cfg = tla.with_suffix(".cfg")
            tv = run_tlc(java_bin, tlc_jar, tla, cfg, timeout_s=45)
        v_ok = (
            verdicts_agree(iv_nosym["tag"], tv["tag"], allow_any_safety_id=False)
            and verdicts_agree(iv_sym["tag"], tv["tag"], allow_any_safety_id=False)
        )
        s_ok = (iv_nosym["states"] == tv["states"]) if (iv_nosym["tag"] == "OK" or iv_nosym["tag"].startswith("LIVE:")) else True
        results.append({
            "label": label,
            "match": v_ok and s_ok,
            "verdict_match": v_ok,
            "state_match": s_ok,
            "ilvm": iv_nosym,
            "ilvm_sym": iv_sym,
            "tlc": tv,
        })
    return results


# =============================================================================
# Pillar 2: Independent Hand-Written Native TLA+ Anchors
# =============================================================================

def run_pillar2_handwritten(ilvm_bin: Path, java_bin: str, tlc_jar: Path) -> list[dict]:
    def eval_hw_tlc(tla_name: str, cfg_text: str) -> dict:
        src_tla = HW_DIR / tla_name
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            dst_tla = td_p / tla_name
            dst_tla.write_text(src_tla.read_text())
            cfg_p = td_p / "model.cfg"
            cfg_p.write_text(cfg_text)
            return run_tlc(java_bin, tlc_jar, dst_tla, cfg_p)

    def eval_ilvm_inline(src: str, subcmd: str = "check", extra: list[str] | None = None) -> dict:
        with tempfile.NamedTemporaryFile("w", suffix=".ilvm", delete=False) as f:
            f.write(src)
            p = Path(f.name)
        try:
            cmd = [str(ilvm_bin), subcmd, str(p), "--format", "json"] + (extra or [])
            t0 = time.perf_counter()
            r = subprocess.run(cmd, capture_output=True, text=True)
            ms = (time.perf_counter() - t0) * 1000.0
            j = json.loads(r.stdout)
            if j["status"] == "OK":
                tag = "OK"
            elif j.get("violation"):
                tag = f"INV:{j['violation']['invariant_id']}"
            elif j.get("liveness_violation"):
                tag = f"LIVE:{j['liveness_violation']['kind']}"
            else:
                tag = "FAIL"
            return {"tag": tag, "states": j.get("states_explored", -1), "truncated": bool(j.get("truncated", False)), "ms": round(ms, 1)}
        finally:
            p.unlink(missing_ok=True)

    raft_safe = (REPO_ROOT / "examples/distributed_leader_lease.ilvm").read_text()
    raft_volatile = raft_safe.replace("durable term, voted_in_term;", "durable term;")
    stall_ilvm = """
module adv_stall version 1
type LeaseState = enum { Valid, Uncertain, Expired }
state S { lease lease_st: LeaseState = Valid, done: bool = false }
effects { readonly noop() -> (); }
eventually LIVE_DONE "must finish without relying on clock expiry" { done == true }
flow finish() requires lease_st == Expired && done == false { done = true; }
"""
    stutter_ilvm = """
module stutter_self_loop version 1
state S { ready: bool = false, done: bool = false }
effects { readonly noop() -> (); }
eventually LIVE_DONE "must finish under SF even when finish() is a no-op if !ready" { done == true }
flow toggle() requires done == false {
  if ready == false { ready = true; } else { ready = false; }
}
flow finish() requires done == false {
  if ready == true { done = true; }
}
"""
    specs = [
        (
            "HW-01a Sandbox Migrate (Safe)",
            run_ilvm_check(ilvm_bin, REPO_ROOT / "examples/sandbox_migrate_v1.ilvm", []),
            eval_hw_tlc("hw_sandbox_migrate.tla", "SPECIFICATION Spec\nCONSTANT BUGGY_ORDER = FALSE\nINVARIANT INV_S1\nINVARIANT INV_S2\nPROPERTY CALM_MONOTONIC\n"),
        ),
        (
            "HW-01b Sandbox Migrate (Buggy order)",
            run_ilvm_check(ilvm_bin, REPO_ROOT / "examples/sandbox_migrate_v1_buggy.ilvm", []),
            eval_hw_tlc("hw_sandbox_migrate.tla", "SPECIFICATION Spec\nCONSTANT BUGGY_ORDER = TRUE\nINVARIANT INV_S1\nINVARIANT INV_S2\nPROPERTY CALM_MONOTONIC\n"),
        ),
        (
            "HW-02a Async Close Race (k=1)",
            run_ilvm_check(ilvm_bin, REPO_ROOT / "examples/async_close_race.ilvm", []),
            eval_hw_tlc("hw_async_close_race.tla", "SPECIFICATION Spec\nCONSTANT MAX_CONC = 1\nINVARIANT INV_NO_ZOMBIE_CONN\n"),
        ),
        (
            "HW-02b Async Close Race (k=2)",
            run_ilvm_check(ilvm_bin, REPO_ROOT / "examples/async_close_race.ilvm", ["--concurrency", "2"]),
            eval_hw_tlc("hw_async_close_race.tla", "SPECIFICATION Spec\nCONSTANT MAX_CONC = 2\nINVARIANT INV_NO_ZOMBIE_CONN\n"),
        ),
        (
            "HW-03a Raft 3-Node (Durable vote, S_3 sym)",
            eval_ilvm_inline(raft_safe, subcmd="cluster-check", extra=["--no-dup", "--no-partition"]),
            eval_hw_tlc("hw_raft_3node_election.tla", "SPECIFICATION Spec\nCONSTANT DURABLE_VOTE = TRUE\nINVARIANT INV_ONE_LEADER_T1\nINVARIANT INV_LEADER_HAS_TERM\n"),
        ),
        (
            "HW-03b Raft 3-Node (Durable vote, raw no-sym)",
            eval_ilvm_inline(raft_safe, subcmd="cluster-check", extra=["--no-dup", "--no-partition", "--no-symmetry"]),
            eval_hw_tlc("hw_raft_3node_election.tla", "SPECIFICATION Spec\nCONSTANT DURABLE_VOTE = TRUE\nINVARIANT INV_ONE_LEADER_T1\nINVARIANT INV_LEADER_HAS_TERM\n"),
        ),
        (
            "HW-03c Raft 3-Node (Volatile vote split-brain)",
            eval_ilvm_inline(raft_volatile, subcmd="cluster-check", extra=["--no-dup", "--no-partition"]),
            eval_hw_tlc("hw_raft_3node_election.tla", "SPECIFICATION Spec\nCONSTANT DURABLE_VOTE = FALSE\nINVARIANT INV_ONE_LEADER_T1\nINVARIANT INV_LEADER_HAS_TERM\n"),
        ),
        (
            "HW-04a Liveness Bug L1: Adversarial-Only Stall (SF)",
            eval_ilvm_inline(stall_ilvm, extra=["--fairness", "strong"]),
            eval_hw_tlc("hw_liveness_subtleties.tla", "SPECIFICATION SpecSF\nCONSTANT MODE = \"stall\"\nPROPERTY LIVE_DONE\n"),
        ),
        (
            "HW-04b Liveness Bug L2: Stuttering Self-Loop (WF)",
            eval_ilvm_inline(stutter_ilvm, extra=["--fairness", "weak"]),
            eval_hw_tlc("hw_liveness_subtleties.tla", "SPECIFICATION SpecWF\nCONSTANT MODE = \"stutter\"\nPROPERTY LIVE_DONE\n"),
        ),
        (
            "HW-04c Liveness Bug L2: Stuttering Self-Loop (SF)",
            eval_ilvm_inline(stutter_ilvm, extra=["--fairness", "strong"]),
            eval_hw_tlc("hw_liveness_subtleties.tla", "SPECIFICATION SpecSF\nCONSTANT MODE = \"stutter\"\nPROPERTY LIVE_DONE\n"),
        ),
    ]
    results = []
    for name, iv, tv in specs:
        v_ok = verdicts_agree(iv["tag"], tv["tag"], allow_any_safety_id=False)
        results.append({"label": name, "match": v_ok, "ilvm": iv, "tlc": tv})
    return results


# =============================================================================
# Pillar 3: Deterministic Seeded Random ILVM Program Generator (5 Families)
# =============================================================================

@dataclass
class FuzzSpec:
    case_id: str
    family: str
    features: list[str]
    src: str
    extra_args: list[str]
    check_por: bool = False


def gen_f1_stateful_fault(rng: random.Random, idx: int) -> FuzzSpec:
    """Multi-stage stateful flows with params, let, if/else, Ambiguous(applied), Cancel, monotonic."""
    mod = f"fuzz_f1_{idx}"
    use_params = rng.random() < 0.7
    use_idemp = rng.random() < 0.4
    inject_ambig_bug = rng.random() < 0.35
    inject_mono_bug = (not inject_ambig_bug) and (rng.random() < 0.25)
    inject_fence_bug = (not inject_ambig_bug and not inject_mono_bug) and (rng.random() < 0.25)
    use_ret_bind = rng.random() < 0.5
    max_u64 = rng.choice([2, 3])
    use_liveness = rng.random() < 0.45

    features = ["enum", "set", "monotonic", "if_else", "ambiguous_applied", "cancel_applied"]
    if use_params:
        features.append("flow_params")
    if use_idemp:
        features.append("idempotent")
    if use_ret_bind:
        features.append("cp_bind")
    if use_liveness:
        features.append("liveness_sf")

    idemp_mod = "idempotent(op_id) " if use_idemp else ""
    ret_eff = "mutating acquire(n: Node, op_id: u64) -> bool apply { active.insert(n); };" if use_ret_bind else "mutating acquire(n: Node, op_id: u64) -> () apply { active.insert(n); };"
    if use_idemp:
        ret_eff = ret_eff.replace("mutating ", f"mutating {idemp_mod}")

    param_sig = "target: Node" if use_params else ""
    if inject_mono_bug:
        param_sig = "target: Node, next_ep: u64" if use_params else "next_ep: u64"
    req_clause = "phase == Ready && target != cur" if use_params else "phase == Ready"
    tgt_expr = "target" if use_params else "N2"

    # Build flow body with deliberate random bug or clean protocol
    step1_block = f"""
  @cp_rel
  perform release(prev) on {{
    Rejected => {{
      if active.contains(prev) {{
        phase = Ready;
      }} else {{
        phase = Recover;
      }}
      return Err("rel_rej");
    }}
    Ambiguous => {{
      phase = Recover;
      return Err("rel_amb");
    }}
  }};
"""
    if inject_fence_bug:
        # Skip release before acquire -> violates INV_AT_MOST_ONE!
        step1_block = ""

    amb_handler = (
        "phase = Ready; return Err(\"amb_bad\");"
        if inject_ambig_bug
        else "phase = Recover; return Err(\"amb_safe\");"
    )
    bind_prefix = "let ok_flag = " if use_ret_bind else ""
    after_bind = """
  if !ok_flag {
    if active.contains(next_n) {
      phase = Recover;
    } else {
      phase = Ready;
    }
    return Err("ret_false");
  }
""" if use_ret_bind else ""

    # Runtime monotonic regression (passes static validator because `next_ep` is a u64 param in {1,2}
    # while `epoch` starts at 2, triggering runtime CALM_MONOTONIC in both ILVM BFS and TLC!)
    init_epoch = 2 if inject_mono_bug else 1
    mono_stmt = "epoch = next_ep;" if inject_mono_bug else "epoch = epoch + 1;"
    if inject_mono_bug:
        max_u64 = 3
        features.append("runtime_calm_monotonic_bug")
    liveness_block = """
eventually LIVE_RECOVER "Recover eventually returns to Ready" {
  phase == Recover ~> phase == Ready
}
""" if use_liveness else ""

    src = f"""
module {mod} version 1
type Node = enum {{ N1, N2 }}
type Phase = enum {{ Ready, Busy, Recover }}
state S {{
  phase: Phase = Ready,
  cur: Node = N1,
  active: set<Node> = {{N1}},
  monotonic epoch: u64 = {init_epoch},
}}
effects {{
  mutating release(n: Node) -> () apply {{ active.remove(n); }};
  {ret_eff}
  mutating reset_all(n: Node) -> () apply {{ active = {{n}}; }};
}}
invariant INV_AT_MOST_ONE "at most one node active" {{
  active.len() <= 1
}}
invariant INV_READY_HAS_CUR "Ready implies cur is active" {{
  phase == Ready => (active.contains(cur) && active.len() == 1)
}}
{liveness_block}
flow step({param_sig}) requires {req_clause} && epoch < {max_u64} {{
  let prev = cur;
  let next_n = {tgt_expr};
  phase = Busy;
  {mono_stmt}
  {step1_block}
  @cp_acq
  {bind_prefix}perform acquire(next_n, epoch) on {{
    Rejected => {{
      if active.contains(prev) && active.len() == 1 {{
        phase = Ready;
      }} else {{
        phase = Recover;
      }}
      return Err("acq_rej");
    }}
    Ambiguous => {{
      {amb_handler}
    }}
  }};
  {after_bind}
  cur = next_n;
  phase = Ready;
  return Ok();
}}
flow heal() requires phase == Recover {{
  @cp_heal
  perform reset_all(cur) on {{
    Rejected | Ambiguous => {{ return Err("retry_heal"); }}
  }};
  phase = Ready;
  return Ok();
}}
"""
    return FuzzSpec(
        case_id=f"F1-{idx:03d}",
        family="F1_stateful_faults",
        features=features,
        src=src,
        extra_args=["--max-u64", str(max_u64)],
    )


def gen_f2_quorum(rng: random.Random, idx: int) -> FuzzSpec:
    """Structured concurrency quorum(k of n) with partial writes, heal, and optional liveness."""
    mod = f"fuzz_f2_{idx}"
    k, n = rng.choice([(1, 2), (2, 2), (2, 3)])
    identical_branches = (n == 2) and (rng.random() < 0.35)
    inject_orphan_bug = rng.random() < 0.35
    inject_quorum_inv_bug = (not inject_orphan_bug) and (rng.random() < 0.25)
    use_liveness = rng.random() < 0.55

    features = [f"quorum_{k}_of_{n}", "set", "ambiguous_applied", "cancel_applied"]
    if identical_branches:
        features.append("quorum_sym_dedup")
    if use_liveness:
        features.append("liveness_sf")

    if identical_branches:
        branch_lines = "    perform write_d(D1);\n    perform write_d(D1);"
        inv_quorum = "phase == Done => disks.contains(D1)"
    else:
        ds = ["D1", "D2", "D3"][:n]
        branch_lines = "\n".join(f"    perform write_d({d});" for d in ds)
        req_len = k + 1 if inject_quorum_inv_bug else k
        inv_quorum = f"phase == Done => disks.len() >= {req_len}"

    fail_phase = "Idle" if inject_orphan_bug else "Heal"
    live_block = """
eventually LIVE_HEAL "Heal eventually returns to Idle" {
  phase == Heal ~> phase == Idle
}
""" if use_liveness else ""

    src = f"""
module {mod} version 1
type Disk = enum {{ D1, D2, D3 }}
type Phase = enum {{ Idle, Writing, Done, Heal }}
state Q {{
  phase: Phase = Idle,
  disks: set<Disk> = {{}},
  monotonic gen: u64 = 0,
}}
effects {{
  mutating write_d(d: Disk) -> () apply {{ disks.insert(d); }};
  mutating wipe_d() -> () apply {{ disks = {{}}; }};
}}
invariant INV_Q_DURABLE "Done satisfies quorum durability" {{
  {inv_quorum}
}}
invariant INV_IDLE_CLEAN "Idle has zero leaked disks" {{
  phase == Idle => disks.len() == 0
}}
{live_block}
flow run_q() requires phase == Idle && gen < 2 {{
  phase = Writing;
  gen = gen + 1;
  @cp_q
  quorum({k} of {n}) {{
{branch_lines}
  }} on {{
    QuorumMet => {{
      phase = Done;
      return Ok();
    }}
    QuorumFailed | Ambiguous => {{
      phase = {fail_phase};
      return Err("q_fail");
    }}
  }};
}}
flow do_heal() requires phase == Heal {{
  @cp_h
  perform wipe_d() on {{
    Rejected | Ambiguous => {{ return Err("retry"); }}
  }};
  phase = Idle;
  return Ok();
}}
"""
    return FuzzSpec(
        case_id=f"F2-{idx:03d}",
        family="F2_quorum",
        features=features,
        src=src,
        extra_args=["--max-u64", "2"],
    )


def gen_f3_value_stale_lease_interrupt(rng: random.Random, idx: int) -> FuzzSpec:
    """StaleRead, lease @clock, interrupt, map, struct, option, pure fn, forall/exists, secret."""
    mod = f"fuzz_f3_{idx}"
    sub = rng.choice(["stale", "lease", "map_interrupt"])
    inject_bug = rng.random() < 0.45

    if sub == "stale":
        features = ["stale_read", "enum", "if_else", "cp_bind"]
        # Buggy: trusts stale cache `cached_live == true` without fencing; Safe: checks authoritative `deleted == false`
        write_guard = "cached_live == true" if inject_bug else "(cached_live == true && deleted == false)"
        src = f"""
module {mod} version 1
type Phase = enum {{ Open, Checking, Deleted }}
state CacheCtrl {{
  phase: Phase = Open,
  deleted: bool = false,
  wrote_after_del: bool = false,
}}
effects {{
  readonly stale_allowed read_live(cur: bool) -> bool;
  mutating do_write() -> ();
}}
invariant INV_NO_STALE_WRITE "never write after deletion" {{
  !wrote_after_del
}}
flow mark_deleted() requires phase == Open {{
  deleted = true;
  phase = Deleted;
}}
flow try_write() requires phase == Open || phase == Deleted {{
  let snap = !deleted;
  @cp_read
  let cached_live = perform read_live(snap) on {{
    Rejected | Ambiguous => {{ return Err("read_err"); }}
  }};
  if {write_guard} {{
    if deleted == true {{
      wrote_after_del = true;
    }}
    @cp_wr
    perform do_write() on {{
      Rejected | Ambiguous => {{ return Err("wr_err"); }}
    }};
  }}
  return Ok();
}}
"""
        return FuzzSpec(f"F3-{idx:03d}", "F3_primitives", features, src, ["--max-u64", "2"])

    if sub == "lease":
        features = ["lease_clock", "enum", "option", "if_else"]
        # Buggy: allows write when lease is Uncertain; Safe: requires lease == Valid before AND re-checks on commit
        req_lease = "lease_st != Expired" if inject_bug else "lease_st == Valid"
        post_guard = "lease_st != Expired" if inject_bug else "lease_st == Valid"
        src = f"""
module {mod} version 1
type LeaseState = enum {{ Valid, Uncertain, Expired }}
type Tag = enum {{ T1, T2 }}
state LeasedWriter {{
  lease lease_st: LeaseState = Valid,
  last_tag: option<Tag> = None,
  unsafe_commit: bool = false,
}}
effects {{
  mutating write_remote() -> ();
}}
invariant INV_LEASE_SAFE "never commit without Valid lease" {{
  !unsafe_commit
}}
flow write_op(t: Tag) requires {req_lease} {{
  @cp_w
  perform write_remote() on {{
    Rejected | Ambiguous => {{ return Err("w_fail"); }}
  }};
  if {post_guard} {{
    if lease_st != Valid {{
      unsafe_commit = true;
    }}
    last_tag = Some(t);
  }}
  return Ok();
}}
flow renew() requires lease_st != Valid {{
  lease_st = Valid;
}}
"""
        return FuzzSpec(f"F3-{idx:03d}", "F3_primitives", features, src, ["--max-u64", "2"])

    # map + struct + pure fn + forall + exists + secret + typed Rejected(code) + interrupt
    features = ["map", "struct", "pure_fn", "forall", "exists", "secret", "typed_rejected", "interrupt", "liveness_sf"]
    intr_clean = "" if inject_bug else "records = {};"
    src = f"""
module {mod} version 1
type Role = enum {{ Viewer, Admin }}
type Key = enum {{ KRead, KWrite }}
type Val = enum {{ VOk, VErr }}
type ErrCode = enum {{ Retryable, Fatal }}
type Phase = enum {{ Idle, Running, Cancelled, Failed }}
type Meta = struct {{ role: Role, seq: u64 }}
fn allowed(r: Role, k: Key) -> bool {{
  if k == KRead {{ true }} else {{ r == Admin }}
}}
state Svc {{
  phase: Phase = Idle,
  role: Role = Viewer,
  tok: secret<string> = secret("s"),
  records: map<Key, Val> = {{}},
  meta: Meta = Meta {{ role: Viewer, seq: 0 }},
  monotonic seq: u64 = 0,
}}
effects {{
  mutating exec_k(k: Key, t: secret<string>) -> ()
    rejects ErrCode
    apply {{ records.insert(k, VOk); }};
}}
invariant INV_POLICY "all recorded keys allowed by pure policy" {{
  forall k in records : allowed(role, k)
}}
invariant INV_CANCEL_EMPTY "Cancelled leaves empty map" {{
  phase == Cancelled => records.len() == 0
}}
eventually LIVE_SETTLE "Running eventually settles" {{
  phase == Running ~> (phase == Idle || phase == Cancelled || phase == Failed)
}}
flow run(r: Role) requires phase == Idle && seq < 2 {{
  role = r;
  seq = seq + 1;
  phase = Running;
  @cp_exec
  perform exec_k(KRead, tok) on {{
    Rejected(code) => {{
      if code == Retryable {{
        phase = Idle;
        return Err("retry");
      }} else {{
        phase = Failed;
        return Err("fatal");
      }}
    }}
    Ambiguous => {{
      phase = Failed;
      return Err("amb");
    }}
  }};
  meta = Meta {{ role: role, seq: seq }};
  phase = Idle;
  return Ok();
}}
on abort_sig while @cp_exec {{
  {intr_clean}
  phase = Cancelled;
  return Err("aborted");
}}
"""
    return FuzzSpec(f"F3-{idx:03d}", "F3_primitives", features, src, ["--max-u64", "2"])


def gen_f4_liveness_fairness(rng: random.Random, idx: int) -> FuzzSpec:
    """Liveness & Fairness torture tests across None / Weak / Strong & mixed per-property fairness."""
    mod = f"fuzz_f4_{idx}"
    pattern = rng.choice([
        "retry_loop",
        "intermittent_toggle",
        "stuttering_noop",
        "adversarial_only_escape",
        "adversarial_stall",
        "livelock_trap",
        "deadlock_trap",
        "mixed_per_prop",
    ])
    fairness = rng.choice(["strong", "weak", "none"])

    if pattern == "retry_loop":
        features = ["liveness", f"fair_{fairness}", "retry_loop"]
        src = f"""
module {mod} version 1
type Phase = enum {{ Idle, Try, Done }}
state S {{ phase: Phase = Idle }}
effects {{ mutating io_op() -> (); }}
eventually LIVE_DONE "Try reaches Done" {{ phase == Try ~> phase == Done }}
flow go() requires phase == Idle || phase == Try {{
  phase = Try;
  @cp_io
  perform io_op() on {{
    Rejected | Ambiguous => {{ return Err("retry"); }}
  }};
  phase = Done;
}}
"""
        return FuzzSpec(f"F4-{idx:03d}", "F4_liveness", features, src, ["--fairness", fairness])

    if pattern == "intermittent_toggle":
        features = ["liveness", f"fair_{fairness}", "intermittent_esr"]
        src = f"""
module {mod} version 1
state S {{ up: bool = false, done: bool = false }}
effects {{ readonly noop() -> (); }}
eventually LIVE_ESR "eventually done" {{ done == true }}
flow flip() requires done == false {{
  if up == false {{ up = true; }} else {{ up = false; }}
}}
flow complete() requires up == true && done == false {{
  done = true;
}}
"""
        return FuzzSpec(f"F4-{idx:03d}", "F4_liveness", features, src, ["--fairness", fairness])

    if pattern == "stuttering_noop":
        # Tests Bug L2 fix: finish() is a no-op when !up; WF fails, SF passes!
        fmode = rng.choice(["weak", "strong"])
        features = ["liveness", f"fair_{fmode}", "stuttering_self_loop"]
        src = f"""
module {mod} version 1
state S {{ up: bool = false, done: bool = false }}
effects {{ readonly noop() -> (); }}
eventually LIVE_STUTTER "eventually done under <A>_vars" {{ done == true }}
flow flip() requires done == false {{
  if up == false {{ up = true; }} else {{ up = false; }}
}}
flow try_finish() requires done == false {{
  if up == true {{ done = true; }}
}}
"""
        return FuzzSpec(f"F4-{idx:03d}", "F4_liveness", features, src, ["--fairness", fmode])

    if pattern == "adversarial_only_escape":
        features = ["liveness", f"fair_{fairness}", "adversarial_escape"]
        src = f"""
module {mod} version 1
type P = enum {{ A, Done }}
state S {{ p: P = A }}
effects {{ readonly ping() -> (); }}
eventually LIVE_NO_ADV "must not rely on Rejected" {{ p == Done }}
flow loop() requires p == A {{
  @cp_p
  perform ping() on {{
    Rejected => {{ p = Done; return Err("only_err"); }}
    Ambiguous => {{ return Err("amb"); }}
  }};
  p = A;
}}
"""
        return FuzzSpec(f"F4-{idx:03d}", "F4_liveness", features, src, ["--fairness", fairness])

    if pattern == "adversarial_stall":
        # Tests Bug L1 fix: only @clock drift allows escaping Valid -> Expired -> Done!
        fmode = rng.choice(["weak", "strong"])
        features = ["liveness", f"fair_{fmode}", "adversarial_stall", "lease_clock"]
        src = f"""
module {mod} version 1
type LeaseState = enum {{ Valid, Uncertain, Expired }}
state S {{ lease ls: LeaseState = Valid, done: bool = false }}
effects {{ readonly noop() -> (); }}
eventually LIVE_NO_STALL "cannot stall waiting on clock expiry" {{ done == true }}
flow finish() requires ls == Expired && done == false {{ done = true; }}
"""
        return FuzzSpec(f"F4-{idx:03d}", "F4_liveness", features, src, ["--fairness", fmode])

    if pattern == "livelock_trap":
        features = ["liveness", f"fair_{fairness}", "livelock_scc"]
        src = f"""
module {mod} version 1
type P = enum {{ Init, TrapA, TrapB, Done }}
state S {{ p: P = Init }}
effects {{ readonly noop() -> (); }}
eventually LIVE_CONV "must reach Done" {{ p == Done }}
flow to_trap() requires p == Init {{ p = TrapA; }}
flow ab() requires p == TrapA {{ p = TrapB; }}
flow ba() requires p == TrapB {{ p = TrapA; }}
flow to_done() requires p == Init {{ p = Done; }}
"""
        return FuzzSpec(f"F4-{idx:03d}", "F4_liveness", features, src, ["--fairness", fairness])

    if pattern == "deadlock_trap":
        features = ["liveness", f"fair_{fairness}", "deadlock"]
        src = f"""
module {mod} version 1
type P = enum {{ Init, Stuck, Done }}
state S {{ p: P = Init }}
effects {{ readonly noop() -> (); }}
eventually LIVE_CONV "must reach Done" {{ p == Done }}
flow wedge() requires p == Init {{ p = Stuck; }}
flow finish() requires p == Init {{ p = Done; }}
"""
        return FuzzSpec(f"F4-{idx:03d}", "F4_liveness", features, src, ["--fairness", fairness])

    # mixed_per_prop
    wf_passes = rng.random() < 0.5
    features = ["liveness", "mixed_fairness", "fair_weak", "fair_strong"]
    if wf_passes:
        # Both WF and SF pass
        src = f"""
module {mod} version 1
type P = enum {{ Init, Mid, Done }}
state S {{ p: P = Init }}
effects {{ readonly noop() -> (); }}
eventually weak_fair LIVE_WF "WF passes" {{ p == Init ~> p == Mid }}
eventually strong_fair LIVE_SF "SF passes" {{ p == Mid ~> p == Done }}
flow step1() requires p == Init {{ p = Mid; }}
flow step2() requires p == Mid {{ p = Done; }}
"""
    else:
        # SF passes LIVE_SF, WF fails LIVE_WF
        src = f"""
module {mod} version 1
state S {{ up: bool = false, done: bool = false }}
effects {{ readonly noop() -> (); }}
eventually weak_fair LIVE_WF "WF fails on intermittent" {{ done == true }}
eventually strong_fair LIVE_SF "SF passes on intermittent" {{ done == true }}
flow flip() requires done == false {{
  if up == false {{ up = true; }} else {{ up = false; }}
}}
flow heal() requires up == true && done == false {{ done = true; }}
"""
    return FuzzSpec(f"F4-{idx:03d}", "F4_liveness", features, src, [])


def gen_f5_concurrent_por(rng: random.Random, idx: int) -> FuzzSpec:
    """Multi-frame concurrency (`--concurrency 2`) + POR soundness triple-check."""
    mod = f"fuzz_f5_{idx}"
    inject_race = rng.random() < 0.5
    add_independent_flow = rng.random() < 0.65
    use_apply = rng.random() < 0.45
    use_liveness = (not inject_race) and (rng.random() < 0.35)

    features = ["concurrency_2", "por_soundness", "if_else"]
    if add_independent_flow:
        features.append("por_independent_flow")
    if use_apply:
        features.append("cancel_applied")
    if use_liveness:
        features.append("liveness_sf")

    recheck = "" if inject_race else "if closed { return Err(\"raced_close\"); }"
    eff_decl = "mutating dial() -> () apply { dialed = true; };" if use_apply else "mutating dial() -> ();"
    extra_fields = "  dialed: bool = false,\n" if use_apply else ""
    indep_field = "  metric: u64 = 0,\n" if add_independent_flow else ""
    indep_flow = """
flow bump_metric() requires metric < 1 {
  metric = metric + 1;
}
""" if add_independent_flow else ""
    live_block = """
eventually LIVE_CLOSED_OR_CONN "connect eventually settles" {
  connecting == true ~> connecting == false
}
""" if use_liveness else ""

    src = f"""
module {mod} version 1
state AsyncConn {{
  closed: bool = false,
  connecting: bool = false,
  has_conn: bool = false,
{extra_fields}{indep_field}}}
effects {{
  {eff_decl}
}}
invariant INV_NO_ZOMBIE "closed never holds live conn" {{
  closed => !has_conn
}}
{live_block}
flow connect() {{
  if closed || connecting {{
    return Err("busy_or_closed");
  }}
  connecting = true;
  @await_dial
  perform dial() on {{
    Rejected | Ambiguous => {{
      connecting = false;
      return Err("dial_fail");
    }}
  }};
  connecting = false;
  {recheck}
  has_conn = true;
}}
flow close() requires !closed {{
  closed = true;
  has_conn = false;
}}
{indep_flow}
"""
    return FuzzSpec(
        case_id=f"F5-{idx:03d}",
        family="F5_concurrency_por",
        features=features,
        src=src,
        extra_args=["--concurrency", "2", "--max-u64", "2"],
        check_por=True,
    )


def gen_f6_wild_ast_graph(rng: random.Random, idx: int) -> FuzzSpec:
    """
    Unconstrained free-syntax random AST/CFG state machines combining:
      - enum, bool, u64 (+ saturating sub), optional monotonic u64
      - optional set, map, option, struct, pure fn + forall/exists
      - optional lease @clock, idempotent(key), rejects ErrCode, StaleRead, quorum(k of 2), interrupt
      - depth-2 nested if/else, let bindings, flow params, chained checkpoints
      - ~20% concurrency k=2 + POR triple-check
      - ~35% WF / SF / None / mixed liveness
    """
    mod = f"fuzz_f6_{idx}"
    use_k2 = rng.random() < 0.20
    use_quorum = (not use_k2) and (rng.random() < 0.16)
    use_mono = rng.random() < 0.25
    # Pick 1-2 extra rich state features while keeping TLC runtime bounded (<2s)
    extra_pool = ["set", "option", "struct", "lease"] if use_k2 else ["set", "map", "option", "struct", "lease"]
    chosen_rich = set(rng.sample(extra_pool, k=1 if use_k2 else rng.choice([0, 1, 2])))
    if use_quorum:
        chosen_rich.discard("map")
        chosen_rich.discard("lease")
    use_set = "set" in chosen_rich
    use_map = "map" in chosen_rich
    use_option = "option" in chosen_rich
    use_struct = "struct" in chosen_rich
    use_lease = "lease" in chosen_rich
    use_idemp = (not use_k2) and (not use_quorum) and (rng.random() < 0.22)
    use_rejects = (not use_quorum) and (rng.random() < 0.25)
    use_pure_fn = (use_set or use_map) and (rng.random() < 0.55)
    use_liveness = (not use_k2 or rng.random() < 0.4) and (rng.random() < 0.35)
    fairness = rng.choice(["strong", "weak", "none"])
    use_mixed_fair = use_liveness and (rng.random() < 0.20)
    max_u64 = 1 if (use_k2 or use_map) else 2

    features = ["wild_ast", "enum", "bool", "u64_saturating_sub", "nested_if"]
    if use_k2:
        features.extend(["concurrency_2", "por_soundness"])
    if use_quorum:
        features.append("quorum_wild")
    if use_mono:
        features.append("monotonic")
    if use_set:
        features.append("set")
    if use_map:
        features.append("map")
    if use_option:
        features.append("option")
    if use_struct:
        features.append("struct")
    if use_lease:
        features.append("lease_clock")
    if use_idemp:
        features.append("idempotent")
    if use_rejects:
        features.append("typed_rejected")
    if use_pure_fn:
        features.append("pure_fn_quant")
    if use_liveness:
        features.append("mixed_fairness" if use_mixed_fair else f"liveness_{fairness}")

    type_decls = [
        "type StateTag = enum { S0, S1, S2 }",
        "type Tag = enum { T1, T2 }",
    ]
    if use_lease:
        type_decls.append("type LeaseState = enum { Valid, Uncertain, Expired }")
    if use_rejects:
        type_decls.append("type ErrCode = enum { Retryable, Fatal }")
    if use_struct:
        type_decls.append("type Meta = struct { tag: Tag, n: u64 }")

    fn_decls = []
    if use_pure_fn:
        fn_decls.append(
            "fn allow_tag(t: Tag, f: bool) -> bool {\n  if t == T1 { true } else { f }\n}"
        )

    extra_fields = []
    if use_mono:
        extra_fields.append("  monotonic ver: u64 = 0,")
    if use_set:
        extra_fields.append("  tags: set<Tag> = {},")
    if use_map:
        extra_fields.append("  kv: map<Tag, StateTag> = {},")
    if use_option:
        extra_fields.append("  opt: option<Tag> = None,")
    if use_struct:
        extra_fields.append("  meta: Meta = Meta { tag: T1, n: 0 },")
    if use_lease:
        extra_fields.append("  lease ls: LeaseState = Valid,")

    # Random effect apply bodies
    eff1_apply = []
    if rng.random() < 0.65:
        eff1_apply.append(rng.choice(["flag = true;", "flag = false;", "cnt = cnt + 1;", "cnt = cnt - 1;"]))
    if use_set and rng.random() < 0.65:
        eff1_apply.append(rng.choice(["tags.insert(t);", "tags.remove(t);"]))
    if use_map and rng.random() < 0.65:
        eff1_apply.append(rng.choice(["kv.insert(t, S1);", "kv.remove(t);"]))
    if use_option and rng.random() < 0.45:
        eff1_apply.append(rng.choice(["opt = Some(t);", "opt = None;"]))
    eff1_apply_str = f" apply {{ {' '.join(eff1_apply)} }}" if eff1_apply else ""

    eff1_idemp = "idempotent(op_k) " if use_idemp else ""
    eff1_params = "t: Tag, op_k: u64" if use_idemp else "t: Tag"
    eff1_rejects = " rejects ErrCode" if use_rejects else ""

    eff2_stale = "stale_allowed " if rng.random() < 0.5 else ""
    if eff2_stale:
        features.append("stale_read")

    def rand_cond() -> str:
        cands = [
            "flag == true",
            "flag == false",
            "cnt == 0",
            "cnt >= 1",
            "st == S0",
            "st != S2",
        ]
        if use_mono:
            cands += ["ver == 0", f"ver < {max_u64}"]
        if use_set:
            cands += ["tags.contains(T1)", "tags.len() >= 1"]
        if use_map:
            cands += ["kv.contains_key(T1)", "kv.len() == 0"]
        if use_option:
            cands += ["opt == None", "opt == Some(T1)"]
        if use_struct:
            cands += ["meta.tag == T1", "meta.n == 0"]
        if use_lease:
            cands += ["ls == Valid", "ls != Expired"]
        a = rng.choice(cands)
        if rng.random() < 0.35:
            b = rng.choice(cands)
            op = rng.choice(["&&", "||"])
            return f"({a} {op} {b})"
        return a

    def rand_stmt(allow_early_ret: bool = False) -> str:
        cands = [
            "st = S0;",
            "st = S1;",
            "st = S2;",
            "flag = true;",
            "flag = false;",
            "flag = !flag;",
            "cnt = cnt + 1;",
            "cnt = cnt - 1;",
        ]
        if use_mono:
            cands.append("ver = ver + 1;")
        if use_set:
            cands += ["tags.insert(T1);", "tags.insert(T2);", "tags.remove(T1);", "tags = {};"]
        if use_map:
            cands += ["kv.insert(T1, S1);", "kv.insert(T2, S2);", "kv.remove(T1);", "kv = {};"]
        if use_option:
            cands += ["opt = Some(T1);", "opt = Some(T2);", "opt = None;"]
        if use_struct:
            cands += ["meta = Meta { tag: T1, n: cnt };", "meta = Meta { tag: T2, n: 1 };"]
        if use_lease:
            cands.append("ls = Valid;")
        if allow_early_ret and rng.random() < 0.18:
            return rng.choice(['return Ok();', 'return Err("early");'])
        return rng.choice(cands)

    def rand_block(depth: int = 0, allow_early_ret: bool = False) -> str:
        lines = []
        n_stmts = 1 if depth >= 1 else rng.randint(1, 2)
        for _ in range(n_stmts):
            if depth < 2 and rng.random() < (0.42 if depth == 0 else 0.25):
                then_b = rand_block(depth + 1, allow_early_ret=allow_early_ret)
                else_b = rand_block(depth + 1, allow_early_ret=allow_early_ret)
                lines.append(f"  if {rand_cond()} {{\n{then_b}\n  }} else {{\n{else_b}\n  }}")
            else:
                lines.append(f"  {rand_stmt(allow_early_ret=allow_early_ret)}")
        return "\n".join(lines)

    flows = []
    cp_labels_created: list[str] = []
    num_flows = 2 if use_k2 else rng.randint(2, 3)
    placed_quorum = False

    for fi in range(num_flows):
        has_cp = (fi == 0) or (not use_k2 and rng.random() < 0.65)
        has_param = (not use_k2) and (rng.random() < 0.35)
        psig = "p_t: Tag" if has_param else ""
        t_arg = "p_t" if has_param else rng.choice(["T1", "T2"])
        req = f" requires {rand_cond()}" if rng.random() < 0.72 else ""
        let_line = f"  let saved_flag = flag;\n" if rng.random() < 0.4 else ""
        body_pre = let_line + rand_block(0, allow_early_ret=not has_cp)
        eff1_call_args = f"{t_arg}, cnt" if use_idemp else t_arg

        cp_body = ""
        if has_cp:
            if use_quorum and not placed_quorum:
                placed_quorum = True
                qk = rng.choice([1, 2])
                cp_body = f"""
  @cp_{fi}
  quorum({qk} of 2) {{
    perform eff_mut(T1);
    perform eff_mut(T2);
  }} on {{
    QuorumMet => {{
{rand_block(1)}
      return Ok();
    }}
    QuorumFailed | Ambiguous => {{
{rand_block(1)}
      return Err("q_fail");
    }}
  }};"""
            elif rng.random() < 0.68:
                cp_labels_created.append(f"cp_{fi}")
                if use_rejects:
                    rej_arm = f"""    Rejected(code) => {{
      if code == Retryable {{
{rand_block(1)}
        return Err("rej_retry");
      }} else {{
{rand_block(1)}
        return Err("rej_fatal");
      }}
    }}"""
                else:
                    rej_arm = f"""    Rejected => {{
{rand_block(1)}
      return Err("rej");
    }}"""
                cp_body = f"""
  @cp_{fi}
  perform eff_mut({eff1_call_args}) on {{
{rej_arm}
    Ambiguous => {{
{rand_block(1)}
      return Err("amb");
    }}
  }};
{rand_block(0)}"""
            else:
                cp_labels_created.append(f"cp_{fi}")
                cp_body = f"""
  @cp_{fi}
  let rv = perform eff_ro(flag) on {{
    Rejected | Ambiguous => {{
{rand_block(1)}
      return Err("ro_err");
    }}
  }};
  if rv == true {{
{rand_block(1)}
  }} else {{
{rand_block(1)}
  }}"""
        flows.append(f"flow f_{fi}({psig}){req} {{\n{body_pre}\n{cp_body}\n  return Ok();\n}}")

    # Optional interrupt on first non-quorum checkpoint
    intr_block = ""
    if cp_labels_created and (not use_k2) and rng.random() < 0.25:
        features.append("interrupt")
        intr_block = f"""
on abort_sig while @{cp_labels_created[0]} {{
{rand_block(1)}
  return Err("aborted");
}}
"""

    # Random safety invariant(s)
    inv_cands = [
        "st == S2 => flag == true",
        "cnt <= 2",
        "(st == S1 && flag) => cnt >= 1",
        "flag => st != S2",
    ]
    if use_set:
        inv_cands += ["tags.len() <= 1", "st == S0 => !tags.contains(T2)"]
        if use_pure_fn:
            inv_cands.append("forall t in tags : allow_tag(t, flag)")
    if use_map:
        inv_cands += ["st == S0 => kv.len() == 0"]
        if use_pure_fn:
            inv_cands.append("forall k in kv : allow_tag(k, flag)")
    if use_option:
        inv_cands.append("st == S0 => opt == None")
    if use_struct:
        inv_cands.append("st == S2 => meta.tag == T1")
    if use_lease:
        inv_cands.append("ls == Expired => st != S2")
    inv_expr = rng.choice(inv_cands)

    live_block = ""
    if use_liveness:
        l_expr1 = rng.choice(["st == S1 ~> st == S0", "st == S2", "flag == true ~> flag == false"])
        if use_mixed_fair:
            l_expr2 = rng.choice(["st == S0", "flag == false ~> flag == true"])
            live_block = f"""
eventually weak_fair LIVE_WF "random WF liveness" {{
  {l_expr1}
}}
eventually strong_fair LIVE_SF "random SF liveness" {{
  {l_expr2}
}}
"""
        else:
            live_block = f"""
eventually LIVE_RAND "random liveness property" {{
  {l_expr1}
}}
"""

    src = f"""
module {mod} version 1
{chr(10).join(type_decls)}
{chr(10).join(fn_decls)}
state Wild {{
  st: StateTag = S0,
  flag: bool = false,
  cnt: u64 = 0,
{chr(10).join(extra_fields)}
}}
effects {{
  mutating {eff1_idemp}eff_mut({eff1_params}) -> (){eff1_rejects}{eff1_apply_str};
  readonly {eff2_stale}eff_ro(b: bool) -> bool;
}}
invariant INV_RAND "random safety property" {{
  {inv_expr}
}}
{live_block}
{chr(10).join(flows)}
{intr_block}
"""
    extra = ["--max-u64", str(max_u64)]
    if use_k2:
        extra += ["--concurrency", "2"]
    if use_liveness and not use_mixed_fair:
        extra += ["--fairness", fairness]
    return FuzzSpec(
        case_id=f"F6-{idx:04d}",
        family="F6_wild_ast_graph",
        features=features,
        src=src,
        extra_args=extra,
        check_por=use_k2,
    )


# =============================================================================
# Family F7: Distributed Multi-Node Cluster + S_N Symmetry + Cluster Liveness
# =============================================================================

@dataclass
class ClusterFuzzSpec:
    case_id: str
    subfamily: str
    nodes: int
    features: list[str]
    src: str
    fault_args: list[str]


def gen_f7_cluster_symmetry(rng: random.Random, idx: int) -> ClusterFuzzSpec:
    """
    Random 2-node and 3-node distributed cluster protocols triple-checked across:
      ILVM(S_N symmetry) vs ILVM(--no-symmetry) vs Official TLC 2.19 (exact state counts!).
    Covers: broadcast / unicast / reply, durable vs volatile crash-restart, drop / dup / partition,
    at_most_one / all_nodes / agreement / quorum_support, monotonic fields, and WF / SF cluster liveness.
    """
    mod = f"fuzz_f7_{idx}"
    sub = rng.choice(["raft_vote", "unicast_token", "cluster_liveness", "cluster_wild"])

    if sub == "raft_vote":
        nodes = rng.choice([2, 3])
        durable_vote = rng.random() < 0.55
        use_drop = rng.random() < 0.7
        use_dup = (nodes == 2) and (rng.random() < 0.5)
        use_part = (nodes == 2) and (rng.random() < 0.5)
        use_crash = rng.random() < 0.85
        durable_line = "durable term, voted_t;" if durable_vote else "durable term;"
        quorum_req = 2
        features = [f"nodes_{nodes}", "broadcast", "reply", "at_most_one", "agreement", "quorum_support"]
        if durable_vote:
            features.append("durable_vote")
        else:
            features.append("volatile_vote_bug")
        fault_args = ["--max-u64", "2", "--max-in-flight", "4" if nodes == 3 else "3", "--max-dup", "2"]
        if not use_drop:
            fault_args.append("--no-drop")
        if not use_dup:
            fault_args.append("--no-dup")
        if not use_part:
            fault_args.append("--no-partition")
        if not use_crash:
            fault_args.append("--no-crash")

        src = f"""
module {mod} version 1
type Role = enum {{ Follower, Candidate, Leader }}
state Node {{
  role: Role = Follower,
  monotonic term: u64 = 0,
  voted_t: u64 = 0,
}}
effects {{
  mutating bcast_req(t: u64) -> ();
  mutating send_grant(t: u64) -> ();
}}
invariant INV_LOCAL_LEADER "Leader belongs to term >= 1" {{
  role == Leader => (term >= 1 && voted_t == term)
}}
flow elect() requires role == Follower && term < 1 {{
  term = term + 1;
  voted_t = term;
  role = Candidate;
  @cp_bcast
  perform bcast_req(term) on {{
    Rejected | Ambiguous => {{ return Err("retry"); }}
  }};
  return Ok();
}}
flow on_req(t: u64) requires t > voted_t && t <= 1 {{
  term = t;
  voted_t = t;
  role = Follower;
  @cp_reply
  perform send_grant(t) on {{
    Rejected | Ambiguous => {{ return Err("lost"); }}
  }};
  return Ok();
}}
flow on_grant(t: u64) requires role == Candidate && term == t {{
  role = Leader;
  return Ok();
}}
cluster {nodes} {{
  route broadcast bcast_req -> on_req;
  route reply send_grant -> on_grant;
  {durable_line}
  at_most_one INV_ONE_LEADER "At most one leader in term 1" {{ role == Leader && term == 1 }}
  agreement INV_TERM_AGREE "Leaders agree on term" {{ role == Leader => term }}
  quorum_support({quorum_req}) INV_QUORUM_VOTE "Leader backed by quorum of term-1 votes" {{
    role == Leader => voted_t == 1
  }}
}}
"""
        return ClusterFuzzSpec(f"F7-{idx:03d}", sub, nodes, features, src, fault_args)

    if sub == "unicast_token":
        nodes = rng.choice([2, 3])
        inject_dup_bug = rng.random() < 0.45
        use_liveness = (not inject_dup_bug) and (nodes == 2) and (rng.random() < 0.5)
        fairness = rng.choice(["strong", "weak"])
        use_drop = rng.random() < 0.5
        use_dup = inject_dup_bug or (rng.random() < 0.35)
        use_part = (nodes == 2) and (rng.random() < 0.45)
        use_crash = rng.random() < 0.5
        features = [f"nodes_{nodes}", "unicast", "apply", "at_most_one", "all_nodes"]
        if use_liveness:
            features.append(f"cluster_liveness_{fairness}")
        fault_args = ["--max-u64", "2", "--max-in-flight", "3" if nodes == 2 else "2", "--max-dup", "2"]
        if not use_drop:
            fault_args.append("--no-drop")
        if not use_dup:
            fault_args.append("--no-dup")
        if not use_part:
            fault_args.append("--no-partition")
        if not use_crash:
            fault_args.append("--no-crash")
        if use_liveness:
            fault_args += ["--fairness", fairness]

        # If inject_dup_bug: receiver blindly takes token without checking epoch; else monotone epoch check
        recv_req = "true" if inject_dup_bug else "tok_ep > seen_ep"
        durable_line = "durable has_tok, seen_ep;" if (not inject_dup_bug) else "durable seen_ep;"
        live_line = (
            '  eventually LIVE_ANY_SEEN "Some node eventually observes epoch 1" { any(seen_ep >= 1) }'
            if use_liveness
            else ""
        )
        src = f"""
module {mod} version 1
state TokNode {{
  has_tok: bool = false,
  monotonic seen_ep: u64 = 0,
}}
effects {{
  mutating send_tok(tok_ep: u64) -> () apply {{ has_tok = false; }};
}}
flow mint() requires seen_ep == 0 && !has_tok {{
  seen_ep = 1;
  has_tok = true;
  return Ok();
}}
flow pass() requires has_tok {{
  @cp_pass
  perform send_tok(seen_ep) on {{
    Rejected | Ambiguous => {{ return Err("pass_err"); }}
  }};
  return Ok();
}}
flow recv_tok(tok_ep: u64) requires {recv_req} {{
  seen_ep = tok_ep;
  has_tok = true;
  return Ok();
}}
cluster {nodes} {{
  route unicast send_tok -> recv_tok;
  {durable_line}
  at_most_one INV_SINGLE_TOK "At most one node holds token" {{ has_tok == true }}
  all_nodes INV_EP_BOUND "Seen epoch bounded" {{ seen_ep <= 1 }}
{live_line}
}}
"""
        return ClusterFuzzSpec(f"F7-{idx:03d}", sub, nodes, features, src, fault_args)

    if sub == "cluster_liveness":
        nodes = rng.choice([2, 3])
        pat = rng.choice(["per_node_starve_trap", "partition_crash_converge", "bcast_converge", "livelock_fail"])
        fairness = rng.choice(["weak", "strong"])
        features = [f"nodes_{nodes}", f"cluster_liveness_{fairness}", pat]

        if pat == "per_node_starve_trap":
            # Directly exercises Bug D3 fix: same action name on distinct nodes under WF/SF!
            fault_args = ["--no-drop", "--no-dup", "--no-partition", "--no-crash", "--fairness", fairness]
            src = f"""
module {mod} version 1
state Node {{
  done: bool = false,
  tok: bool = false,
}}
effects {{ readonly nop() -> (); }}
flow step() requires true {{
  if done == true {{
    tok = !tok;
  }} else {{
    done = true;
  }}
}}
cluster {nodes} {{
  eventually LIVE_ALL_DONE "All nodes eventually set done despite sibling toggling tok" {{
    all(done == true)
  }}
}}
"""
            return ClusterFuzzSpec(f"F7-{idx:03d}", sub, nodes, features, src, fault_args)

        if pat == "partition_crash_converge":
            use_crash = rng.random() < 0.7
            use_part = rng.random() < 0.7
            goal = rng.choice(["any(role == Active)", "all(role == Active)"])
            dur = "durable role;" if (use_crash and rng.random() < 0.5) else ""
            fault_args = ["--no-drop", "--no-dup", "--fairness", fairness]
            if not use_crash:
                fault_args.append("--no-crash")
            if not use_part:
                fault_args.append("--no-partition")
            src = f"""
module {mod} version 1
type Role = enum {{ Standby, Active }}
state Node {{
  role: Role = Standby,
}}
effects {{ readonly nop() -> (); }}
flow activate() requires role == Standby {{ role = Active; }}
cluster {nodes} {{
  {dur}
  eventually LIVE_CONV "Cluster converges to Active under crash/partition" {{
    {goal}
  }}
}}
"""
            return ClusterFuzzSpec(f"F7-{idx:03d}", sub, nodes, features, src, fault_args)

        if pat == "bcast_converge":
            use_drop = rng.random() < 0.5
            fault_args = ["--no-dup", "--no-crash", "--max-in-flight", "3", "--fairness", fairness]
            if not use_drop:
                fault_args.append("--no-drop")
            if nodes == 3 or rng.random() < 0.5:
                fault_args.append("--no-partition")
            goal = rng.choice(["any(synced == true) ~> all(synced == true)", "all(synced == true)"])
            src = f"""
module {mod} version 1
state Node {{
  synced: bool = false,
}}
effects {{ mutating gossip() -> (); }}
flow init_sync() requires !synced {{
  synced = true;
  @cp_g
  perform gossip() on {{
    Rejected | Ambiguous => {{ return Err("retry"); }}
  }};
  return Ok();
}}
flow on_gossip() requires !synced {{
  synced = true;
  return Ok();
}}
cluster {nodes} {{
  route broadcast gossip -> on_gossip;
  eventually LIVE_GOSSIP "Gossip convergence" {{
    {goal}
  }}
}}
"""
            return ClusterFuzzSpec(f"F7-{idx:03d}", sub, nodes, features, src, fault_args)

        # livelock_fail: unreachable / intermittent WF-vs-SF split!
        fault_args = ["--no-drop", "--no-dup", "--no-partition", "--no-crash", "--fairness", fairness]
        src = f"""
module {mod} version 1
state Node {{
  up: bool = false,
  done: bool = false,
}}
effects {{ readonly nop() -> (); }}
flow flip() requires !done {{ up = !up; }}
flow finish() requires up && !done {{ done = true; }}
cluster {nodes} {{
  eventually LIVE_INTERMITTENT "Intermittent completion separates WF (fail) from SF (pass)" {{
    all(done == true)
  }}
}}
"""
        return ClusterFuzzSpec(f"F7-{idx:03d}", sub, nodes, features, src, fault_args)

    # sub == "cluster_wild": random 2-node protocol with random routes, invariants, and optional liveness
    nodes = 2
    delivery = rng.choice(["broadcast", "unicast"])
    use_reply = rng.random() < 0.45
    use_drop = rng.random() < 0.55
    use_dup = rng.random() < 0.45
    use_part = rng.random() < 0.45
    use_crash = rng.random() < 0.65
    use_liveness = rng.random() < 0.45
    fairness = rng.choice(["weak", "strong"])
    durable_f = rng.choice(["durable st;", "durable ver;", "durable st, ver;", ""])
    features = ["nodes_2", "cluster_wild", delivery]
    if use_reply:
        features.append("reply")
    if use_liveness:
        features.append(f"cluster_liveness_{fairness}")

    fault_args = ["--max-u64", "1", "--max-in-flight", "2", "--max-dup", "2"]
    if not use_drop:
        fault_args.append("--no-drop")
    if not use_dup:
        fault_args.append("--no-dup")
    if not use_part:
        fault_args.append("--no-partition")
    if not use_crash:
        fault_args.append("--no-crash")
    if use_liveness:
        fault_args += ["--fairness", fairness]

    inv_block = rng.choice([
        '  at_most_one INV_W1 "At most one S2" { st == S2 }',
        '  agreement INV_W2 "S2 nodes agree on flag" { st == S2 => flag }',
        '  all_nodes INV_W3 "S2 implies ver >= 1" { st == S2 => ver >= 1 }',
        '  quorum_support(2) INV_W4 "S2 backed by 2 nodes with ver >= 1" { st == S2 => ver >= 1 }',
    ])
    live_block = ""
    if use_liveness:
        live_block = f"""  eventually LIVE_W "Wild cluster liveness" {{
    {rng.choice(["any(st == S1)", "all(ver >= 1)", "any(st == S1) ~> any(st == S2)"])}
  }}"""

    reply_eff = "  mutating send_ack() -> ();" if use_reply else ""
    reply_route = "  route reply send_ack -> on_ack;" if use_reply else ""
    reply_call = """
  @cp_ack
  perform send_ack() on {
    Rejected | Ambiguous => { return Err("ack_err"); }
  };""" if use_reply else ""
    ack_flow = """
flow on_ack() requires st == S1 {
  st = S2;
  return Ok();
}""" if use_reply else ""
    b_stmt = rng.choice(["flag = true;", "flag = !flag;", "st = S2;"])

    src = f"""
module {mod} version 1
type St = enum {{ S0, S1, S2 }}
state Node {{
  st: St = S0,
  flag: bool = false,
  monotonic ver: u64 = 0,
}}
effects {{
  mutating send_msg() -> ();
{reply_eff}
}}
flow trigger() requires st == S0 {{
  st = S1;
  ver = 1;
  @cp_send
  perform send_msg() on {{
    Rejected | Ambiguous => {{ return Err("send_err"); }}
  }};
  return Ok();
}}
flow on_msg() requires st != S2 {{
  ver = 1;
  {b_stmt}
{reply_call}
  return Ok();
}}
{ack_flow}
cluster 2 {{
  route {delivery} send_msg -> on_msg;
{reply_route}
  {durable_f}
{inv_block}
{live_block}
}}
"""
    return ClusterFuzzSpec(f"F7-{idx:03d}", sub, nodes, features, src, fault_args)


def eval_cluster_fuzz_spec(
    spec: ClusterFuzzSpec, ilvm_bin: Path, java_bin: str, tlc_jar: Path
) -> dict:
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        ilvm_path = td_p / f"{spec.case_id}.ilvm"
        ilvm_path.write_text(spec.src)
        tla_dir = td_p / "tla"
        tla_dir.mkdir()

        iv_sym = run_ilvm_cluster_check(ilvm_bin, ilvm_path, spec.fault_args)
        iv_nosym = run_ilvm_cluster_check(
            ilvm_bin, ilvm_path, spec.fault_args + ["--no-symmetry"], emit_tla_dir=tla_dir
        )
        tla_files = list(tla_dir.glob("*.tla"))
        if not tla_files:
            return {
                "case_id": spec.case_id,
                "family": "F7_cluster_symmetry",
                "subfamily": spec.subfamily,
                "nodes": spec.nodes,
                "features": spec.features,
                "match": False,
                "reason": f"cluster failed to emit TLA: {iv_nosym}",
                "ilvm_sym": iv_sym,
                "ilvm": iv_nosym,
                "tlc": {"tag": "NO_TLA", "states": -1, "ms": 0.0},
                "src": spec.src,
            }
        tla = tla_files[0]
        cfg = tla.with_suffix(".cfg")
        tv = run_tlc(java_bin, tlc_jar, tla, cfg, timeout_s=45)

        v_nosym_ok = verdicts_agree(iv_nosym["tag"], tv["tag"], allow_any_safety_id=True)
        v_sym_ok = verdicts_agree(iv_sym["tag"], tv["tag"], allow_any_safety_id=True) and (
            (iv_sym["tag"] == "OK") == (iv_nosym["tag"] == "OK")
        )
        s_ok = True
        if not iv_nosym["truncated"] and (iv_nosym["tag"] == "OK" or iv_nosym["tag"].startswith("LIVE:")):
            s_ok = iv_nosym["states"] == tv["states"]

        match = v_nosym_ok and v_sym_ok and s_ok
        reason = ""
        if not v_nosym_ok:
            reason = f"verdict_mismatch: ILVM_nosym={iv_nosym['tag']} vs TLC={tv['tag']}"
        elif not v_sym_ok:
            reason = f"sym_mismatch: ILVM_sym={iv_sym['tag']} vs ILVM_nosym={iv_nosym['tag']} vs TLC={tv['tag']}"
        elif not s_ok:
            reason = f"state_count_mismatch: ILVM_nosym={iv_nosym['states']} vs TLC={tv['states']}"

        rec = {
            "case_id": spec.case_id,
            "family": "F7_cluster_symmetry",
            "subfamily": spec.subfamily,
            "nodes": spec.nodes,
            "features": spec.features,
            "match": match,
            "verdict_match": v_nosym_ok,
            "sym_match": v_sym_ok,
            "state_match": s_ok,
            "reason": reason,
            "ilvm_sym": iv_sym,
            "ilvm": iv_nosym,
            "tlc": tv,
        }
        if not match:
            rec["src"] = spec.src
            rec["tla"] = tla.read_text()
        return rec


def generate_fuzz_corpus(seed: int, count: int) -> list[FuzzSpec]:
    rng = random.Random(seed)
    generators = [
        gen_f1_stateful_fault,
        gen_f2_quorum,
        gen_f3_value_stale_lease_interrupt,
        gen_f4_liveness_fairness,
        gen_f5_concurrent_por,
        gen_f6_wild_ast_graph,
    ]
    corpus = []
    for i in range(count):
        gen = generators[i % len(generators)]
        corpus.append(gen(rng, i))
    return corpus


def eval_fuzz_spec(
    spec: FuzzSpec, ilvm_bin: Path, java_bin: str, tlc_jar: Path
) -> dict:
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        ilvm_path = td_p / f"{spec.case_id}.ilvm"
        ilvm_path.write_text(spec.src)
        tla_dir = td_p / "tla"
        tla_dir.mkdir()

        iv = run_ilvm_check(ilvm_bin, ilvm_path, spec.extra_args, emit_tla_dir=tla_dir)
        tla_files = list(tla_dir.glob("*.tla"))
        if not tla_files:
            return {
                "case_id": spec.case_id,
                "family": spec.family,
                "features": spec.features,
                "match": False,
                "reason": f"ilvm failed to emit TLA: {iv}",
                "ilvm": iv,
                "tlc": {"tag": "NO_TLA", "states": -1, "ms": 0.0},
                "src": spec.src,
            }
        tla = tla_files[0]
        cfg = tla.with_suffix(".cfg")
        tv = run_tlc(java_bin, tlc_jar, tla, cfg, timeout_s=30)

        por_res = None
        por_ok = True
        if spec.check_por:
            por_res = run_ilvm_check(ilvm_bin, ilvm_path, spec.extra_args + ["--por"])
            # POR must agree with raw BFS & TLC on Safety/Liveness verdict!
            por_ok = verdicts_agree(por_res["tag"], tv["tag"], allow_any_safety_id=True) and (
                (por_res["tag"] == "OK") == (iv["tag"] == "OK")
            )

        v_ok = verdicts_agree(iv["tag"], tv["tag"], allow_any_safety_id=True)
        exact_inv_ok = (
            (iv["tag"] == tv["tag"])
            if (iv["tag"].startswith("INV:") and tv["tag"].startswith("INV:"))
            else True
        )
        # Exact distinct state count comparison on all non-truncated passing or liveness-failing specs
        s_ok = True
        if not iv["truncated"] and (iv["tag"] == "OK" or iv["tag"].startswith("LIVE:")):
            s_ok = iv["states"] == tv["states"]

        match = v_ok and s_ok and por_ok
        reason = ""
        if not v_ok:
            reason = f"verdict_mismatch: ILVM={iv['tag']} vs TLC={tv['tag']}"
        elif not s_ok:
            reason = f"state_count_mismatch: ILVM={iv['states']} vs TLC={tv['states']}"
        elif not por_ok:
            reason = f"por_mismatch: POR={por_res['tag']} vs RAW={iv['tag']} vs TLC={tv['tag']}"

        rec = {
            "case_id": spec.case_id,
            "family": spec.family,
            "features": spec.features,
            "match": match,
            "verdict_match": v_ok,
            "exact_inv_id_match": exact_inv_ok,
            "state_match": s_ok,
            "por_match": por_ok,
            "reason": reason,
            "ilvm": iv,
            "tlc": tv,
        }
        if por_res is not None:
            rec["ilvm_por"] = por_res
        if not match:
            rec["src"] = spec.src
            rec["tla"] = tla.read_text()
        return rec


def resolve_go_bin() -> str | None:
    for cand in [os.environ.get("ILVM_CEGAR_GO"), shutil.which("go"), "/opt/homebrew/bin/go", "/usr/local/go/bin/go"]:
        if cand and Path(cand).is_file():
            return cand
    return None


def resolve_javac_bin(java_bin: str) -> str | None:
    sibling = Path(java_bin).parent / "javac"
    for cand in [os.environ.get("ILVM_CEGAR_JAVAC"), str(sibling), shutil.which("javac"), "/opt/homebrew/opt/openjdk/bin/javac"]:
        if cand and Path(cand).is_file():
            return cand
    return None


def resolve_lean_bin(explicit: str | None = None) -> str | None:
    for cand in [
        explicit,
        os.environ.get("LEAN_BIN"),
        shutil.which("lean"),
        str(Path.home() / ".elan" / "bin" / "lean"),
    ]:
        if cand and Path(cand).is_file():
            return cand
    return None


# =============================================================================
# Pillar 4: Four-Language Execution Closure (ILVM <-> TLC <-> Rust/TS/Go/Java TCK + trace-check)
# =============================================================================

def run_pillar4_execution_closure(
    ilvm_bin: Path,
    passing_specs: list[tuple[str, str]],
    failing_specs: list[tuple[str, str, list[str]]],
    workers: int,
    langs: list[str],
    java_bin: str,
    javac_bin: str | None,
    go_bin: str | None,
) -> dict:
    """
    Execute real compiled Rust (`rustc`), Node.js (`node`), Go (`go test`), and Java (`javac`/`java`)
    TCK + Outbox Crash-Point harnesses on passing specs already verified by BOTH ILVM and Official TLC 2.19,
    plus real counterexample JSONL replay via `ilvm trace-check` on Safety-failing specs.
    """
    sentinels = {
        "rust": "ILVM_TEST_HARNESS_OK",
        "ts": "ILVM_TEST_HARNESS_TS_OK",
        "python": "ILVM_TEST_HARNESS_PYTHON_OK",
        "go": "ILVM_TEST_HARNESS_GO_OK",
        "java": "ILVM_TEST_HARNESS_JAVA_OK",
    }
    run_env = os.environ.copy()
    run_env["ILVM_CEGAR_JAVA"] = java_bin
    run_env["ILVM_CEGAR_PYTHON"] = sys.executable
    if javac_bin:
        run_env["ILVM_CEGAR_JAVAC"] = javac_bin
    if go_bin:
        run_env["ILVM_CEGAR_GO"] = go_bin

    def run_tck_one(item: tuple[str, str]) -> dict:
        label, src_text = item
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            sp = td_p / "spec.ilvm"
            sp.write_text(src_text)
            rec: dict = {"label": label, "match": True}
            for lang in langs:
                t0 = time.perf_counter()
                p = subprocess.run(
                    [str(ilvm_bin), "test-harness", str(sp), "--lang", lang, "--out", str(td_p / lang), "--run"],
                    capture_output=True,
                    text=True,
                    env=run_env,
                    timeout=90,
                )
                ms = round((time.perf_counter() - t0) * 1000.0, 1)
                combined = p.stdout + "\n" + p.stderr
                ok = (p.returncode == 0) and (sentinels[lang] in combined)
                rec[f"{lang}_ok"] = ok
                rec[f"{lang}_ms"] = ms
                if not ok:
                    rec["match"] = False
                    rec[f"{lang}_err"] = combined.strip()[:400]
            if not rec["match"]:
                rec["src"] = src_text
            return rec

    def run_cex_replay_one(item: tuple[str, str, list[str]]) -> dict:
        label, src_text, extra = item
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            sp = td_p / "spec.ilvm"
            sp.write_text(src_text)
            cex_dir = td_p / "cex"
            cex_dir.mkdir()
            chk = subprocess.run(
                [str(ilvm_bin), "check", str(sp), "--counterexamples-dir", str(cex_dir)] + list(extra),
                capture_output=True,
                text=True,
                timeout=30,
            )
            cex_files = list(cex_dir.glob("*.jsonl"))
            if not cex_files:
                return {"label": label, "match": False, "reason": "no_cex_jsonl_emitted"}
            chk_out = chk.stdout + "\n" + chk.stderr
            if any(k in chk_out for k in ("@clock ", " interrupt ", "=> Quorum", "(quorum ", "concurrent call ")):
                return {"label": label, "skipped": True, "match": True, "reason": "non_trace_check_event"}
            tc = subprocess.run(
                [str(ilvm_bin), "trace-check", str(sp), str(cex_files[0])],
                capture_output=True,
                text=True,
                timeout=30,
            )
            tc_out = (tc.stdout + "\n" + tc.stderr).strip()
            ok = (tc.returncode != 0) and (
                "E_TRACE_INVARIANT" in tc_out or "E_TRACE_MONOTONIC" in tc_out
            )
            rec = {"label": label, "skipped": False, "match": ok}
            if not ok:
                rec["trace_check_out"] = tc_out[:300]
                rec["jsonl"] = cex_files[0].read_text()[:400]
                rec["src"] = src_text
            return rec

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        tck_results = list(ex.map(run_tck_one, passing_specs))
        cex_results = list(ex.map(run_cex_replay_one, failing_specs))

    active_cex = [r for r in cex_results if not r.get("skipped")]
    lang_counts = {f"tck_{lang}_ok": sum(1 for r in tck_results if r.get(f"{lang}_ok")) for lang in langs}
    return {
        "langs": langs,
        "tck_matched": sum(1 for r in tck_results if r["match"]),
        "tck_total": len(tck_results),
        **lang_counts,
        "cex_replay_matched": sum(1 for r in active_cex if r["match"]),
        "cex_replay_total": len(active_cex),
        "cex_replay_skipped": len(cex_results) - len(active_cex),
        "tck_failures": [r for r in tck_results if not r["match"]],
        "cex_failures": [r for r in active_cex if not r["match"]],
        "tck_results": tck_results,
    }


# =============================================================================
# Pillar 5: Advanced Engines Cross-Oracle (`compose`, `hyper-check`, `diff --bidirectional` vs TLC 2.19)
# =============================================================================

def run_pillar5_advanced_engines(ilvm_bin: Path, java_bin: str, tlc_jar: Path) -> list[dict]:
    """
    Independent hand-written native TLA+ cross-oracles checked by Official TLC 2.19 for:
      - `ilvm compose` (4 cases: safe joint inv + exact states, strict-AG retry, strict-AG skip lock, amb bug)
      - `ilvm hyper-check` (7 cases: Non-Interference clean/value-leak/guard-leak, Crash-Transparency clean/buggy,
        Refinement Equivalence clean/divergent)
      - `ilvm diff --bidirectional` (4 cases: v1<->v2 OK, forward inv break, rollback inv break, unmapped cp)
    """
    def eval_hw(tla_name: str, cfg_text: str) -> dict:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            tla_p = tdp / tla_name
            tla_p.write_text((HW_DIR / tla_name).read_text())
            cfg_p = tdp / tla_name.replace(".tla", ".cfg")
            cfg_p.write_text(cfg_text)
            return run_tlc(java_bin, tlc_jar, tla_p, cfg_p)

    def run_cli(args: list[str]) -> tuple[int, str]:
        p = subprocess.run([str(ilvm_bin)] + args, capture_output=True, text=True, timeout=30)
        return p.returncode, (p.stdout + "\n" + p.stderr).strip()

    CLIENT_OK = """
module client_svc version 1
type Phase = enum { Idle, Locking, Committed }
state Client { phase: Phase = Idle, has_lock: bool = false }
effects { mutating rpc_acquire() -> (); mutating rpc_write() -> (); }
flow commit_safe() requires phase == Idle {
  phase = Locking;
  @acq perform rpc_acquire() on { Rejected | Ambiguous => { phase = Idle; return Err("acq_fail"); } };
  has_lock = true;
  @wr perform rpc_write() on { Rejected | Ambiguous => { return Err("wr_fail"); } };
  phase = Committed;
}
"""
    CLIENT_SKIP_LOCK = """
module client_buggy version 1
type Phase = enum { Idle, Committed }
state Client { phase: Phase = Idle }
effects { mutating rpc_write() -> (); }
flow commit_unsafe() requires phase == Idle {
  @wr perform rpc_write() on { Rejected | Ambiguous => { return Err("wr_fail"); } };
  phase = Committed;
}
"""
    CLIENT_AMB_BUG = CLIENT_OK.replace(
        'Rejected | Ambiguous => { return Err("wr_fail"); }',
        'Rejected => { return Err("wr_fail"); } Ambiguous => { phase = Committed; return Ok(); }',
    )
    STORE_SVC = """
module store_svc version 1
state Store { locked: bool = false, persisted: bool = false }
effects { readonly noop() -> (); }
flow acquire_lock() requires locked == false { locked = true; }
flow persist_data() requires locked == true { persisted = true; }
"""
    NI_CLEAN = """
module ni_clean version 1
state S { tenant_a: u64 = 0, tenant_b: u64 = 0 }
effects { readonly noop() -> (); }
flow tenant_a_step() requires tenant_a < 2 { tenant_a = tenant_a + 1; }
flow tenant_b_secret_op() requires tenant_b < 2 { tenant_b = tenant_b + 1; }
"""
    NI_LEAKY = """
module ni_leaky version 1
state S { tenant_a: u64 = 0, tenant_b: u64 = 0 }
effects { readonly noop() -> (); }
flow tenant_a_step() requires tenant_a < 2 {
  if tenant_b > 0 { tenant_a = tenant_a + 2; } else { tenant_a = tenant_a + 1; }
}
flow tenant_b_secret_op() requires tenant_b < 2 { tenant_b = tenant_b + 1; }
"""
    NI_GUARD_LEAK = """
module ni_guard_leak version 1
state S { tenant_a: u64 = 0, tenant_b: u64 = 0 }
effects { readonly noop() -> (); }
flow tenant_a_step() requires tenant_a < 2 && tenant_b == 0 { tenant_a = tenant_a + 1; }
flow tenant_b_secret_op() requires tenant_b < 2 { tenant_b = tenant_b + 1; }
"""
    CT_CLEAN = """
module ct_clean version 1
state S { durable_done: bool = false, volatile_hits: u64 = 0 }
effects { readonly noop() -> (); }
flow touch_cache() { if volatile_hits < 2 { volatile_hits = volatile_hits + 1; } }
flow finish() requires durable_done == false { durable_done = true; }
"""
    CT_BUGGY = """
module ct_buggy version 1
state S { durable_done: bool = false, volatile_ready: bool = false }
effects { readonly noop() -> (); }
flow warm() requires volatile_ready == false { volatile_ready = true; }
flow finish() requires durable_done == false { if volatile_ready == true { durable_done = true; } }
"""
    REF_CORE = """
module ref_core version 1
state S { count: u64 = 0, ready: bool = false }
effects { readonly noop() -> (); }
flow bump() requires count < 2 { count = count + 1; if count == 2 { ready = true; } }
"""
    OPT_CLEAN = """
module opt_clean version 1
fn is_two(x: u64) -> bool { x == 2 }
state S { count: u64 = 0, ready: bool = false, hint: bool = false }
effects { readonly noop() -> (); }
flow bump() requires count < 2 { count = count + 1; hint = true; if is_two(count) { ready = true; } }
"""
    OPT_DIV = """
module opt_div version 1
state S { count: u64 = 0, ready: bool = false }
effects { readonly noop() -> (); }
flow bump() requires count < 2 { count = count + 1; if count == 1 { ready = true; } }
"""

    results: list[dict] = []
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        f_store = tdp / "store.ilvm"; f_store.write_text(STORE_SVC)
        f_cok = tdp / "c_ok.ilvm"; f_cok.write_text(CLIENT_OK)
        f_cskip = tdp / "c_skip.ilvm"; f_cskip.write_text(CLIENT_SKIP_LOCK)
        f_camb = tdp / "c_amb.ilvm"; f_camb.write_text(CLIENT_AMB_BUG)

        # Compose (4)
        rc, out = run_cli(["compose", str(f_cok), str(f_store), "--link", "a:rpc_acquire=acquire_lock", "--link", "a:rpc_write=persist_data", "--joint-invariant", "a.phase == Committed => (b.persisted == true && b.locked == true)", "--format", "json"])
        t1 = eval_hw("hw_compose.tla", 'SPECIFICATION Spec\nCONSTANT MODE = "safe"\nINVARIANT JointInv\n')
        j1 = json.loads(out)
        results.append({
            "label": "ADV-C1 compose safe (JointInv + exact states)",
            "engine": "compose",
            "match": (rc == 0) and (t1["tag"] == "OK") and (j1.get("states_explored") == t1.get("states")),
            "ilvm": {"tag": "OK" if rc == 0 else "FAIL", "states": j1.get("states_explored")},
            "tlc": {"tag": t1["tag"], "states": t1.get("states")},
        })

        for label, f_cli, links, extra, tmode, tinv in [
            ("ADV-C2 compose retry-after-amb (--strict-ag)", f_cok, ["--link", "a:rpc_acquire=acquire_lock", "--link", "a:rpc_write=persist_data"], ["--strict-ag"], "safe", "StrictAGInv"),
            ("ADV-C3 compose skip_lock (--strict-ag)", f_cskip, ["--link", "a:rpc_write=persist_data"], ["--strict-ag"], "skip_lock", "StrictAGInv"),
            ("ADV-C4 compose amb_bug (JointInv)", f_camb, ["--link", "a:rpc_acquire=acquire_lock", "--link", "a:rpc_write=persist_data"], ["--joint-invariant", "a.phase == Committed => (b.persisted == true && b.locked == true)"], "amb_bug", "JointInv"),
        ]:
            rc, _ = run_cli(["compose", str(f_cli), str(f_store)] + links + extra + ["--format", "json"])
            tc = eval_hw("hw_compose.tla", f'SPECIFICATION Spec\nCONSTANT MODE = "{tmode}"\nINVARIANT {tinv}\n')
            results.append({
                "label": label,
                "engine": "compose",
                "match": (rc != 0) and (tc["tag"] != "OK"),
                "ilvm": {"tag": "OK" if rc == 0 else "FAIL"},
                "tlc": {"tag": tc["tag"]},
            })

        # Hyper-check (7)
        for label, s1, s2, extra, tmode, exp_ok, check_exact_pairs in [
            ("ADV-H1 hyper non-interference clean", NI_CLEAN, None, ["--mode", "non-interference", "--obs", "tenant_a", "--high", "tenant_b_secret_op"], "ni_clean", True, True),
            ("ADV-H2 hyper non-interference value leak", NI_LEAKY, None, ["--mode", "non-interference", "--obs", "tenant_a", "--high", "tenant_b_secret_op"], "ni_leaky", False, False),
            ("ADV-H3 hyper non-interference guard leak", NI_GUARD_LEAK, None, ["--mode", "non-interference", "--obs", "tenant_a", "--high", "tenant_b_secret_op"], "ni_guard_leak", False, False),
            ("ADV-H4 hyper crash-transparency clean", CT_CLEAN, None, ["--mode", "crash-transparency", "--obs", "durable_done", "--volatile", "volatile_hits"], "ct_clean", True, False),
            ("ADV-H5 hyper crash-transparency buggy", CT_BUGGY, None, ["--mode", "crash-transparency", "--obs", "durable_done", "--volatile", "volatile_ready"], "ct_buggy", False, False),
            ("ADV-H6 hyper equivalence clean", REF_CORE, OPT_CLEAN, ["--mode", "equivalence", "--obs", "count,ready"], "eq_clean", True, True),
            ("ADV-H7 hyper equivalence divergent", REF_CORE, OPT_DIV, ["--mode", "equivalence", "--obs", "count,ready"], "eq_divergent", False, False),
        ]:
            p1 = tdp / f"{tmode}_1.ilvm"; p1.write_text(s1)
            cmd = ["hyper-check", str(p1)] + extra + ["--format", "json"]
            if s2 is not None:
                p2 = tdp / f"{tmode}_2.ilvm"; p2.write_text(s2)
                cmd.extend(["--other", str(p2)])
            rc, out = run_cli(cmd)
            th = eval_hw("hw_hyper.tla", f'SPECIFICATION Spec\nCONSTANT MODE = "{tmode}"\nINVARIANT HyperInv\n')
            jh = json.loads(out)
            ok = ((rc == 0) == exp_ok) and ((th["tag"] == "OK") == exp_ok)
            if check_exact_pairs:
                ok = ok and (jh.get("pairs_explored") == th.get("states"))
            results.append({
                "label": label,
                "engine": "hyper-check",
                "match": ok,
                "ilvm": {"tag": "OK" if rc == 0 else "FAIL", "pairs": jh.get("pairs_explored")},
                "tlc": {"tag": th["tag"], "states": th.get("states")},
            })

        # Diff --bidirectional (4)
        v1_path = REPO_ROOT / "examples" / "sandbox_migrate_v1.ilvm"
        v2_orig = (REPO_ROOT / "examples" / "sandbox_migrate_v2.ilvm").read_text()
        v2_bidir = v2_orig.replace(
            "  health_checked: bool = false,",
            "  ghost health_checked: bool = false,",
        ) + (
            "\nmigrate v2 -> v1 {\n"
            "  @bump_v2      => @bump,\n"
            "  @snapshot     => @snapshot,\n"
            "  @fence_old    => @fence_old,\n"
            "  @probe_target => @fence_old,\n"
            "  @start_target => @start_target,\n"
            "}\n"
        )
        f_v2_bi = tdp / "v2_bidir.ilvm"; f_v2_bi.write_text(v2_bidir)
        rc, _ = run_cli(["diff", str(v1_path), str(f_v2_bi), "--bidirectional"])
        td1 = eval_hw("hw_diff_migrate.tla", 'SPECIFICATION Spec\nCONSTANT MODE = "bidir_ok"\nINVARIANT BidirLensInv\n')
        results.append({
            "label": "ADV-D1 diff --bidirectional v1<->v2 OK",
            "engine": "diff --bidirectional",
            "match": (rc == 0) and (td1["tag"] == "OK"),
            "ilvm": {"tag": "OK" if rc == 0 else "FAIL"},
            "tlc": {"tag": td1["tag"], "states": td1.get("states")},
        })

        v2_fwd_break = v2_bidir.replace("monotonic fence: u64 = 1,", "monotonic fence: u64 = 2,").replace(
            "invariant INV_S2",
            'invariant INV_FENCE_GE2 "v2 requires fence >= 2" {\n  fence >= 2\n}\ninvariant INV_S2',
        )
        f_v2_fb = tdp / "v2_fwd_break.ilvm"; f_v2_fb.write_text(v2_fwd_break)
        rc, _ = run_cli(["diff", str(v1_path), str(f_v2_fb), "--bidirectional"])
        td2 = eval_hw("hw_diff_migrate.tla", 'SPECIFICATION Spec\nCONSTANT MODE = "fwd_inv_break"\nINVARIANT BidirLensInv\n')
        results.append({
            "label": "ADV-D2 diff --bidirectional forward inv break",
            "engine": "diff --bidirectional",
            "match": (rc != 0) and (td2["tag"] != "OK"),
            "ilvm": {"tag": "OK" if rc == 0 else "FAIL"},
            "tlc": {"tag": td2["tag"]},
        })

        v2_rb_break = v2_bidir.replace(
            'invariant INV_S2 "处于 Running 时，归属节点必须在线" {\n  phase == Running => live_nodes.contains(owner)\n}',
            "// relaxed in v2",
        ) + "\nflow relaxed_run() requires phase == NeedsReconcile && live_nodes.len() == 0 { phase = Running; }\n"
        f_v2_rb = tdp / "v2_rb_break.ilvm"; f_v2_rb.write_text(v2_rb_break)
        rc_fwd, _ = run_cli(["diff", str(v1_path), str(f_v2_rb)])
        rc_bi, _ = run_cli(["diff", str(v1_path), str(f_v2_rb), "--bidirectional"])
        td3 = eval_hw("hw_diff_migrate.tla", 'SPECIFICATION Spec\nCONSTANT MODE = "rollback_inv_break"\nINVARIANT BidirLensInv\n')
        results.append({
            "label": "ADV-D3 diff --bidirectional rollback inv break",
            "engine": "diff --bidirectional",
            "match": (rc_fwd == 0) and (rc_bi != 0) and (td3["tag"] != "OK"),
            "ilvm": {"tag": f"fwd={'OK' if rc_fwd==0 else 'FAIL'},bidir={'OK' if rc_bi==0 else 'FAIL'}"},
            "tlc": {"tag": td3["tag"]},
        })

        v2_unmap = re.sub(r"[ \t]*@bump[ \t]*=>[ \t]*@bump_v2,\n?", "", v2_bidir)
        assert v2_unmap != v2_bidir, "ADV-D4 failed to strip @bump => @bump_v2 rule"
        f_v2_um = tdp / "v2_unmap.ilvm"; f_v2_um.write_text(v2_unmap)
        rc, _ = run_cli(["diff", str(v1_path), str(f_v2_um), "--bidirectional"])
        td4 = eval_hw("hw_diff_migrate.tla", 'SPECIFICATION Spec\nCONSTANT MODE = "unmapped_cp"\nINVARIANT BidirLensInv\n')
        results.append({
            "label": "ADV-D4 diff --bidirectional unmapped checkpoint",
            "engine": "diff --bidirectional",
            "match": (rc != 0) and (td4["tag"] != "OK"),
            "ilvm": {"tag": "OK" if rc == 0 else "FAIL"},
            "tlc": {"tag": td4["tag"]},
        })

    return results


# =============================================================================
# Pillar 6: Unbounded Official Lean 4 Kernel Zero-`sorry` Proof Closure
# =============================================================================

def run_pillar6_unbounded_lean4(
    ilvm_bin: Path,
    lean_bin: str,
    corpus: list[FuzzSpec],
    lean_random_per_family: int,
    workers: int,
    seed: int = 20261207,
    lean_cluster_count: int = 40,
    lean_timeout_s: int = 480,
) -> dict:
    """
    Independently verify unbounded safety + unbounded CALM monotonicity via the official Lean 4 kernel,
    asserting ZERO `sorryAx` and ONLY standard Lean axioms via `#print axioms`, across ALL THREE regimes:
      6a. Single-frame full language (`--emit-lean`): repo specs + random F1-F6 + anti-vacuity negatives
      6b. Multi-frame interleaving concurrency (`--concurrency k --emit-lean`, k=2,3): async_close_race + F5
      6c. Distributed multi-node cluster (`cluster-check --emit-lean`, unbounded per-route message soup
          + all 5 adversarial faults): 3-node Raft + quorum_support(2) + volatile-vote §5.2 + random F7.
    """
    ver_p = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, timeout=15)
    lean_version = ver_p.stdout.strip().splitlines()[0] if ver_p.stdout.strip() else "unknown"

    def check_lean_file(label: str, lf: Path, safety_thm: str, timeout_s: int) -> dict:
        lsrc = lf.read_text()
        m = re.search(r"namespace (\S+)", lsrc)
        ns = m.group(1) if m else ""
        calm_thms = re.findall(r"theorem (unbounded_calm_monotonic_\w+)", lsrc)
        extra = f"\n#print axioms {ns}.{safety_thm}\n"
        for cm in calm_thms:
            extra += f"#print axioms {ns}.{cm}\n"
        lf.write_text(lsrc + extra)
        t0 = time.perf_counter()
        try:
            lp = subprocess.run([lean_bin, str(lf)], capture_output=True, text=True, timeout=timeout_s)
        except subprocess.TimeoutExpired:
            return {"label": label, "proved": False, "seconds": round(time.perf_counter() - t0, 2), "calm_theorems": calm_thms, "err": "TIMEOUT"}
        dt = round(time.perf_counter() - t0, 2)
        out = (lp.stdout + "\n" + lp.stderr).strip()
        has_sorry = ("sorryAx" in out) or ("declaration uses 'sorry'" in out)
        axiom_blocks = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out, re.S)
        no_axiom_lines = [ln for ln in out.splitlines() if "does not depend on any axioms" in ln]
        axiom_lines = [
            f"depends on axioms: [{', '.join(a.strip() for a in blk.split(',') if a.strip())}]"
            for blk in axiom_blocks
        ] + no_axiom_lines
        allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
        bad_axiom = any(
            not all(ax.strip() in allowed_axioms for ax in blk.split(",") if ax.strip())
            for blk in axiom_blocks
        )
        proved = (lp.returncode == 0) and (not has_sorry) and (not bad_axiom) and (len(axiom_lines) >= 1)
        rec = {
            "label": label,
            "proved": proved,
            "seconds": dt,
            "calm_theorems": calm_thms,
            "axioms": axiom_lines,
        }
        if not proved:
            errs = [ln for ln in out.splitlines() if "error:" in ln]
            rec["err"] = errs[0][:200] if errs else out[:200]
        return rec

    def verify_one(label: str, src_text: str, max_u64: int = 2, timeout_s: int = 180, concurrency: int = 1) -> dict:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            sp = tdp / "spec.ilvm"
            sp.write_text(src_text)
            cmd = [str(ilvm_bin), "check", str(sp), "--max-u64", str(max_u64), "--emit-lean", str(tdp)]
            if concurrency > 1:
                cmd += ["--concurrency", str(concurrency)]
            subprocess.run(cmd, capture_output=True, text=True, timeout=30)
            lean_files = list(tdp.glob("*.lean"))
            if not lean_files:
                return {"label": label, "proved": False, "seconds": 0.0, "calm_theorems": [], "err": "no_lean_emitted"}
            return check_lean_file(label, lean_files[0], "unbounded_safety", timeout_s)

    def verify_cluster_one(label: str, src_text: str, extra_args: list[str] | None = None, timeout_s: int = 60) -> dict:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            sp = tdp / "spec.ilvm"
            sp.write_text(src_text)
            cmd = [str(ilvm_bin), "cluster-check", str(sp), "--max-states", "1000", "--emit-lean", str(tdp)] + list(extra_args or [])
            subprocess.run(cmd, capture_output=True, text=True, timeout=30)
            lean_files = list(tdp.glob("*.lean"))
            if not lean_files:
                return {"label": label, "proved": False, "seconds": 0.0, "calm_theorems": [], "err": "no_lean_emitted"}
            return check_lean_file(label, lean_files[0], "unbounded_cluster_safety", timeout_s)

    repo_specs = [
        "examples/async_close_race.ilvm",
        "examples/codex_agent_harness.ilvm",
        "examples/frontend_checkout_flow.ilvm",
        "examples/liveness_retry_ok.ilvm",
        "examples/minio_ec_quorum_heal.ilvm",
        "examples/quorum_ec_write.ilvm",
        "examples/ray_plasma_lifecycle.ilvm",
        "examples/sandbox_migrate_v1.ilvm",
        "examples/sandbox_migrate_v2.ilvm",
        "spec/cegar_verifier.ilvm",
    ]
    repo_items = [(rel, (REPO_ROOT / rel).read_text()) for rel in repo_specs]

    # Select passing random F1-F6 specs (not bounded-masked) + 5 safety-failing random specs
    rand_ok_items: list[tuple[str, str]] = []
    rand_fail_items: list[tuple[str, str]] = []
    by_fam: dict[str, int] = {}
    if lean_random_per_family > 0 and corpus:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            for sp in corpus:
                pf = tdp / f"{sp.case_id}.ilvm"
                pf.write_text(sp.src)
                cp = subprocess.run([str(ilvm_bin), "check", str(pf), "--max-u64", "2", "--format", "json"], capture_output=True, text=True, timeout=15)
                try:
                    jd = json.loads(cp.stdout)
                except Exception:
                    continue
                if jd.get("status") == "OK" and jd.get("states_explored", 9999) <= 200:
                    if by_fam.get(sp.family, 0) >= lean_random_per_family:
                        continue
                    if jd.get("u64_bound_clipped", False):
                        cp6 = subprocess.run([str(ilvm_bin), "check", str(pf), "--max-u64", "6", "--format", "json"], capture_output=True, text=True, timeout=15)
                        if json.loads(cp6.stdout).get("status") != "OK":
                            continue
                    by_fam[sp.family] = by_fam.get(sp.family, 0) + 1
                    rand_ok_items.append((f"{sp.case_id} ({sp.family})", sp.src))
                elif jd.get("status") == "FAIL" and len(rand_fail_items) < 5 and "INV_" in cp.stdout:
                    rand_fail_items.append((f"{sp.case_id} ({sp.family})", sp.src))

    # Reconstruct exact WILD-0005 from `tlc_wild500_report.json` (seed=20261208):
    # bounded-masked `status=OK, u64_bound_clipped=true` at `--max-u64 2`, real bug at `--max-u64 4`!
    wrng = random.Random(20261208 + 777777)
    wild5_src = ""
    for wi in range(6):
        wsp = gen_f6_wild_ast_graph(wrng, 1000 + wi)
        if wi == 5:
            wild5_src = wsp.src
    with tempfile.NamedTemporaryFile("w", suffix=".ilvm", delete=False) as tf:
        tf.write(wild5_src)
        w5p = Path(tf.name)
    try:
        w2 = json.loads(subprocess.run([str(ilvm_bin), "check", str(w5p), "--max-u64", "2", "--format", "json"], capture_output=True, text=True, timeout=15).stdout)
        w4 = json.loads(subprocess.run([str(ilvm_bin), "check", str(w5p), "--max-u64", "4", "--format", "json"], capture_output=True, text=True, timeout=15).stdout)
        assert w2.get("status") == "OK" and w2.get("u64_bound_clipped") is True and w4.get("status") == "FAIL", (
            f"WILD-0005 bounded-masking precondition failed: u64=2->{w2}, u64=4->{w4}"
        )
    finally:
        w5p.unlink(missing_ok=True)

    neg_items: list[tuple[str, str]] = [
        ("examples/sandbox_migrate_v1_buggy.ilvm", (REPO_ROOT / "examples" / "sandbox_migrate_v1_buggy.ilvm").read_text()),
        ("WILD-0005 (bounded-masked at --max-u64 2!)", wild5_src),
    ] + rand_fail_items

    # 6b. Multi-frame concurrency (`--concurrency k`, k=2,3) items
    acr_src = (REPO_ROOT / "examples" / "async_close_race.ilvm").read_text()
    acr_fixed = acr_src.replace("has_conn = true;", "if !closed { has_conn = true; }")
    mf_ok_items: list[tuple[str, str, int]] = [
        ("examples/async_close_race.ilvm (FIXED k=2)", acr_fixed, 2),
        ("examples/async_close_race.ilvm (FIXED k=3)", acr_fixed, 3),
    ]
    mf_neg_items: list[tuple[str, str, int]] = [
        ("examples/async_close_race.ilvm (BUGGY race k=2)", acr_src, 2),
    ]
    if corpus:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            f5_ok_cnt = 0
            f5_neg_cnt = 0
            for sp in corpus:
                if sp.family != "F5_concurrency_por":
                    continue
                if f5_ok_cnt >= 15 and f5_neg_cnt >= 5:
                    break
                pf = tdp / f"{sp.case_id}.ilvm"
                pf.write_text(sp.src)
                cp = subprocess.run(
                    [str(ilvm_bin), "check", str(pf), "--concurrency", "2", "--max-u64", "2", "--format", "json"],
                    capture_output=True, text=True, timeout=15,
                )
                try:
                    jd = json.loads(cp.stdout)
                except Exception:
                    continue
                if jd.get("status") == "OK" and f5_ok_cnt < 15:
                    if jd.get("u64_bound_clipped", False):
                        cp6 = subprocess.run(
                            [str(ilvm_bin), "check", str(pf), "--concurrency", "2", "--max-u64", "6", "--format", "json"],
                            capture_output=True, text=True, timeout=15,
                        )
                        if json.loads(cp6.stdout).get("status") != "OK":
                            continue
                    mf_ok_items.append((f"{sp.case_id} (F5 k=2)", sp.src, 2))
                    f5_ok_cnt += 1
                elif jd.get("status") == "FAIL" and f5_neg_cnt < 5 and "INV_" in cp.stdout:
                    mf_neg_items.append((f"{sp.case_id} (F5 k=2 BUGGY)", sp.src, 2))
                    f5_neg_cnt += 1

    # 6c. Distributed multi-node cluster (`cluster-check --emit-lean`, unbounded per-route soup + all 5 faults)
    raft_safe = (REPO_ROOT / "examples" / "distributed_leader_lease.ilvm").read_text()
    raft_vol_bug = raft_safe.replace("durable term, voted_in_term;", "durable term;")
    raft_quorum = raft_safe.replace(
        '  agreement INV_LEADER_TERM_AGREE "All Leaders in the cluster agree on the active election term" {\n    role == Leader => term\n  }\n}',
        '  agreement INV_LEADER_TERM_AGREE "All Leaders in the cluster agree on the active election term" {\n    role == Leader => term\n  }\n  quorum_support(2) INV_QUORUM_VOTE "Leader backed by quorum of term-1 votes" {\n    role == Leader => voted_in_term == 1\n  }\n}',
    )
    cl_ok_items: list[tuple[str, str, list[str]]] = [
        ("examples/distributed_leader_lease.ilvm (3-node Raft, ALL 5 FAULTS)", raft_safe, []),
        ("3-node Raft + quorum_support(2) (ALL 5 FAULTS)", raft_quorum, []),
    ]
    cl_neg_items: list[tuple[str, str, list[str]]] = [
        ("3-node Raft §5.2 volatile voted_in_term (split-brain bug)", raft_vol_bug, []),
    ]
    if lean_cluster_count > 0:
        crng = random.Random(seed + 555555)
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            for ci in range(lean_cluster_count):
                csp = gen_f7_cluster_symmetry(crng, ci)
                pf = tdp / f"{csp.case_id}.ilvm"
                pf.write_text(csp.src)
                l_extra: list[str] = []
                gt_args = ["--max-states", "15000", "--max-u64", "2", "--max-in-flight", "4", "--max-dup", "2"]
                if "--no-crash" in csp.fault_args:
                    l_extra.append("--no-crash")
                    gt_args.append("--no-crash")
                if "--no-partition" in csp.fault_args:
                    l_extra.append("--no-partition")
                gt = run_ilvm_cluster_check(ilvm_bin, pf, gt_args)
                gt_tag = gt.get("tag", "")
                if not gt_tag.startswith("INV:") and gt_tag != "FAIL":
                    cl_ok_items.append((f"{csp.case_id} ({csp.subfamily} N={csp.nodes})", csp.src, l_extra))
                else:
                    cl_neg_items.append((f"{csp.case_id} ({csp.subfamily} N={csp.nodes} {gt_tag})", csp.src, l_extra))

    t_std = max(120, lean_timeout_s // 2)
    t_mf = max(180, lean_timeout_s // 2)
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(workers, 6)) as ex:
        repo_res = list(ex.map(lambda it: verify_one(it[0], it[1], 2, lean_timeout_s, 1), repo_items))
        rand_res = list(ex.map(lambda it: verify_one(it[0], it[1], 2, t_std, 1), rand_ok_items))
        neg_res = list(ex.map(lambda it: verify_one(it[0], it[1], 2, t_std, 1), neg_items))
        mf_ok_res = list(ex.map(lambda it: verify_one(it[0], it[1], 2, t_mf, it[2]), mf_ok_items))
        mf_neg_res = list(ex.map(lambda it: verify_one(it[0], it[1], 2, t_std, it[2]), mf_neg_items))
        cl_ok_res = list(ex.map(lambda it: verify_cluster_one(it[0], it[1], it[2], t_std), cl_ok_items))
        cl_neg_res = list(ex.map(lambda it: verify_cluster_one(it[0], it[1], it[2], t_std), cl_neg_items))

    return {
        "lean_version": lean_version,
        "repo_proved": sum(1 for r in repo_res if r["proved"]),
        "repo_total": len(repo_res),
        "repo_calm_theorems": sum(len(r["calm_theorems"]) for r in repo_res if r["proved"]),
        "random_proved": sum(1 for r in rand_res if r["proved"]),
        "random_total": len(rand_res),
        "random_calm_theorems": sum(len(r["calm_theorems"]) for r in rand_res if r["proved"]),
        "negatives_rejected": sum(1 for r in neg_res if not r["proved"]),
        "negatives_total": len(neg_res),
        "multiframe_proved": sum(1 for r in mf_ok_res if r["proved"]),
        "multiframe_total": len(mf_ok_res),
        "multiframe_calm_theorems": sum(len(r["calm_theorems"]) for r in mf_ok_res if r["proved"]),
        "multiframe_negatives_rejected": sum(1 for r in mf_neg_res if not r["proved"]),
        "multiframe_negatives_total": len(mf_neg_res),
        "cluster_proved": sum(1 for r in cl_ok_res if r["proved"]),
        "cluster_total": len(cl_ok_res),
        "cluster_calm_theorems": sum(len(r["calm_theorems"]) for r in cl_ok_res if r["proved"]),
        "cluster_negatives_rejected": sum(1 for r in cl_neg_res if not r["proved"]),
        "cluster_negatives_total": len(cl_neg_res),
        "repo_results": repo_res,
        "random_failures": [r for r in rand_res if not r["proved"]],
        "negative_results": [{"label": r["label"], "rejected_ok": not r["proved"], "seconds": r["seconds"]} for r in neg_res],
        "multiframe_results": mf_ok_res,
        "multiframe_failures": [r for r in mf_ok_res if not r["proved"]],
        "multiframe_negative_results": [{"label": r["label"], "rejected_ok": not r["proved"], "seconds": r["seconds"]} for r in mf_neg_res],
        "cluster_results": cl_ok_res,
        "cluster_failures": [r for r in cl_ok_res if not r["proved"]],
        "cluster_negative_results": [{"label": r["label"], "rejected_ok": not r["proved"], "seconds": r["seconds"]} for r in cl_neg_res],
    }


# =============================================================================
# Pillar 7: Official `tlaplus/Examples` Third-Party Benchmark Corpus (4-Way)
# =============================================================================

THIRD_PARTY_DIR = Path(__file__).resolve().parent / "third_party_tlaplus_examples"


def run_pillar7_third_party_tlaplus_examples(
    ilvm_bin: Path,
    java_bin: str,
    tlc_jar: Path,
    lean_bin: str | None,
    closure_langs: list[str],
    workers: int,
    lean_timeout_s: int = 480,
) -> dict:
    """
    4-Way Third-Party Benchmark Suite against UNMODIFIED official `github.com/tlaplus/Examples`
    protocols (pinned SHA-256 in `UPSTREAM_MANIFEST.json`):
      1. SHA-256 verification of every vendored upstream `.tla`/`.cfg` against `UPSTREAM_MANIFEST.json`
      2. Official TLC 2.19 running directly on the UNMODIFIED upstream `.tla` files
      3. `ilvm check` matching exact verdicts AND exact distinct state counts (7/7 exact!)
      4. Official Lean 4.36.0 (`#print axioms`, zero `sorryAx`) proving all 7 safe protocols and
         rejecting all 5 counterexample/buggy variants
      5. 4-Language Live Execution (`rustc`, `node`, `go`, `javac/java`) across all 7 safe protocols
    """
    manifest_path = THIRD_PARTY_DIR / "UPSTREAM_MANIFEST.json"
    manifest = json.loads(manifest_path.read_text())
    upstream_sha = manifest["commit_sha"]
    sha_checked = 0
    sha_mismatches: list[str] = []
    for fname, meta in manifest["files"].items():
        fp = THIRD_PARTY_DIR / fname
        if not fp.is_file():
            sha_mismatches.append(f"MISSING:{fname}")
        else:
            actual = sha256_file(fp)
            if actual != meta["sha256"]:
                sha_mismatches.append(f"MISMATCH:{fname} expected={meta['sha256']} actual={actual}")
            sha_checked += 1

    ilvm_dir = THIRD_PARTY_DIR / "ilvm_specs"
    tcommit_src = (ilvm_dir / "tp_tcommit.ilvm").read_text()
    twophase_src = (ilvm_dir / "tp_twophase.ilvm").read_text()
    twophase_bug = twophase_src.replace("&& tm_prepared.len() == 3", "")
    lock_src = (ilvm_dir / "tp_lock.ilvm").read_text()
    peterson_src = (ilvm_dir / "tp_peterson.ilvm").read_text()
    peterson_bug = peterson_src.replace("turn = P2;", "").replace("turn = P1;", "")
    smokers_src = (ilvm_dir / "tp_cigarette_smokers.ilvm").read_text()
    diehard_safe = (ilvm_dir / "tp_diehard.ilvm").read_text()
    diehard_notsolved = diehard_safe + '\ninvariant INV_NOT_SOLVED "DieHard NotSolved: big != 4" { big != 4 }\n'
    ewd840_src = (ilvm_dir / "tp_ewd840.ilvm").read_text()
    ewd840_bug = ewd840_src.replace("if src == N0 { col0 = Black; }", "").replace(
        "if src == N0 {\n        col0 = Black;\n      } else {\n        col1 = Black;\n      }", ""
    )
    mc_src = (ilvm_dir / "tp_missionaries_cannibals.ilvm").read_text()

    ewd_det_wrapper = (
        "---- MODULE EWD840DetInit ----\n"
        "EXTENDS EWD840\n"
        'DetInit == active = [i \\in Node |-> TRUE] /\\ color = [i \\in Node |-> "white"] /\\ tpos = 0 /\\ tcolor = "black"\n'
        "DetSpec == DetInit /\\ [][Next]_vars /\\ WF_vars(System)\n"
        "====\n"
    )

    # (id, author, upstream_tla, cfg_file, cfg_text, wrapper_tla, ilvm_src, max_u64, expect_ok, exact_states)
    spec_cases = [
        ("TP-01 TCommit (RM=3)", "Leslie Lamport", "TCommit.tla", "TCommit.cfg", None, None, tcommit_src, 4, True, True),
        ("TP-02 TwoPhase (RM=3)", "Leslie Lamport", "TwoPhase.tla", "TwoPhase.cfg", None, None, twophase_src, 4, True, True),
        ("TP-03 Lock (2-proc mutex)", "tlaplus/Examples", "Lock.tla", "Lock.cfg", None, None, lock_src, 4, True, True),
        ("TP-04 Peterson (2-proc mutex)", "tlaplus/Examples", "Peterson.tla", "Peterson.cfg", None, None, peterson_src, 4, True, True),
        ("TP-05 CigaretteSmokers (N=3)", "Suhas Patil", "CigaretteSmokers.tla", "CigaretteSmokers.cfg", None, None, smokers_src, 4, True, True),
        ("TP-06 DieHard TypeOK", "Leslie Lamport", "DieHard.tla", None, "SPECIFICATION Spec\nINVARIANT TypeOK\n", None, diehard_safe, 5, True, True),
        ("TP-07 EWD840 Ring Termination (N=3)", "Edsger Dijkstra", "EWD840DetInit.tla", None,
         "CONSTANTS N = 3\nSPECIFICATION DetSpec\nINVARIANTS TypeOK TerminationDetection Inv\nPROPERTIES Liveness\n",
         ("EWD840DetInit.tla", ewd_det_wrapper), ewd840_src, 4, True, True),
        ("TP-08 DieHard NotSolved (CEX)", "Leslie Lamport", "DieHard.tla", "DieHard.cfg", None, None, diehard_notsolved, 5, False, False),
        ("TP-09 MissionariesAndCannibals (CEX)", "Leslie Lamport", "MissionariesAndCannibals.tla", "MissionariesAndCannibals.cfg", None, None, mc_src, 5, False, False),
        ("TP-10 TwoPhase Mutant (no tmPrepared)", "Leslie Lamport (mutant)", None, None, None, None, twophase_bug, 4, False, False),
        ("TP-11 Peterson Mutant (no turn)", "tlaplus/Examples (mutant)", None, None, None, None, peterson_bug, 4, False, False),
        ("TP-12 EWD840 Mutant (no black stain)", "Edsger Dijkstra (mutant)", None, None, None, None, ewd840_bug, 4, False, False),
    ]

    def eval_tp_case(item: tuple) -> dict:
        cid, author, tla_name, cfg_file, cfg_text, wrapper, ilvm_src, mu64, expect_ok, exact_states = item
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            # 1. Upstream Official TLC 2.19 (when non-mutant)
            tlc_tag = "MUTANT_NEG"
            tlc_states = -1
            if tla_name is not None:
                for f in THIRD_PARTY_DIR.glob("*"):
                    if f.is_file():
                        shutil.copy2(f, tdp / f.name)
                if wrapper is not None:
                    (tdp / wrapper[0]).write_text(wrapper[1])
                use_cfg = cfg_file
                if cfg_text is not None:
                    (tdp / "run.cfg").write_text(cfg_text)
                    use_cfg = "run.cfg"
                rt = subprocess.run(
                    [java_bin, "-XX:+UseParallelGC", "-cp", str(tlc_jar), "tlc2.TLC", "-workers", "1", "-deadlock", "-config", use_cfg, tla_name],
                    cwd=tdp, capture_output=True, text=True, timeout=60,
                )
                tout = rt.stdout + "\n" + rt.stderr
                m_st = re.search(r"(\d+)\s+states generated,\s+(\d+)\s+distinct states found", tout)
                tlc_states = int(m_st.group(2)) if m_st else -1
                m_inv = re.search(r"Invariant (\S+) is violated", tout)
                tlc_tag = "OK" if rt.returncode == 0 else (f"INV:{m_inv.group(1)}" if m_inv else f"ERR({rt.returncode})")

            # 2. ILVM check + emit-lean
            sp = tdp / "spec.ilvm"
            sp.write_text(ilvm_src)
            lean_dir = tdp / "lean_out"
            ri = subprocess.run(
                [str(ilvm_bin), "check", str(sp), "--max-u64", str(mu64), "--emit-lean", str(lean_dir), "--format", "json"],
                capture_output=True, text=True, timeout=30,
            )
            ji = json.loads(ri.stdout) if ri.stdout.strip().startswith("{") else {"status": f"ERR({ri.returncode})"}
            ilvm_tag = "OK" if ji.get("status") == "OK" else (f"INV:{ji['violation']['invariant_id']}" if ji.get("violation") else str(ji.get("status")))
            ilvm_states = int(ji.get("states_explored", -1))

            # 3. Official Lean 4.36.0 (`#print axioms`, zero `sorryAx`)
            lean_proved: bool | None = None
            lean_s = 0.0
            lean_axioms: list[str] = []
            if lean_bin:
                lfiles = list(lean_dir.glob("*.lean"))
                if lfiles:
                    lf = lfiles[0]
                    lsrc = lf.read_text()
                    m_ns = re.search(r"namespace (\S+)", lsrc)
                    ns = m_ns.group(1) if m_ns else ""
                    lf.write_text(lsrc + f"\n#print axioms {ns}.unbounded_safety\n")
                    t0 = time.perf_counter()
                    try:
                        rl = subprocess.run([lean_bin, str(lf)], capture_output=True, text=True, timeout=lean_timeout_s)
                        lean_s = round(time.perf_counter() - t0, 2)
                        lout = rl.stdout + "\n" + rl.stderr
                        has_sorry = ("sorryAx" in lout) or ("declaration uses 'sorry'" in lout)
                        ax_blks = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", lout, re.S)
                        no_ax = [ln for ln in lout.splitlines() if "does not depend on any axioms" in ln]
                        lean_axioms = [f"[{', '.join(a.strip() for a in b.split(',') if a.strip())}]" for b in ax_blks] + no_ax
                        allowed = {"propext", "Classical.choice", "Quot.sound"}
                        bad_ax = any(not all(a.strip() in allowed for a in b.split(",") if a.strip()) for b in ax_blks)
                        lean_proved = (rl.returncode == 0) and (not has_sorry) and (not bad_ax) and (len(lean_axioms) >= 1)
                    except subprocess.TimeoutExpired:
                        lean_s = round(time.perf_counter() - t0, 2)
                        lean_proved = False
                else:
                    lean_proved = False

            tlc_match = (tla_name is None) or ((tlc_tag == "OK") == expect_ok)
            ilvm_match = (ilvm_tag == "OK") == expect_ok
            state_match = (not exact_states) or (ilvm_states == tlc_states)
            lean_match = (lean_proved is None) or (lean_proved == expect_ok)
            return {
                "case_id": cid,
                "author": author,
                "upstream_tla": tla_name or "(mutant)",
                "expect_ok": expect_ok,
                "exact_states_checked": exact_states,
                "tlc_tag": tlc_tag,
                "tlc_states": tlc_states,
                "ilvm_tag": ilvm_tag,
                "ilvm_states": ilvm_states,
                "lean_proved": lean_proved,
                "lean_seconds": lean_s,
                "lean_axioms": lean_axioms,
                "match": tlc_match and ilvm_match and state_match and lean_match,
                "state_match": state_match,
            }

    with concurrent.futures.ThreadPoolExecutor(max_workers=min(workers, 6)) as ex:
        case_results = list(ex.map(eval_tp_case, spec_cases))

    # 4. 4-Language Live Execution Closure across all 7 safe third-party specs!
    tck_summary: dict | None = None
    if closure_langs:
        safe_tck_items = [
            (cid, ilvm_src)
            for (cid, _, _, _, _, _, ilvm_src, _, expect_ok, _) in spec_cases
            if expect_ok
        ]
        go_bin = resolve_go_bin()
        javac_bin = resolve_javac_bin(java_bin)
        p4_tp = run_pillar4_execution_closure(
            ilvm_bin, safe_tck_items, [], workers, closure_langs, java_bin, javac_bin, go_bin
        )
        tck_summary = {
            "langs": p4_tp["langs"],
            "tck_matched": p4_tp["tck_matched"],
            "tck_total": p4_tp["tck_total"],
            **{f"tck_{lg}_ok": p4_tp.get(f"tck_{lg}_ok", 0) for lg in p4_tp["langs"]},
            "tck_failures": p4_tp["tck_failures"],
        }

    safe_cases = [r for r in case_results if r["expect_ok"]]
    neg_cases = [r for r in case_results if not r["expect_ok"]]
    return {
        "upstream_repo": manifest["upstream_repo"],
        "upstream_commit_sha": upstream_sha,
        "manifest_files_verified": sha_checked,
        "manifest_sha_mismatches": sha_mismatches,
        "matched": sum(1 for r in case_results if r["match"]),
        "total": len(case_results),
        "exact_state_matched": sum(1 for r in safe_cases if r["state_match"]),
        "exact_state_total": len(safe_cases),
        "lean_safe_proved": sum(1 for r in safe_cases if r["lean_proved"] is True),
        "lean_safe_total": len(safe_cases),
        "lean_negatives_rejected": sum(1 for r in neg_cases if r["lean_proved"] is False),
        "lean_negatives_total": len(neg_cases),
        "lean_checked": lean_bin is not None,
        "tck_4lang": tck_summary,
        "cases": case_results,
    }


# =============================================================================
# Pillar 8: Formal-Verification Theoretical Ceilings (Official Lean 4.36.0)
#   8a. Parameterized ∀ N : Nat Distributed Cluster & Multi-Term Raft Majority Quorum
#   8b. Unbounded Infinite-Trace WF/SF Temporal Liveness & Unbounded Nat Countdown
#   8c. CompCert-Style BitVec 64 Codegen Refinement & Strong Bisimulation
# =============================================================================

def run_pillar8_theoretical_ceilings(
    ilvm_bin: Path,
    lean_bin: str,
    workers: int = 4,
    lean_timeout_s: int = 240,
) -> dict:
    """
    Independently verify all 3 formal-verification theoretical ceilings using the
    real `ilvm` CLI emitters + official Lean 4 kernel (`#print axioms`, ZERO `sorryAx`,
    ZERO Mathlib, ZERO `Lean.ofReduceBool`), together with adversarial anti-vacuity
    negative cases that the Lean 4 kernel MUST reject.
    """
    ver_p = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, timeout=15)
    lean_version = ver_p.stdout.strip().splitlines()[0] if ver_p.stdout.strip() else "unknown"

    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}

    def verify_lean_theorems(
        label: str,
        subpillar: str,
        lean_src: str,
        required_theorems: list[str],
        expect_proved: bool,
    ) -> dict:
        m = re.search(r"namespace (\S+)", lean_src)
        ns = m.group(1) if m else ""
        extra = ""
        if expect_proved:
            for thm in required_theorems:
                extra += f"\n#print axioms {ns}.{thm}\n"
        with tempfile.TemporaryDirectory() as td:
            lf = Path(td) / "proof.lean"
            lf.write_text(lean_src + extra)
            t0 = time.perf_counter()
            try:
                lp = subprocess.run([lean_bin, str(lf)], capture_output=True, text=True, timeout=lean_timeout_s)
            except subprocess.TimeoutExpired:
                return {
                    "label": label,
                    "subpillar": subpillar,
                    "expect_proved": expect_proved,
                    "proved": False,
                    "passed": False,
                    "seconds": round(time.perf_counter() - t0, 2),
                    "theorems": required_theorems,
                    "axioms": [],
                    "err": "TIMEOUT",
                }
            dt = round(time.perf_counter() - t0, 2)
            out = (lp.stdout + "\n" + lp.stderr).strip()
            has_sorry = ("sorryAx" in out) or ("declaration uses 'sorry'" in out)
            axiom_blocks = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out, re.S)
            no_axiom_lines = [ln for ln in out.splitlines() if "does not depend on any axioms" in ln]
            axiom_lines = [
                f"depends on axioms: [{', '.join(a.strip() for a in blk.split(',') if a.strip())}]"
                for blk in axiom_blocks
            ] + no_axiom_lines
            bad_axiom = any(
                not all(ax.strip() in allowed_axioms for ax in blk.split(",") if ax.strip())
                for blk in axiom_blocks
            )
            proved = (
                lp.returncode == 0
                and (not has_sorry)
                and (not bad_axiom)
                and ((not expect_proved) or len(axiom_lines) >= len(required_theorems))
            )
            passed = proved if expect_proved else (lp.returncode != 0)
            rec = {
                "label": label,
                "subpillar": subpillar,
                "expect_proved": expect_proved,
                "proved": proved,
                "passed": passed,
                "seconds": dt,
                "theorems": required_theorems,
                "axioms": axiom_lines,
            }
            if not passed:
                errs = [ln for ln in out.splitlines() if "error:" in ln]
                rec["err"] = errs[0][:240] if errs else out[:240]
            return rec

    def emit_cli_lean(subcmd: str, spec_src: str, extra_args: list[str], emit_flag: str) -> dict[str, str]:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            sp = tdp / "spec.ilvm"
            sp.write_text(spec_src)
            cmd = [str(ilvm_bin), subcmd, str(sp)] + list(extra_args) + [emit_flag, str(tdp)]
            subprocess.run(cmd, capture_output=True, text=True, timeout=60)
            return {p.name: p.read_text() for p in sorted(tdp.glob("*.lean"))}

    # --- Prepare all Pillar 8 specs ---
    raft_src = (REPO_ROOT / "examples" / "distributed_leader_lease.ilvm").read_text()
    raft_buggy_src = raft_src.replace(
        "durable term, voted_in_term;",
        "durable term;",
    )
    assert raft_buggy_src != raft_src, "expected Raft durable voted_in_term mutation to apply"

    param_unrestricted_bcast_src = """
module param_quorum_bcast version 1
type Mode = enum { Init, Prepared, Acked }
state Peer {
  mode: Mode = Init,
  monotonic epoch: u64 = 0,
}
effects {
  mutating send_prep(ep: u64) -> ();
}
invariant INV_ACK_EPOCH "Acked implies positive epoch" {
  mode == Acked => epoch >= 1
}
flow propose() requires mode == Init && epoch == 0 {
  epoch = epoch + 1;
  mode = Prepared;
  @bcast
  perform send_prep(epoch) on {
    Rejected | Ambiguous => { return Err("retry"); }
  };
  return Ok();
}
flow on_prep(ep: u64) requires ep >= 1 && ep <= 1 && mode == Init {
  epoch = ep;
  mode = Acked;
  return Ok();
}
cluster 3 {
  route broadcast send_prep -> on_prep;
  durable epoch;
  all_nodes INV_ALL_BOUNDED "Every node keeps valid mode" {
    mode == Acked => epoch >= 1
  }
  quorum_support(2) INV_ACK_HAS_PROPOSER "Any Acked node is backed by >= 2 nodes with epoch >= 1" {
    mode == Acked => epoch >= 1
  }
}
"""

    liveness_retry_src = (REPO_ROOT / "examples" / "liveness_retry_ok.ilvm").read_text()
    liveness_livelock_src = (REPO_ROOT / "examples" / "liveness_livelock_buggy.ilvm").read_text()

    unbounded_retry_counter_src = """
module unbounded_retry_counter version 1
type Phase = enum { Idle, Working, Done }
state Job {
  phase: Phase = Idle,
  monotonic retries: u64 = 0,
}
effects {
  mutating step_io() -> ();
}
eventually LIVE_FINISH "Even with unbounded retries:u64 growing on every fault, Working ~> Done under SF" {
  phase == Working ~> phase == Done
}
flow run() requires phase == Idle || phase == Working {
  phase = Working;
  @do_io
  perform step_io() on {
    Rejected  => { retries = retries + 1; return Err("retry"); }
    Ambiguous => { retries = retries + 1; return Err("amb_retry"); }
  };
  phase = Done;
}
"""

    unbounded_countdown_src = """
module unbounded_nat_countdown version 1
type Phase = enum { Idle, Running, Done }
state Counter {
  phase: Phase = Idle,
  remaining: u64 = 0,
}
effects { readonly noop() -> (); }
eventually LIVE_DONE "For ANY unbounded starting remaining:Nat, Running ~> Done under WF" {
  phase == Running ~> phase == Done
}
flow start(n: u64) requires phase == Idle {
  remaining = n;
  phase = Running;
}
flow tick() requires phase == Running && remaining > 0 {
  remaining = remaining - 1;
}
flow finish() requires phase == Running && remaining == 0 {
  phase = Done;
}
"""

    # Emit Lean files via real CLI (fast, <1s total)
    raft_param_files = emit_cli_lean("cluster-check", raft_src, ["--max-states", "1000"], "--emit-lean-param")
    raft_buggy_param_files = emit_cli_lean("cluster-check", raft_buggy_src, ["--max-states", "1000"], "--emit-lean-param")
    bcast_param_files = emit_cli_lean("cluster-check", param_unrestricted_bcast_src, ["--max-states", "1000"], "--emit-lean-param")

    raft_param_general = next(v for k, v in raft_param_files.items() if k.endswith("_param.lean"))
    raft_param_quorum = next(v for k, v in raft_param_files.items() if k.endswith("_param_quorum.lean"))
    raft_buggy_param_general = next(v for k, v in raft_buggy_param_files.items() if k.endswith("_param.lean"))
    raft_buggy_param_quorum = next(v for k, v in raft_buggy_param_files.items() if k.endswith("_param_quorum.lean"))
    raft_weak_quorum_mut = raft_param_quorum.replace("2 * countFin", "2 * countFin").replace(" > N", " >= N")
    assert raft_weak_quorum_mut != raft_param_quorum, "expected weak quorum mutation (> N -> >= N) to apply"
    bcast_param_general = next(v for k, v in bcast_param_files.items() if k.endswith("_param.lean"))

    live_retry_lean = next(iter(emit_cli_lean("check", liveness_retry_src, ["--fairness", "strong"], "--emit-lean-liveness").values()))
    live_unbounded_retry_lean = next(iter(emit_cli_lean("check", unbounded_retry_counter_src, ["--fairness", "strong"], "--emit-lean-liveness").values()))
    live_countdown_lean = next(iter(emit_cli_lean("check", unbounded_countdown_src, ["--fairness", "weak"], "--emit-lean-liveness").values()))
    live_livelock_lean = next(iter(emit_cli_lean("check", liveness_livelock_src, ["--fairness", "strong"], "--emit-lean-liveness").values()))
    live_retry_wf_only_lean = next(iter(emit_cli_lean("check", liveness_retry_src, ["--fairness", "weak"], "--emit-lean-liveness").values()))

    ref_specs = [
        ("8c-1 sandbox_migrate_v1 (BitVec64 BitmaskSet + 4 CPs)", "examples/sandbox_migrate_v1.ilvm"),
        ("8c-2 quorum_ec_write (BitVec64 3-variant Disk + quorum)", "examples/quorum_ec_write.ilvm"),
        ("8c-3 codex_agent_harness (quorum + Secret + Map)", "examples/codex_agent_harness.ilvm"),
        ("8c-4 frontend_checkout_flow (opaque Wolper + Option)", "examples/frontend_checkout_flow.ilvm"),
    ]
    ref_emitted: dict[str, str] = {}
    for lbl, rel in ref_specs:
        src_txt = (REPO_ROOT / rel).read_text()
        ref_emitted[lbl] = next(iter(emit_cli_lean("check", src_txt, [], "--emit-lean-refinement").values()))

    sb_ref = ref_emitted[ref_specs[0][0]]
    sb_ref_bad_bitmask = sb_ref.replace(
        "⟨s.bits &&& ~~~((1#64) <<< BitmaskSet_NodeId.tag e)⟩",
        "⟨s.bits ||| ((1#64) <<< BitmaskSet_NodeId.tag e)⟩",
    )
    assert sb_ref_bad_bitmask != sb_ref, "expected BitmaskSet_NodeId.remove mutation to apply"
    sb_ref_bad_guard = re.sub(
        r"(        if )([^\n]+)( then StepResult\.Ok )",
        r"\1True\3",
        sb_ref,
        count=1,
    )
    assert sb_ref_bad_guard != sb_ref, "expected execStep guard mutation to apply"
    # 3rd compiler bug: missing transition arm (breaks execStep_complete)
    last_ok_idx = sb_ref.rfind("StepResult.Ok { state :=")
    assert last_ok_idx > 0, "expected StepResult.Ok arm in execStep"
    # Replace just the `StepResult.Ok { ... }` expression up to ` else` or end-of-line
    else_idx = sb_ref.find(" else StepResult.Rejected", last_ok_idx)
    eol = sb_ref.find("\n", last_ok_idx)
    cut_end = else_idx if (else_idx != -1 and else_idx < eol) else eol
    sb_ref_bad_arm = sb_ref[:last_ok_idx] + 'StepResult.Rejected "dropped_arm"' + sb_ref[cut_end:]

    jobs: list[tuple[str, str, str, list[str], bool]] = [
        # 8a: Parameterized ∀ N Cluster Proofs
        (
            "8a-1 Raft cluster parameterized (∀ N ≤ 3 Fin N + ALL 5 FAULTS)",
            "8a_param_cluster",
            raft_param_general,
            ["unbounded_param_cluster_safety", "unbounded_param_calm_monotonic_term"],
            True,
        ),
        (
            "8a-2 Raft Majority-Quorum (∀ N : Nat, ∀ term : Nat, ALL 5 FAULTS)",
            "8a_param_cluster",
            raft_param_quorum,
            [
                "quorum_intersection",
                "unbounded_param_raft_election_safety",
                "unbounded_param_raft_quorum_support",
                "unbounded_param_calm_monotonic_term",
            ],
            True,
        ),
        (
            "8a-3 Unrestricted ∀ N : Nat Broadcast quorum_support(2) + CALM",
            "8a_param_cluster",
            bcast_param_general,
            ["unbounded_param_cluster_safety", "unbounded_param_calm_monotonic_epoch"],
            True,
        ),
        (
            "8a-NEG1 Buggy Raft §5.2 volatile vote (param general)",
            "8a_param_cluster",
            raft_buggy_param_general,
            ["unbounded_param_cluster_safety"],
            False,
        ),
        (
            "8a-NEG2 Buggy Raft §5.2 volatile vote (∀ N majority quorum)",
            "8a_param_cluster",
            raft_buggy_param_quorum,
            ["unbounded_param_raft_election_safety"],
            False,
        ),
        (
            "8a-NEG3 Weak quorum 2*v >= N (even-N split-brain)",
            "8a_param_cluster",
            raft_weak_quorum_mut,
            ["quorum_intersection"],
            False,
        ),
        # 8b: Unbounded Infinite-Trace WF/SF Liveness Proofs
        (
            "8b-1 examples/liveness_retry_ok.ilvm (SF1 infinite trace)",
            "8b_unbounded_liveness",
            live_retry_lean,
            ["unbounded_safety", "unbounded_liveness_LIVE_FINISH"],
            True,
        ),
        (
            "8b-2 Unbounded growing retries : Nat retry loop (SF1)",
            "8b_unbounded_liveness",
            live_unbounded_retry_lean,
            ["unbounded_safety", "unbounded_liveness_LIVE_FINISH"],
            True,
        ),
        (
            "8b-3 Unbounded arbitrary n : Nat countdown (WF + rank_leads_to)",
            "8b_unbounded_liveness",
            live_countdown_lean,
            ["unbounded_liveness_LIVE_DONE"],
            True,
        ),
        (
            "8b-NEG1 examples/liveness_livelock_buggy.ilvm (livelock)",
            "8b_unbounded_liveness",
            live_livelock_lean,
            ["unbounded_liveness_LIVE_FINISH"],
            False,
        ),
        (
            "8b-NEG2 liveness_retry_ok under WF-only (insufficient fairness)",
            "8b_unbounded_liveness",
            live_retry_wf_only_lean,
            ["unbounded_liveness_LIVE_FINISH"],
            False,
        ),
        # 8c: CompCert-Style Codegen Refinement & Strong Bisimulation
        *[
            (
                lbl,
                "8c_codegen_refinement",
                ref_emitted[lbl],
                ["init_refines", "execStep_sound", "execStep_complete", "compiled_exec_safety"],
                True,
            )
            for lbl, _ in ref_specs
        ],
        (
            "8c-NEG1 Compiler bug: WrongBitmaskRemove (||| instead of &&& ~~~)",
            "8c_codegen_refinement",
            sb_ref_bad_bitmask,
            ["execStep_sound"],
            False,
        ),
        (
            "8c-NEG2 Compiler bug: Dropped precondition guard in execStep",
            "8c_codegen_refinement",
            sb_ref_bad_guard,
            ["execStep_sound"],
            False,
        ),
        (
            "8c-NEG3 Compiler bug: Dropped transition arm (breaks completeness)",
            "8c_codegen_refinement",
            sb_ref_bad_arm,
            ["execStep_complete"],
            False,
        ),
    ]

    with concurrent.futures.ThreadPoolExecutor(max_workers=min(workers, 4)) as ex:
        results = list(
            ex.map(lambda j: verify_lean_theorems(j[0], j[1], j[2], j[3], j[4]), jobs)
        )

    def summarize(sp: str) -> dict:
        sub = [r for r in results if r["subpillar"] == sp]
        pos = [r for r in sub if r["expect_proved"]]
        neg = [r for r in sub if not r["expect_proved"]]
        return {
            "proved": sum(1 for r in pos if r["passed"]),
            "total": len(pos),
            "theorems_verified": sum(len(r["theorems"]) for r in pos if r["passed"]),
            "negatives_rejected": sum(1 for r in neg if r["passed"]),
            "negatives_total": len(neg),
        }

    s8a = summarize("8a_param_cluster")
    s8b = summarize("8b_unbounded_liveness")
    s8c = summarize("8c_codegen_refinement")
    pos_all = [r for r in results if r["expect_proved"]]
    neg_all = [r for r in results if not r["expect_proved"]]
    return {
        "lean_version": lean_version,
        "param_cluster": s8a,
        "unbounded_liveness": s8b,
        "codegen_refinement": s8c,
        "proved": sum(1 for r in pos_all if r["passed"]),
        "total": len(pos_all),
        "theorems_verified": sum(len(r["theorems"]) for r in pos_all if r["passed"]),
        "negatives_rejected": sum(1 for r in neg_all if r["passed"]),
        "negatives_total": len(neg_all),
        "cases": results,
        "failures": [r for r in results if not r["passed"]],
    }


def run_pillar9_minimal_tcb_frontier(
    ilvm_bin: Path,
    lean_bin: str,
    workers: int = 4,
    lean_timeout_s: int = 480,
    export_bundle_dir: Path | None = None,
    require_sandbox: bool = False,
    tcb_fuzz_count: int = 0,
    tcb_fuzz_seed: int = 20260409,
) -> dict:
    """
    Pillar 9: Minimal-TCB Pareto Frontier (Official Lean 4.36.0 + 6 Independent Proof Kernels):
      - 9a Real-Source 4-Language Translation Validation (`emit/rust.rs`, `typescript.rs`,
           `go.rs`, `java.rs` parsed independently via `syn`, `oxc_parser`, `tree-sitter-go`,
           `tree-sitter-java` and proved strongly bisimilar in Lean 4, zero `sorryAx`)
           + 6 real target-source anti-vacuity mutations across all 4 languages!
      - 9b Event-Labeled Certified CPS Lowering (`crates/ilvm-core/src/lower.rs` out of TCB)
           across 5 flagship specs + 3 lowering anti-vacuity negatives!
      - 9c 6-Kernel Independent Paranoid Proof Attestation (`lean`, `leanchecker-paranoid`,
           `lean4lean`, `nanoda` Rust, `con-leche`, `con-ron` via `ilvm attest-lean --paranoid`)
           across all 5 proof families + 2 tampered proof negatives (`sorryAx` & forged `axiom`)!
    """
    lv = subprocess.run([lean_bin, "--version"], capture_output=True, text=True)
    lean_version = lv.stdout.strip().splitlines()[0] if lv.stdout.strip() else "lean"

    tv_theorems = [
        "tv_init_refines",
        "tv_invariants_exact",
        "tv_execStep_sound",
        "tv_execStep_complete",
        "tv_compiled_exec_safety",
    ]
    lowering_theorems = [
        "lowering_init_sim",
        "lowering_forward_sim",
        "lowering_backward_sim",
        "ast_unbounded_safety",
    ]

    def verify_lean_theorems(
        label: str,
        subpillar: str,
        lean_src: str,
        theorems: list[str],
        expect_proved: bool,
    ) -> dict:
        t0 = time.perf_counter()
        ns_m = re.search(r"^namespace\s+([A-Za-z0-9_]+)\s*$", lean_src, re.MULTILINE)
        ns = ns_m.group(1) if ns_m else ""
        check_src = lean_src + "\n"
        for th in theorems:
            fq = f"{ns}.{th}" if ns and "." not in th else th
            check_src += f"#print axioms {fq}\n"
        with tempfile.TemporaryDirectory(prefix="ilvm_p9_") as td:
            fp = Path(td) / "check.lean"
            fp.write_text(check_src)
            try:
                p = subprocess.run(
                    [lean_bin, str(fp)],
                    capture_output=True,
                    text=True,
                    timeout=lean_timeout_s,
                )
            except subprocess.TimeoutExpired:
                return {
                    "label": label,
                    "subpillar": subpillar,
                    "expect_proved": expect_proved,
                    "passed": False,
                    "proved": False,
                    "theorems": theorems,
                    "seconds": round(time.perf_counter() - t0, 2),
                    "err": f"timeout>{lean_timeout_s}s",
                }
        out = p.stdout + "\n" + p.stderr
        has_sorry = ("sorryAx" in out) or ("declaration uses 'sorry'" in out)
        has_forbidden = ("Lean.ofReduceBool" in out) or ("Lean.trustCompiler" in out)
        axioms_found = all(
            (f"{th}' depends on axioms:" in out)
            or (f"{th}' does not depend on any axioms" in out)
            for th in theorems
        )
        proved = (p.returncode == 0) and (not has_sorry) and (not has_forbidden) and axioms_found
        passed = proved if expect_proved else (not proved)
        err_snip = ""
        if not passed:
            err_lines = [l for l in out.splitlines() if "error" in l.lower() or "sorry" in l.lower()]
            err_snip = "\n".join(err_lines[:6]) or out[-300:]
        return {
            "label": label,
            "subpillar": subpillar,
            "expect_proved": expect_proved,
            "passed": passed,
            "proved": proved,
            "theorems": theorems,
            "seconds": round(time.perf_counter() - t0, 2),
            "err": err_snip,
        }

    # --- Build 9a real-source TV jobs (4 flagship specs x 4 languages = 16 targets + 6 real-source mutations) ---
    tv_specs = [
        ("sandbox_migrate_v1", REPO_ROOT / "examples/sandbox_migrate_v1.ilvm"),
        ("quorum_ec_write", REPO_ROOT / "examples/quorum_ec_write.ilvm"),
        ("codex_agent_harness", REPO_ROOT / "examples/codex_agent_harness.ilvm"),
        ("frontend_checkout_flow", REPO_ROOT / "examples/frontend_checkout_flow.ilvm"),
    ]
    lang_specs = [
        ("rust", "rs"),
        ("ts", "ts"),
        ("go", "go"),
        ("java", "java"),
    ]

    lean_jobs: list[tuple[str, str, str, list[str], bool]] = []
    emitted_sources: dict[tuple[str, str], str] = {}
    saved_proofs: dict[str, str] = {}

    with tempfile.TemporaryDirectory(prefix="ilvm_p9_gen_") as td:
        tdp = Path(td)
        for sname, spath in tv_specs:
            gdir = tdp / f"gen_{sname}"
            p_bld = subprocess.run(
                [str(ilvm_bin), "build", str(spath), "--emit", "rust,ts,go,java", "--out", str(gdir)],
                capture_output=True,
                text=True,
            )
            if p_bld.returncode != 0:
                raise RuntimeError(f"ilvm build failed for {sname}: {p_bld.stderr}")
            for lg, ext in lang_specs:
                matches = sorted(gdir.glob(f"*.{ext}"))
                if not matches:
                    raise RuntimeError(f"missing emitted .{ext} for {sname} in {gdir}")
                tfile = matches[0]
                emitted_sources[(sname, lg)] = tfile.read_text()
                tv_dir = tdp / f"tv_{sname}_{lg}"
                p_tv = subprocess.run(
                    [
                        str(ilvm_bin),
                        "tv-check",
                        str(spath),
                        "--target-file",
                        str(tfile),
                        "--emit-lean",
                        str(tv_dir),
                        "--format",
                        "json",
                    ],
                    capture_output=True,
                    text=True,
                )
                if p_tv.returncode != 0:
                    raise RuntimeError(f"ilvm tv-check failed for {sname}.{ext}: {p_tv.stderr}")
                tv_meta = json.loads(p_tv.stdout)
                tv_lean_src = Path(tv_meta["lean_file"]).read_text()
                if sname == "sandbox_migrate_v1" and lg == "rust":
                    saved_proofs["9a_sandbox_rust_tv"] = tv_lean_src
                lean_jobs.append(
                    (
                        f"9a {sname}.{ext} ({lg.upper()} real-AST TV)",
                        "9a_real_source_tv",
                        tv_lean_src,
                        tv_theorems,
                        True,
                    )
                )

        # 6 real target-source anti-vacuity mutations across Rust, TypeScript, Go, Java!
        sb_rs = emitted_sources[("sandbox_migrate_v1", "rust")]
        q_ts = emitted_sources[("quorum_ec_write", "ts")]
        sb_go = emitted_sources[("sandbox_migrate_v1", "go")]
        q_java = emitted_sources[("quorum_ec_write", "java")]
        ts_dup_guard = (
            'if (((quorumOkMask | quorumRejMask | quorumAmbMask) & bit) !== 0) '
            'return { ok: false, code: "MISMATCHED_OUTCOME", message: "duplicate quorum branch outcome" };'
        )
        tv_muts = [
            (
                "9a-NEG1 Rust bitmask remove corrupted (`&= !mask` -> `|= mask`)",
                REPO_ROOT / "examples/sandbox_migrate_v1.ilvm",
                "rs",
                sb_rs.replace("self.0 &= !mask;", "self.0 |= mask;"),
                sb_rs,
            ),
            (
                "9a-NEG2 Rust flow guard weakened (`(target != self.state.owner)` -> `true`)",
                REPO_ROOT / "examples/sandbox_migrate_v1.ilvm",
                "rs",
                sb_rs.replace("(target != self.state.owner)", "true"),
                sb_rs,
            ),
            (
                "9a-NEG3 Rust InMemoryPort::execute effect-apply corrupted",
                REPO_ROOT / "examples/sandbox_migrate_v1.ilvm",
                "rs",
                sb_rs.replace("state.live_nodes.remove(&(node));", "state.live_nodes.insert(node);"),
                sb_rs,
            ),
            (
                "9a-NEG4 TypeScript quorum duplicate-branch guard deleted",
                REPO_ROOT / "examples/quorum_ec_write.ilvm",
                "ts",
                q_ts.replace(ts_dup_guard, ""),
                q_ts,
            ),
            (
                "9a-NEG5 Go state phase assignment corrupted",
                REPO_ROOT / "examples/sandbox_migrate_v1.ilvm",
                "go",
                sb_go.replace("state.Phase = PhaseRunning", "state.Phase = PhaseMigrating", 1),
                sb_go,
            ),
            (
                "9a-NEG6 Java quorum threshold weakened (`okCnt >= 2` -> `okCnt >= 1`)",
                REPO_ROOT / "examples/quorum_ec_write.ilvm",
                "java",
                q_java.replace("if (okCnt >= 2)", "if (okCnt >= 1)"),
                q_java,
            ),
        ]
        for mi, (mlabel, spath, ext, mutated_src, orig_src) in enumerate(tv_muts):
            assert mutated_src != orig_src, f"mutation {mlabel} had no effect!"
            mfile = tdp / f"mut_{mi}.{ext}"
            mfile.write_text(mutated_src)
            mdir = tdp / f"mut_tv_{mi}"
            p_tv = subprocess.run(
                [
                    str(ilvm_bin),
                    "tv-check",
                    str(spath),
                    "--target-file",
                    str(mfile),
                    "--emit-lean",
                    str(mdir),
                    "--format",
                    "json",
                ],
                capture_output=True,
                text=True,
            )
            if p_tv.returncode != 0:
                raise RuntimeError(f"ilvm tv-check failed on mutated {mlabel}: {p_tv.stderr}")
            tv_meta = json.loads(p_tv.stdout)
            lean_jobs.append(
                (
                    mlabel,
                    "9a_real_source_tv",
                    Path(tv_meta["lean_file"]).read_text(),
                    tv_theorems,
                    False,
                )
            )

        # --- Build 9b Event-Labeled Certified CPS Lowering jobs (5 flagship specs + 3 faults) ---
        lowering_specs = [
            ("sandbox_migrate_v1", REPO_ROOT / "examples/sandbox_migrate_v1.ilvm"),
            ("quorum_ec_write", REPO_ROOT / "examples/quorum_ec_write.ilvm"),
            ("codex_agent_harness", REPO_ROOT / "examples/codex_agent_harness.ilvm"),
            ("frontend_checkout_flow", REPO_ROOT / "examples/frontend_checkout_flow.ilvm"),
            ("liveness_retry_ok", REPO_ROOT / "examples/liveness_retry_ok.ilvm"),
        ]
        sb_lowering_src = ""
        for sname, spath in lowering_specs:
            ldir = tdp / f"low_{sname}"
            p_low = subprocess.run(
                [str(ilvm_bin), "check", str(spath), "--emit-lean-lowering", str(ldir)],
                capture_output=True,
                text=True,
            )
            if p_low.returncode != 0:
                raise RuntimeError(f"ilvm check --emit-lean-lowering failed on {sname}: {p_low.stderr}")
            lfile = next(ldir.glob("*_lowering.lean"))
            lsrc = lfile.read_text()
            if sname == "sandbox_migrate_v1":
                sb_lowering_src = lsrc
                saved_proofs["9b_sandbox_lowering"] = lsrc
            lean_jobs.append(
                (
                    f"9b {sname} (Event-Labeled Certified CPS Lowering)",
                    "9b_certified_lowering",
                    lsrc,
                    lowering_theorems,
                    True,
                )
            )

        # 3 Lowering fault negatives (corrupting lowered `IrStepLbl` relative to raw `AstStep`):
        low_bad_tail = sb_lowering_src.replace(
            "CheckpointFrame.v1_snapshot (parg_0) (old) (target) (old) (parg_0)",
            "CheckpointFrame.Idle",
        )
        assert low_bad_tail != sb_lowering_src
        low_bad_swap = sb_lowering_src.replace(
            "LowerEvent.Ev_cp_bump_rej { state := { __s with phase := Phase.Running }",
            "LowerEvent.Ev_cp_bump_rej { state := { __s with phase := Phase.NeedsReconcile }",
        )
        assert low_bad_swap != sb_lowering_src
        low_bad_guard = sb_lowering_src.replace(
            "  | lbl_flow_migrate_p0 (__s : Sandbox) (__p_target : NodeId) : (((((__s.phase) = (Phase.Running))) ∧ (((__p_target) ≠ (__s.owner))))) →",
            "  | lbl_flow_migrate_p0 (__s : Sandbox) (__p_target : NodeId) :",
        )
        assert low_bad_guard != sb_lowering_src

        lean_jobs.extend([
            (
                "9b-NEG1 Lowering fault: Drop tail continuation after @bump checkpoint",
                "9b_certified_lowering",
                low_bad_tail,
                lowering_theorems,
                False,
            ),
            (
                "9b-NEG2 Lowering fault: Swap Rejected vs Ambiguous handler on @bump",
                "9b_certified_lowering",
                low_bad_swap,
                lowering_theorems,
                False,
            ),
            (
                "9b-NEG3 Lowering fault: Drop flow precondition guard in lowered IR",
                "9b_certified_lowering",
                low_bad_guard,
                lowering_theorems,
                False,
            ),
        ])

        # Prepare additional proof files for 9c 6-Kernel Paranoid Attestation
        sb_safe_dir = tdp / "p9c_safe"
        subprocess.run(
            [str(ilvm_bin), "check", str(REPO_ROOT / "examples/sandbox_migrate_v1.ilvm"), "--emit-lean", str(sb_safe_dir)],
            capture_output=True,
            text=True,
            check=True,
        )
        saved_proofs["9c_single_frame_safety"] = next(sb_safe_dir.glob("*.lean")).read_text()

        raft_dir = tdp / "p9c_raft"
        subprocess.run(
            [str(ilvm_bin), "cluster-check", str(REPO_ROOT / "examples/distributed_leader_lease.ilvm"), "--emit-lean-param", str(raft_dir)],
            capture_output=True,
            text=True,
            check=True,
        )
        saved_proofs["9c_param_raft_quorum"] = next(raft_dir.glob("*_param.lean")).read_text()

        live_dir = tdp / "p9c_live"
        subprocess.run(
            [str(ilvm_bin), "check", str(REPO_ROOT / "examples/liveness_retry_ok.ilvm"), "--emit-lean-liveness", str(live_dir)],
            capture_output=True,
            text=True,
            check=True,
        )
        saved_proofs["9c_unbounded_liveness"] = next(live_dir.glob("*_liveness.lean")).read_text()

    with concurrent.futures.ThreadPoolExecutor(max_workers=min(workers, 4)) as ex:
        results_9ab = list(
            ex.map(lambda j: verify_lean_theorems(j[0], j[1], j[2], j[3], j[4]), lean_jobs)
        )

    # --- Run 9c 6-Kernel Independent Paranoid Proof Attestation (5 families + offline .ndjson re-check + tampered negatives) ---
    attest_specs = [
        (
            "single_frame_safety",
            "9c-1 Single-Frame Unbounded Safety (6-Kernel Paranoid)",
            saved_proofs["9c_single_frame_safety"],
            ["SandboxMigrateV1.unbounded_safety"],
            True,
        ),
        (
            "param_raft_quorum",
            "9c-2 ∀N Majority-Quorum Raft Election Safety (6-Kernel Paranoid)",
            saved_proofs["9c_param_raft_quorum"],
            ["DistributedLeaderLeaseClusterParamV1.unbounded_param_cluster_safety"],
            True,
        ),
        (
            "unbounded_liveness",
            "9c-3 Unbounded WF/SF Liveness Ranking Proof (6-Kernel Paranoid)",
            saved_proofs["9c_unbounded_liveness"],
            ["LivenessRetryOkV1.unbounded_liveness_LIVE_FINISH"],
            True,
        ),
        (
            "real_source_rust_tv",
            "9c-4 Pillar 9a Real-Source Rust TV Bisimulation (6-Kernel Paranoid)",
            saved_proofs["9a_sandbox_rust_tv"],
            [f"SandboxMigrateV1.{t}" for t in tv_theorems],
            True,
        ),
        (
            "certified_cps_lowering",
            "9c-5 Pillar 9b Event-Labeled Certified CPS Lowering (6-Kernel Paranoid)",
            saved_proofs["9b_sandbox_lowering"],
            [f"SandboxMigrateV1.{t}" for t in lowering_theorems],
            True,
        ),
        (
            "neg_sorry",
            "9c-NEG1 Tampered `sorry` proof rejected by 6-Kernel Attestation",
            "namespace BadSorry\ntheorem fake_safety : 1 = 2 := by sorry\nend BadSorry\n",
            ["BadSorry.fake_safety"],
            False,
        ),
        (
            "neg_axiom",
            "9c-NEG2 Forged custom `axiom` rejected by 6-Kernel Attestation",
            "namespace BadAx\naxiom forged_backdoor : 1 = 2\ntheorem fake_safety : 1 = 2 := forged_backdoor\nend BadAx\n",
            ["BadAx.fake_safety"],
            False,
        ),
        (
            "neg_missing_theorem",
            "9c-NEG4 Nonexistent theorem name rejected fail-closed (no 0-decl vacuity)",
            saved_proofs["9c_single_frame_safety"],
            ["SandboxMigrateV1.nonexistent_phantom_theorem"],
            False,
        ),
    ]

    proofs_dir: Path | None = None
    if export_bundle_dir is not None:
        proofs_dir = export_bundle_dir / "proofs"
        proofs_dir.mkdir(parents=True, exist_ok=True)

    def run_attest_case(item: tuple[str, str, str, list[str], bool]) -> dict:
        slug, label, src_text, thms, expect_ok = item
        t0 = time.perf_counter()
        export_target: Path | None = (
            proofs_dir / f"{slug}.ndjson"
            if (proofs_dir is not None and expect_ok)
            else None
        )
        with tempfile.TemporaryDirectory(prefix="ilvm_p9c_") as td:
            fp = Path(td) / "proof.lean"
            fp.write_text(src_text)
            cmd = [
                str(ilvm_bin),
                "attest-lean",
                str(fp),
                "--theorems",
                ",".join(thms),
                "--paranoid",
                "--lean-bin",
                lean_bin,
                "--format",
                "json",
            ]
            if require_sandbox:
                cmd.append("--require-sandbox")
            if export_target is not None:
                cmd.extend(["--export-out", str(export_target)])
            p = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                timeout=lean_timeout_s,
            )
        sec = round(time.perf_counter() - t0, 2)
        meta: dict = {}
        try:
            meta = json.loads(p.stdout)
        except Exception:
            meta = {"passed": False, "error": (p.stdout + "\n" + p.stderr).strip()[:300]}
        sandboxed = bool(meta.get("sandboxed", False))
        attested = (
            p.returncode == 0
            and bool(meta.get("passed"))
            and int(meta.get("kernels_count", 0)) >= 6
            and int(meta.get("declarations_checked", 0)) > 0
            and len(meta.get("forbidden_axioms", [])) == 0
            and (sandboxed or not require_sandbox)
            and (export_target is None or export_target.is_file())
        )
        passed = attested if expect_ok else (not attested and p.returncode != 0)
        return {
            "slug": slug,
            "label": label,
            "subpillar": "9c_6kernel_attestation",
            "expect_proved": expect_ok,
            "passed": passed,
            "proved": attested,
            "sandboxed": sandboxed,
            "theorems": thms,
            "kernels_count": int(meta.get("kernels_count", 0)),
            "kernels_accepted": meta.get("kernels_accepted", []),
            "axioms": meta.get("axioms", []),
            "forbidden_axioms": meta.get("forbidden_axioms", []),
            "export_bytes": int(meta.get("export_bytes", 0)),
            "export_sha256": meta.get("export_sha256"),
            "export_file": str(export_target) if (export_target and export_target.is_file()) else None,
            "seconds": sec,
            "err": "" if passed else str(meta.get("error") or p.stderr.strip()[:240]),
        }

    # Run 9c cases with concurrency <= 2 to keep RAM comfortable across 6 kernels
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(workers, 2)) as ex:
        results_9c = list(ex.map(run_attest_case, attest_specs))

    # Decoupled offline `.ndjson` proof-bundle re-verification + tampered `.ndjson` rejection + zero-ILVM script
    export_bundle_meta: dict | None = None
    results_9c_offline: list[dict] = []
    if export_bundle_dir is not None and proofs_dir is not None:
        exported_cases = [
            r for r in results_9c if r["expect_proved"] and r.get("export_file")
        ]

        def run_offline_export_case(rec: dict) -> dict:
            ef = Path(rec["export_file"])
            t0 = time.perf_counter()
            cmd = [
                str(ilvm_bin),
                "attest-lean",
                "--from-export",
                str(ef),
                "--paranoid",
                "--lean-bin",
                lean_bin,
                "--format",
                "json",
            ]
            if require_sandbox:
                cmd.append("--require-sandbox")
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=lean_timeout_s)
            sec = round(time.perf_counter() - t0, 2)
            try:
                meta = json.loads(p.stdout)
            except Exception:
                meta = {"passed": False, "error": (p.stdout + "\n" + p.stderr).strip()[:300]}
            sandboxed = bool(meta.get("sandboxed", False))
            ok = (
                p.returncode == 0
                and bool(meta.get("passed"))
                and meta.get("mode") == "from_export"
                and int(meta.get("compile_ms", -1)) == 0
                and int(meta.get("export_ms", -1)) == 0
                and int(meta.get("kernels_count", 0)) >= 6
                and int(meta.get("declarations_checked", 0)) > 0
                and len(meta.get("forbidden_axioms", [])) == 0
                and meta.get("export_sha256") == rec.get("export_sha256")
                and (sandboxed or not require_sandbox)
            )
            return {
                "slug": f"offline_{rec['slug']}",
                "label": f"9c-OFFLINE {ef.name} (Zero-Elaborator 6-Kernel Re-Check)",
                "subpillar": "9c_offline_export",
                "expect_proved": True,
                "passed": ok,
                "proved": ok,
                "sandboxed": sandboxed,
                "theorems": [],
                "kernels_count": int(meta.get("kernels_count", 0)),
                "kernels_accepted": meta.get("kernels_accepted", []),
                "axioms": meta.get("axioms", []),
                "forbidden_axioms": meta.get("forbidden_axioms", []),
                "export_bytes": int(meta.get("export_bytes", 0)),
                "export_sha256": meta.get("export_sha256"),
                "seconds": sec,
                "err": "" if ok else str(meta.get("error") or p.stderr.strip()[:240]),
            }

        with concurrent.futures.ThreadPoolExecutor(max_workers=min(workers, 2)) as ex:
            results_9c_offline = list(ex.map(run_offline_export_case, exported_cases))

        # 9c-NEG3: Tampered `.ndjson` proof cone MUST be rejected fail-closed!
        if exported_cases:
            src_ndjson = Path(exported_cases[0]["export_file"])
            t0 = time.perf_counter()
            with tempfile.TemporaryDirectory(prefix="ilvm_p9_tamper_") as td:
                tampered_fp = Path(td) / "tampered_export.ndjson"
                tampered_fp.write_text(
                    src_ndjson.read_text()
                    + '\n{"axiom":{"name":1,"type":0,"levelParams":[]}}\n'
                )
                cmd = [
                    str(ilvm_bin),
                    "attest-lean",
                    "--from-export",
                    str(tampered_fp),
                    "--paranoid",
                    "--lean-bin",
                    lean_bin,
                    "--format",
                    "json",
                ]
                if require_sandbox:
                    cmd.append("--require-sandbox")
                pt = subprocess.run(cmd, capture_output=True, text=True, timeout=lean_timeout_s)
            sec = round(time.perf_counter() - t0, 2)
            try:
                tmeta = json.loads(pt.stdout)
            except Exception:
                tmeta = {"passed": False, "error": (pt.stdout + "\n" + pt.stderr).strip()[:240]}
            rejected = (pt.returncode != 0) and (not bool(tmeta.get("passed", False)))
            results_9c.append({
                "slug": "neg_tampered_ndjson",
                "label": "9c-NEG3 Tampered `.ndjson` proof cone rejected fail-closed",
                "subpillar": "9c_6kernel_attestation",
                "expect_proved": False,
                "passed": rejected,
                "proved": not rejected,
                "sandboxed": bool(tmeta.get("sandboxed", False)),
                "theorems": [],
                "kernels_count": int(tmeta.get("kernels_count", 0)),
                "kernels_accepted": tmeta.get("kernels_accepted", []),
                "axioms": tmeta.get("axioms", []),
                "forbidden_axioms": tmeta.get("forbidden_axioms", []),
                "export_bytes": int(tmeta.get("export_bytes", 0)),
                "seconds": sec,
                "err": "" if rejected else "ANTI-VACUITY FAILURE: tampered .ndjson was not rejected!",
            })

        # Emit PROOF_BUNDLE_SHA256SUMS.txt & zero-ILVM standalone `verify_proof_bundle.sh`
        bundle_files: list[dict] = []
        sha_lines: list[str] = []
        for ndf in sorted(proofs_dir.glob("*.ndjson")):
            dig = sha256_file(ndf)
            rel = f"proofs/{ndf.name}"
            sha_lines.append(f"{dig}  {rel}")
            bundle_files.append({
                "path": rel,
                "bytes": ndf.stat().st_size,
                "sha256": dig,
            })
        (export_bundle_dir / "PROOF_BUNDLE_SHA256SUMS.txt").write_text("\n".join(sha_lines) + "\n")
        verify_script = export_bundle_dir / "verify_proof_bundle.sh"
        verify_script.write_text(
            "#!/usr/bin/env bash\n"
            "# Standalone zero-ILVM verifier for archived ILVM Lean 4 proof cones (.ndjson).\n"
            "# Requires ONLY `sha256sum` (or `shasum -a 256`) and Official Lean 4.36+ `lake check`.\n"
            "set -euo pipefail\n"
            "DIR=\"$(cd \"$(dirname \"$0\")\" && pwd)\"\n"
            "cd \"$DIR\"\n"
            "if command -v sha256sum >/dev/null 2>&1; then\n"
            "  sha256sum -c PROOF_BUNDLE_SHA256SUMS.txt\n"
            "else\n"
            "  shasum -a 256 -c PROOF_BUNDLE_SHA256SUMS.txt\n"
            "fi\n"
            "LAKE_BIN=\"${LAKE_BIN:-$(command -v lake || echo \"$HOME/.elan/bin/lake\")}\"\n"
            "EXTRA_FLAGS=()\n"
            "if [ \"${ILVM_ALLOW_UNSANDBOXED:-0}\" = \"1\" ]; then\n"
            "  EXTRA_FLAGS+=(--inadvisably-no-sandbox)\n"
            "fi\n"
            "for f in proofs/*.ndjson; do\n"
            "  echo \"=== Independent 6-kernel verification: $f ===\"\n"
            "  grep -q '\"thm\":' \"$f\" || { echo \"FAIL: $f contains 0 theorem declarations\" >&2; exit 1; }\n"
            "  out=$(\"$LAKE_BIN\" check --from-export=\"$f\" --paranoid \"${EXTRA_FLAGS[@]}\" 2>&1)\n"
            "  printf '%s\\n' \"$out\"\n"
            "  if printf '%s\\n' \"$out\" | grep -qE 'checked 0 declarations|accepted 0 declarations'; then\n"
            "    echo \"FAIL: vacuous 0-declaration verification on $f\" >&2\n"
            "    exit 1\n"
            "  fi\n"
            "done\n"
            "echo \"OK: All archived ILVM proof cones verified independently with 0 ILVM code executed.\"\n"
        )
        verify_script.chmod(0o755)
        export_bundle_meta = {
            "dir": str(export_bundle_dir),
            "files": bundle_files,
            "offline_reverified": sum(1 for r in results_9c_offline if r["passed"]),
            "offline_total": len(results_9c_offline),
            "require_sandbox": require_sandbox,
        }

    # --- Run 9d Csmith-Style Randomized .ilvm Compiler/Emitter TV & Lowering Fuzzer ---
    results_9d: list[dict] = []
    fuzz_meta: dict | None = None
    if tcb_fuzz_count > 0:
        per_fam = max(1, tcb_fuzz_count // 6)
        raw_corpus = generate_fuzz_corpus(tcb_fuzz_seed, max(80, per_fam * 6 * 5))
        fuzz_specs: list[tuple[str, str, str]] = []
        fam_counts: dict[str, int] = {}
        with tempfile.TemporaryDirectory(prefix="ilvm_p9d_pick_") as td:
            tdp = Path(td)
            for sp in raw_corpus:
                if fam_counts.get(sp.family, 0) >= per_fam:
                    continue
                pf = tdp / f"{sp.case_id}.ilvm"
                pf.write_text(sp.src)
                cp = subprocess.run(
                    [str(ilvm_bin), "check", str(pf), "--max-u64", "2", "--format", "json"],
                    capture_output=True,
                    text=True,
                    timeout=15,
                )
                try:
                    jd = json.loads(cp.stdout)
                except Exception:
                    continue
                if jd.get("status") == "OK" and jd.get("states_explored", 9999) <= 150:
                    if jd.get("u64_bound_clipped", False):
                        cp6 = subprocess.run(
                            [str(ilvm_bin), "check", str(pf), "--max-u64", "6", "--format", "json"],
                            capture_output=True,
                            text=True,
                            timeout=15,
                        )
                        try:
                            if json.loads(cp6.stdout).get("status") != "OK":
                                continue
                        except Exception:
                            continue
                    fam_counts[sp.family] = fam_counts.get(sp.family, 0) + 1
                    fuzz_specs.append((sp.case_id, sp.family, sp.src))

        # Always include a `guarded_by(mu)` Lock-Set kernel spec in the compiler fuzzer!
        guarded_fuzz_src = (
            "module fuzz_guarded_lock version 1\n"
            "state Vault {\n"
            "  mu: bool = false,\n"
            "  guarded_by(mu) balance: u64 = 0,\n"
            "}\n"
            "effects {\n"
            "  mutating flush() -> ();\n"
            "}\n"
            "invariant INV_BAL \"balance bounded\" {\n"
            "  balance <= 3\n"
            "}\n"
            "flow deposit() requires mu == false && balance < 3 {\n"
            "  mu = true;\n"
            "  balance = balance + 1;\n"
            "  @cp_flush\n"
            "  perform flush() on {\n"
            "    Rejected | Ambiguous => {\n"
            "      mu = false;\n"
            "      return Err(\"flush_err\");\n"
            "    }\n"
            "  };\n"
            "  mu = false;\n"
            "  return Ok();\n"
            "}\n"
        )
        fuzz_specs.append(("GUARD-001", "F_guarded_by", guarded_fuzz_src))
        fam_counts["F_guarded_by"] = 1

        fuzz_jobs: list[tuple[str, str, str, list[str], bool]] = []
        with tempfile.TemporaryDirectory(prefix="ilvm_p9d_gen_") as td:
            tdp = Path(td)
            for cid, fam, src in fuzz_specs:
                pf = tdp / f"{cid}.ilvm"
                pf.write_text(src)
                ldir = tdp / f"low_{cid}"
                pl = subprocess.run(
                    [str(ilvm_bin), "check", str(pf), "--emit-lean-lowering", str(ldir)],
                    capture_output=True,
                    text=True,
                )
                if pl.returncode != 0:
                    results_9d.append({
                        "label": f"9d-LOW {cid} ({fam})",
                        "subpillar": "9d_compiler_tv_fuzzer",
                        "kind": "lowering",
                        "expect_proved": True,
                        "passed": False,
                        "proved": False,
                        "theorems": lowering_theorems,
                        "seconds": 0.0,
                        "err": f"lowering emit failed: {pl.stderr.strip()[:200]}",
                    })
                else:
                    lsrc = next(ldir.glob("*_lowering.lean")).read_text()
                    fuzz_jobs.append((
                        f"9d-LOW {cid} ({fam})",
                        "9d_compiler_tv_fuzzer",
                        lsrc,
                        lowering_theorems,
                        True,
                    ))

                gdir = tdp / f"gen_{cid}"
                pb = subprocess.run(
                    [str(ilvm_bin), "build", str(pf), "--emit", "rust,ts,go,java", "--out", str(gdir)],
                    capture_output=True,
                    text=True,
                )
                if pb.returncode != 0:
                    results_9d.append({
                        "label": f"9d-TV {cid} ({fam}) build",
                        "subpillar": "9d_compiler_tv_fuzzer",
                        "kind": "tv",
                        "expect_proved": True,
                        "passed": False,
                        "proved": False,
                        "theorems": tv_theorems,
                        "seconds": 0.0,
                        "err": f"ilvm build failed: {pb.stderr.strip()[:200]}",
                    })
                    continue

                for lg, ext in lang_specs:
                    matches = sorted(gdir.glob(f"*.{ext}"))
                    if not matches:
                        results_9d.append({
                            "label": f"9d-TV {cid}.{ext} ({fam})",
                            "subpillar": "9d_compiler_tv_fuzzer",
                            "kind": "tv",
                            "expect_proved": True,
                            "passed": False,
                            "proved": False,
                            "theorems": tv_theorems,
                            "seconds": 0.0,
                            "err": f"missing emitted .{ext}",
                        })
                        continue
                    tvd = tdp / f"tv_{cid}_{lg}"
                    pt = subprocess.run(
                        [
                            str(ilvm_bin),
                            "tv-check",
                            str(pf),
                            "--target-file",
                            str(matches[0]),
                            "--emit-lean",
                            str(tvd),
                            "--format",
                            "json",
                        ],
                        capture_output=True,
                        text=True,
                    )
                    if pt.returncode != 0:
                        results_9d.append({
                            "label": f"9d-TV {cid}.{ext} ({fam})",
                            "subpillar": "9d_compiler_tv_fuzzer",
                            "kind": "tv",
                            "expect_proved": True,
                            "passed": False,
                            "proved": False,
                            "theorems": tv_theorems,
                            "seconds": 0.0,
                            "err": f"tv-check failed: {pt.stderr.strip()[:200]}",
                        })
                        continue
                    tsrc = Path(json.loads(pt.stdout)["lean_file"]).read_text()
                    thms = [
                        "tv_init_refines",
                        "tv_execStep_sound",
                        "tv_execStep_complete",
                        "tv_compiled_exec_safety",
                    ]
                    if "theorem tv_invariants_exact" in tsrc:
                        thms.insert(1, "tv_invariants_exact")
                    fuzz_jobs.append((
                        f"9d-TV {cid}.{ext} ({fam} {lg.upper()})",
                        "9d_compiler_tv_fuzzer",
                        tsrc,
                        thms,
                        True,
                    ))

        with concurrent.futures.ThreadPoolExecutor(max_workers=min(workers, 4)) as ex:
            ran_9d = list(
                ex.map(lambda j: verify_lean_theorems(j[0], j[1], j[2], j[3], j[4]), fuzz_jobs)
            )
        for r in ran_9d:
            r["kind"] = "lowering" if r["label"].startswith("9d-LOW ") else "tv"
            results_9d.append(r)

        tv_9d = [r for r in results_9d if r.get("kind") == "tv"]
        low_9d = [r for r in results_9d if r.get("kind") == "lowering"]
        fuzz_meta = {
            "seed": tcb_fuzz_seed,
            "specs_fuzzed": len(fuzz_specs),
            "families": fam_counts,
            "tv_proved": sum(1 for r in tv_9d if r["passed"]),
            "tv_total": len(tv_9d),
            "lowering_proved": sum(1 for r in low_9d if r["passed"]),
            "lowering_total": len(low_9d),
            "proved": sum(1 for r in results_9d if r["passed"]),
            "total": len(results_9d),
            "theorems_verified": sum(len(r["theorems"]) for r in results_9d if r["passed"]),
        }

    results = results_9ab + results_9c + results_9c_offline + results_9d

    def summarize(sp: str) -> dict:
        sub = [r for r in results if r["subpillar"] == sp]
        pos = [r for r in sub if r["expect_proved"]]
        neg = [r for r in sub if not r["expect_proved"]]
        return {
            "proved": sum(1 for r in pos if r["passed"]),
            "total": len(pos),
            "theorems_verified": sum(len(r["theorems"]) for r in pos if r["passed"]),
            "negatives_rejected": sum(1 for r in neg if r["passed"]),
            "negatives_total": len(neg),
        }

    s9a = summarize("9a_real_source_tv")
    s9b = summarize("9b_certified_lowering")
    s9c = summarize("9c_6kernel_attestation")
    s9c["kernels_per_proof"] = 6
    s9c["kernels"] = ["Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron", "Lean default"]
    s9c["sandboxed_required"] = require_sandbox
    s9c["sandboxed_count"] = sum(1 for r in results_9c if r["expect_proved"] and r.get("sandboxed"))
    s9c["offline_export_reverified"] = sum(1 for r in results_9c_offline if r["passed"])
    s9c["offline_export_total"] = len(results_9c_offline)
    pos_all = [r for r in results if r["expect_proved"]]
    neg_all = [r for r in results if not r["expect_proved"]]
    return {
        "lean_version": lean_version,
        "real_source_tv": s9a,
        "certified_lowering": s9b,
        "multi_kernel_attestation": s9c,
        "export_bundle": export_bundle_meta,
        "compiler_tv_fuzzer": fuzz_meta,
        "proved": sum(1 for r in pos_all if r["passed"]),
        "total": len(pos_all),
        "theorems_verified": sum(len(r["theorems"]) for r in pos_all if r["passed"]),
        "negatives_rejected": sum(1 for r in neg_all if r["passed"]),
        "negatives_total": len(neg_all),
        "cases": results,
        "failures": [r for r in results if not r["passed"]],
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="ILVM vs Official TLC Cross-Oracle Suite & Random Differential Fuzzer")
    ap.add_argument("--seed", type=int, default=20261207, help="Deterministic PRNG seed")
    ap.add_argument("--count", type=int, default=300, help="Number of random F1-F6 specs to fuzz")
    ap.add_argument("--wild-count", type=int, default=0, help="Dedicated unconstrained F6_wild_ast_graph spec count")
    ap.add_argument("--cluster-count", type=int, default=50, help="Random F7_cluster_symmetry spec count")
    ap.add_argument("--closure-count", type=int, default=40, help="Pillar 4 random passing specs for 4-lang TCK closure")
    ap.add_argument("--closure-langs", type=str, default="rust,ts,python,go,java", help="Comma-separated Pillar 4 TCK languages")
    ap.add_argument("--run-advanced", action="store_true", help="Run Pillar 5 (compose/hyper-check/diff TLC cross-oracles)")
    ap.add_argument("--run-lean", action="store_true", help="Run Pillar 6 (Unbounded Lean 4 zero-sorry proof closure)")
    ap.add_argument("--run-third-party", action="store_true", help="Run Pillar 7 (Verbatim official tlaplus/Examples 4-way benchmark)")
    ap.add_argument("--run-ceilings", action="store_true", help="Run Pillar 8 (Lean 4 Theoretical Ceilings: ∀N param cluster, unbounded WF/SF liveness, CompCert BitVec64 refinement)")
    ap.add_argument("--run-minimal-tcb", action="store_true", help="Run Pillar 9 (Minimal-TCB Frontier: 9a 4-lang real-source TV, 9b certified CPS lowering, 9c 6-kernel paranoid attestation, 9d compiler TV/lowering fuzzer)")
    ap.add_argument("--export-bundle-dir", type=str, default=None, help="Directory to archive standalone .ndjson proof cones, PROOF_BUNDLE_SHA256SUMS.txt, and zero-ILVM verify_proof_bundle.sh")
    ap.add_argument("--require-sandbox", action="store_true", help="Enforce Linux bwrap sandboxing for 6-kernel lake check attestation (fail-closed if unavailable)")
    ap.add_argument("--tcb-fuzz-count", type=int, default=0, help="Number of randomized F1-F6 .ilvm specs for Pillar 9d compiler TV & certified lowering fuzzer (plus guarded_by spec)")
    ap.add_argument("--tcb-fuzz-seed", type=int, default=20260409, help="Deterministic PRNG seed for Pillar 9d compiler TV & lowering fuzzer")
    ap.add_argument("--third-party-langs", type=str, default="rust,ts,python,go,java", help="Languages for Pillar 7 5-lang TCK closure (or 'none')")
    ap.add_argument("--lean-per-family", type=int, default=6, help="Random passing specs per family for Pillar 6 Lean 4")
    ap.add_argument("--lean-timeout", type=int, default=480, help="Per-proof timeout in seconds for heavy Lean 4 proofs")
    ap.add_argument("--lean-bin", type=str, default=None)
    ap.add_argument("--skip-p12", action="store_true", help="Skip Pillar 1 & 2 (for targeted holdout/wild runs)")
    ap.add_argument("--workers", type=int, default=6, help="Parallel TLC worker processes")
    ap.add_argument("--ilvm-bin", type=str, default=None)
    ap.add_argument("--java-bin", type=str, default=None)
    ap.add_argument("--tlc-jar", type=str, default=str(DEFAULT_TLC_JAR))
    ap.add_argument("--out-json", type=str, default=str(RESULTS_DIR / "tlc_cross_oracle_report.json"))
    args = ap.parse_args()

    ilvm_bin = resolve_ilvm_bin(args.ilvm_bin)
    java_bin = resolve_java_bin(args.java_bin)
    tlc_jar = Path(args.tlc_jar).resolve()
    if not tlc_jar.is_file():
        raise SystemExit(f"error: tla2tools.jar not found at {tlc_jar}")

    jar_sha256 = sha256_file(tlc_jar)
    print(f"ILVM binary : {ilvm_bin}")
    print(f"Java binary : {java_bin}")
    print(f"Official TLC: {tlc_jar} (sha256={jar_sha256[:16]}...)")
    print(
        f"Fuzz config : seed={args.seed}, F1-F6={args.count}, wild_F6={args.wild_count}, "
        f"cluster_F7={args.cluster_count}, closure_P4={args.closure_count}, workers={args.workers}\n"
    )

    t_start = time.perf_counter()

    # Pillar 1 & 2
    p1: list[dict] = []
    p2: list[dict] = []
    if not args.skip_p12:
        print("=== PILLAR 1: Authoritative Repo Specs (17 cases incl. 3-Node Cluster, Exact State Count + Verdict) ===")
        p1 = run_pillar1_examples(ilvm_bin, java_bin, tlc_jar, args.workers)
        p1_ok = sum(1 for r in p1 if r["match"])
        for r in p1:
            tag = "MATCH" if r["match"] else "DIFF!"
            sym_note = f" (sym={r['ilvm_sym']['states']})" if "ilvm_sym" in r else ""
            print(
                f"  [{tag:5s}] {r['label']:58s} | ILVM={r['ilvm']['tag']:26s} st={r['ilvm']['states']:5d}{sym_note} | "
                f"TLC={r['tlc']['tag']:26s} st={r['tlc']['states']:5d}"
            )
        print(f"Pillar 1 Result: {p1_ok}/{len(p1)} EXACT MATCH\n")

        print("=== PILLAR 2: Independent Hand-Written Native TLA+ Anchors (10 cases) ===")
        p2 = run_pillar2_handwritten(ilvm_bin, java_bin, tlc_jar)
        p2_ok = sum(1 for r in p2 if r["match"])
        for r in p2:
            tag = "MATCH" if r["match"] else "DIFF!"
            print(
                f"  [{tag:5s}] {r['label']:50s} | ILVM={r['ilvm']['tag']:30s} st={r['ilvm']['states']:5d} | "
                f"HW-TLC={r['tlc']['tag']:24s} st={r['tlc']['states']:5d}"
            )
        print(f"Pillar 2 Result: {p2_ok}/{len(p2)} MATCH\n")
    else:
        p1_ok = 0
        p2_ok = 0

    # Pillar 3: F1-F6 balanced + optional dedicated wild F6
    corpus: list[FuzzSpec] = []
    if args.count > 0:
        corpus.extend(generate_fuzz_corpus(args.seed, args.count))
    if args.wild_count > 0:
        wrng = random.Random(args.seed + 777777)
        for wi in range(args.wild_count):
            sp = gen_f6_wild_ast_graph(wrng, 1000 + wi)
            sp.case_id = f"WILD-{wi:04d}"
            corpus.append(sp)

    p3: list[dict] = []
    if corpus:
        print(f"=== PILLAR 3a: Single-Node & Concurrent Differential Fuzzing (N={len(corpus)}) ===")
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
            p3 = list(ex.map(lambda sp: eval_fuzz_spec(sp, ilvm_bin, java_bin, tlc_jar), corpus))

    p3_ok = sum(1 for r in p3 if r["match"])
    p3_v_ok = sum(1 for r in p3 if r.get("verdict_match"))
    p3_s_ok = sum(1 for r in p3 if r.get("state_match"))
    p3_por = [r for r in p3 if "ilvm_por" in r]
    p3_por_ok = sum(1 for r in p3_por if r.get("por_match"))

    dist = {
        "OK": sum(1 for r in p3 if r["ilvm"]["tag"] == "OK"),
        "SAFETY_FAIL": sum(1 for r in p3 if r["ilvm"]["tag"].startswith("INV:")),
        "LIVENESS_FAIL": sum(1 for r in p3 if r["ilvm"]["tag"].startswith("LIVE:")),
        "OTHER": sum(1 for r in p3 if not (r["ilvm"]["tag"] == "OK" or r["ilvm"]["tag"].startswith("INV:") or r["ilvm"]["tag"].startswith("LIVE:"))),
    }
    by_family: dict[str, dict[str, int]] = {}
    for r in p3:
        fm = by_family.setdefault(r["family"], {"total": 0, "match": 0, "ok": 0, "safety_fail": 0, "liveness_fail": 0})
        fm["total"] += 1
        fm["match"] += int(r["match"])
        if r["ilvm"]["tag"] == "OK":
            fm["ok"] += 1
        elif r["ilvm"]["tag"].startswith("INV:"):
            fm["safety_fail"] += 1
        elif r["ilvm"]["tag"].startswith("LIVE:"):
            fm["liveness_fail"] += 1

    ilvm_ms_avg = sum(r["ilvm"].get("ms", 0.0) for r in p3) / max(1, len(p3))
    tlc_ms_avg = sum(r["tlc"].get("ms", 0.0) for r in p3) / max(1, len(p3))
    total_states_verified = sum(max(0, r["tlc"]["states"]) for r in p3 if r["match"])

    for fname, st in sorted(by_family.items()):
        print(
            f"  {fname:22s}: {st['match']:3d}/{st['total']:3d} EXACT MATCH  "
            f"(OK={st['ok']:3d}, SafetyFail={st['safety_fail']:3d}, LiveFail={st['liveness_fail']:3d})"
        )

    diffs = [r for r in p3 if not r["match"]]
    if diffs:
        print(f"\nPillar 3a DISCREPANCIES ({len(diffs)}):")
        for d in diffs[:15]:
            print(f"  - {d['case_id']} [{d['family']}]: {d['reason']} | tlc_err={d['tlc'].get('error_snippet','')}")

    if p3:
        print(f"Pillar 3a Result: {p3_ok}/{len(p3)} EXACT MATCH (Verdict={p3_v_ok}/{len(p3)}, ExactStates={p3_s_ok}/{len(p3)}, POR={p3_por_ok}/{len(p3_por)})")
        print(f"Verdict Balance : OK={dist['OK']}, SafetyFail={dist['SAFETY_FAIL']}, LivenessFail={dist['LIVENESS_FAIL']}, Other={dist['OTHER']}")
        print(f"Avg Latency     : ILVM={ilvm_ms_avg:.1f} ms vs Official TLC={tlc_ms_avg:.1f} ms ({tlc_ms_avg / max(0.1, ilvm_ms_avg):.1f}x faster)\n")

    # Pillar 3b: F7 Distributed Cluster + S_N Symmetry + Cluster Liveness
    p3_cluster: list[dict] = []
    if args.cluster_count > 0:
        print(f"=== PILLAR 3b: F7 Distributed Cluster + S_N Symmetry + Liveness (N={args.cluster_count}) ===")
        crng = random.Random(args.seed + 314159)
        cl_corpus = [gen_f7_cluster_symmetry(crng, i) for i in range(args.cluster_count)]
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
            p3_cluster = list(ex.map(lambda sp: eval_cluster_fuzz_spec(sp, ilvm_bin, java_bin, tlc_jar), cl_corpus))

    cl_ok = sum(1 for r in p3_cluster if r["match"])
    cl_sym_ok = sum(1 for r in p3_cluster if r.get("sym_match"))
    cl_s_ok = sum(1 for r in p3_cluster if r.get("state_match"))
    cl_diffs = [r for r in p3_cluster if not r["match"]]
    cl_by_sub: dict[str, dict[str, int]] = {}
    for r in p3_cluster:
        sm = cl_by_sub.setdefault(r["subfamily"], {"total": 0, "match": 0, "ok": 0, "safety_fail": 0, "liveness_fail": 0})
        sm["total"] += 1
        sm["match"] += int(r["match"])
        if r["ilvm"]["tag"] == "OK":
            sm["ok"] += 1
        elif r["ilvm"]["tag"].startswith("INV:"):
            sm["safety_fail"] += 1
        elif r["ilvm"]["tag"].startswith("LIVE:"):
            sm["liveness_fail"] += 1
    for sname, st in sorted(cl_by_sub.items()):
        print(
            f"  F7/{sname:19s}: {st['match']:3d}/{st['total']:3d} EXACT MATCH  "
            f"(OK={st['ok']:2d}, SafetyFail={st['safety_fail']:2d}, LiveFail={st['liveness_fail']:2d})"
        )
    if cl_diffs:
        print(f"\nF7 Cluster DISCREPANCIES ({len(cl_diffs)}):")
        for d in cl_diffs[:15]:
            print(f"  - {d['case_id']} [{d['subfamily']}]: {d['reason']} | tlc_err={d['tlc'].get('error_snippet','')}")
    cl_states_verified = sum(max(0, r["tlc"]["states"]) for r in p3_cluster if r["match"])
    if p3_cluster:
        cl_ilvm_ms = sum(r["ilvm_sym"].get("ms", 0.0) for r in p3_cluster) / len(p3_cluster)
        cl_tlc_ms = sum(r["tlc"].get("ms", 0.0) for r in p3_cluster) / len(p3_cluster)
        sym_ratios = [
            r["ilvm"]["states"] / max(1, r["ilvm_sym"]["states"])
            for r in p3_cluster
            if r["match"] and r["ilvm"]["states"] > 0 and r["ilvm_sym"]["states"] > 0
        ]
        avg_sym_red = sum(sym_ratios) / max(1, len(sym_ratios))
        print(
            f"Pillar 3b Result: {cl_ok}/{len(p3_cluster)} EXACT MATCH (Sym={cl_sym_ok}/{len(p3_cluster)}, "
            f"ExactNoSymStates={cl_s_ok}/{len(p3_cluster)}, AvgSymReduction={avg_sym_red:.2f}x, "
            f"ILVM_sym={cl_ilvm_ms:.1f}ms vs TLC={cl_tlc_ms:.1f}ms)\n"
        )

    # Pillar 4: Three-Way Execution Closure (ILVM Check <-> Official TLC <-> Rust & TS TCK + trace-check)
    p4: dict | None = None
    if args.closure_count > 0:
        print(f"=== PILLAR 4: Three-Way Execution Closure (ILVM <-> TLC <-> rustc + node TCK & trace-check) ===")
        passing_tck: list[tuple[str, str]] = []
        failing_cex: list[tuple[str, str, list[str]]] = []
        # 1. Authoritative passing & safety-failing single-node repo specs
        for s in sorted(glob.glob(str(REPO_ROOT / "examples/*.ilvm")) + [str(REPO_ROOT / "spec/cegar_verifier.ilvm")]):
            if s.endswith("distributed_leader_lease.ilvm"):
                continue
            sp = Path(s)
            rel = str(sp.relative_to(REPO_ROOT))
            chk = run_ilvm_check(ilvm_bin, sp, [])
            if chk["tag"] == "OK":
                passing_tck.append((rel, sp.read_text()))
            elif chk["tag"].startswith("INV:"):
                failing_cex.append((rel, sp.read_text(), []))
        # 2. Deterministic sample across passing F1-F6 specs (already matched against TLC!)
        # Note: verify each sampled spec also passes unbounded-default `max_u64` (4) so Pillar 4
        # does not feed intentionally bounded-cutoff specs (e.g., `--max-u64 2` masking `cnt <= 2` -> 3)
        # into unbounded Rust/TS runtime execution.
        by_fam_ok: dict[str, list[tuple[str, str]]] = {}
        spec_by_id = {sp.case_id: sp for sp in corpus}
        for r in p3:
            if r["match"] and r["ilvm"]["tag"] == "OK":
                sp_obj = spec_by_id.get(r["case_id"])
                if sp_obj is not None:
                    by_fam_ok.setdefault(r["family"], []).append((r["case_id"], sp_obj.src))
            elif r["match"] and r["ilvm"]["tag"].startswith("INV:") and len(failing_cex) < 25:
                sp_obj = spec_by_id.get(r["case_id"])
                if sp_obj is not None and "--concurrency" not in sp_obj.extra_args:
                    failing_cex.append((r["case_id"], sp_obj.src, sp_obj.extra_args))
        # Round-robin across families up to closure_count (skipping specs whose invariants rely on tight --max-u64 cutoff)
        fams = sorted(by_fam_ok.keys())
        added = 0
        fi_idx = 0
        bounded_cutoff_skipped = 0
        while added < args.closure_count and fams:
            progressed = False
            for fm in fams:
                lst = by_fam_ok[fm]
                if fi_idx < len(lst) and added < args.closure_count:
                    cid, src_text = lst[fi_idx]
                    with tempfile.NamedTemporaryFile("w", suffix=".ilvm", delete=False) as tf:
                        tf.write(src_text)
                        tp = Path(tf.name)
                    try:
                        chk_def = run_ilvm_check(ilvm_bin, tp, [])
                    finally:
                        tp.unlink(missing_ok=True)
                    if chk_def["tag"] == "OK":
                        passing_tck.append((cid, src_text))
                        added += 1
                    else:
                        bounded_cutoff_skipped += 1
                    progressed = True
            if not progressed:
                break
            fi_idx += 1

        langs = [x.strip() for x in args.closure_langs.split(",") if x.strip()]
        go_bin = resolve_go_bin()
        javac_bin = resolve_javac_bin(java_bin)
        p4 = run_pillar4_execution_closure(
            ilvm_bin, passing_tck, failing_cex, args.workers, langs, java_bin, javac_bin, go_bin
        )
        lang_str = ", ".join(f"{lg}={p4.get(f'tck_{lg}_ok', 0)}/{p4['tck_total']}" for lg in langs)
        print(
            f"  {len(langs)}-Lang TCK Closure    : {p4['tck_matched']}/{p4['tck_total']} PASS ({lang_str})"
        )
        print(
            f"  CEGIS trace-check     : {p4['cex_replay_matched']}/{p4['cex_replay_total']} PASS "
            f"(skipped_non_trace_events={p4['cex_replay_skipped']})"
        )
        if p4["tck_failures"]:
            print(f"\nPillar 4 TCK FAILURES ({len(p4['tck_failures'])}):")
            for f in p4["tck_failures"][:10]:
                st_str = " ".join(f"{lg}_ok={f.get(f'{lg}_ok')}" for lg in langs)
                print(f"  - {f['label']}: {st_str}")
                for lg in langs:
                    if not f.get(f"{lg}_ok"):
                        print(f"      {lg.upper()}:", f.get(f"{lg}_err", "")[:240])
        if p4["cex_failures"]:
            print(f"\nPillar 4 CEX REPLAY FAILURES ({len(p4['cex_failures'])}):")
            for f in p4["cex_failures"][:10]:
                print(f"  - {f['label']}: {f.get('trace_check_out', '')[:200]}")
        print()

    # Pillar 5: Advanced Engines Cross-Oracle (`compose`, `hyper-check`, `diff --bidirectional` vs Official TLC 2.19)
    p5: list[dict] = []
    if args.run_advanced or not args.skip_p12:
        print("=== PILLAR 5: Advanced Engines Cross-Oracle (`compose`, `hyper-check`, `diff --bidirectional` vs TLC 2.19) ===")
        p5 = run_pillar5_advanced_engines(ilvm_bin, java_bin, tlc_jar)
        for r in p5:
            tag = "MATCH" if r["match"] else "DIFF!"
            print(f"  [{tag:5s}] {r['label']:48s} | ILVM={r['ilvm']} | TLC={r['tlc']}")
        p5_ok = sum(1 for r in p5 if r["match"])
        print(f"Pillar 5 Result: {p5_ok}/{len(p5)} MATCH\n")
    else:
        p5_ok = 0

    # Pillar 6: Unbounded Official Lean 4 Zero-`sorry` Kernel Proof Closure
    p6: dict | None = None
    if args.run_lean:
        lean_bin = resolve_lean_bin(args.lean_bin)
        if not lean_bin:
            raise SystemExit("error: --run-lean requested but `lean` binary not found")
        print(f"=== PILLAR 6: Unbounded Official Lean 4 Zero-Sorry Proof Closure ({lean_bin}) ===")
        lean_corpus = corpus if corpus else generate_fuzz_corpus(args.seed, 300)
        p6 = run_pillar6_unbounded_lean4(
            ilvm_bin, lean_bin, lean_corpus, args.lean_per_family, args.workers,
            seed=args.seed, lean_timeout_s=args.lean_timeout,
        )
        print(f"  Lean Version              : {p6['lean_version']}")
        print(
            f"  6a Repo Single-Frame      : {p6['repo_proved']}/{p6['repo_total']} ZERO-SORRY PASS "
            f"(+{p6['repo_calm_theorems']} CALM theorems)"
        )
        for r in p6["repo_results"]:
            if not r["proved"]:
                print(f"    [FAIL] 6a-repo {r['label']} ({r['seconds']}s): {r.get('err', '')}")
        print(
            f"  6a Random F1-F6           : {p6['random_proved']}/{p6['random_total']} ZERO-SORRY PASS "
            f"(+{p6['random_calm_theorems']} CALM theorems)"
        )
        for r in p6["random_failures"]:
            print(f"    [FAIL] 6a-rand {r['label']} ({r['seconds']}s): {r.get('err', '')}")
        print(
            f"  6a Anti-Vacuity Negs      : {p6['negatives_rejected']}/{p6['negatives_total']} REJECTED BY KERNEL "
            f"(incl. sandbox_migrate_v1_buggy & WILD-0005)"
        )
        print(
            f"  6b Multi-Frame (k=2,3)    : {p6['multiframe_proved']}/{p6['multiframe_total']} ZERO-SORRY PASS "
            f"(+{p6['multiframe_calm_theorems']} CALM), "
            f"Negatives {p6['multiframe_negatives_rejected']}/{p6['multiframe_negatives_total']} REJECTED"
        )
        for r in p6["multiframe_failures"]:
            print(f"    [FAIL] 6b-mf {r['label']} ({r['seconds']}s): {r.get('err', '')}")
        print(
            f"  6c Distributed Cluster    : {p6['cluster_proved']}/{p6['cluster_total']} ZERO-SORRY PASS "
            f"(+{p6['cluster_calm_theorems']} CALM), "
            f"Negatives {p6['cluster_negatives_rejected']}/{p6['cluster_negatives_total']} REJECTED"
        )
        for r in p6["cluster_failures"]:
            print(f"    [FAIL] 6c-cl {r['label']} ({r['seconds']}s): {r.get('err', '')}")
        print()

    # Pillar 7: Official `tlaplus/Examples` Third-Party Verbatim Benchmark Corpus (4-Way)
    p7: dict | None = None
    if args.run_third_party:
        lean_bin_p7 = resolve_lean_bin(args.lean_bin)
        tp_langs = [] if args.third_party_langs.strip().lower() == "none" else [
            x.strip() for x in args.third_party_langs.split(",") if x.strip()
        ]
        print(f"=== PILLAR 7: Official `tlaplus/Examples` Third-Party Benchmark Corpus (4-Way) ===")
        p7 = run_pillar7_third_party_tlaplus_examples(
            ilvm_bin, java_bin, tlc_jar, lean_bin_p7, tp_langs, args.workers,
            lean_timeout_s=args.lean_timeout,
        )
        print(
            f"  Upstream Pin              : {p7['upstream_repo']} @ {p7['upstream_commit_sha'][:12]} "
            f"(SHA-256 verified: {p7['manifest_files_verified']} files, mismatches={len(p7['manifest_sha_mismatches'])})"
        )
        for r in p7["cases"]:
            tag = "MATCH" if r["match"] else "DIFF!"
            ln = "N/A" if r["lean_proved"] is None else ("PROVED" if r["lean_proved"] else "REJECT")
            print(
                f"  [{tag:5s}] {r['case_id']:38s} | TLC={r['tlc_tag']:13s}({r['tlc_states']:3d}) "
                f"| ILVM={r['ilvm_tag']:21s}({r['ilvm_states']:3d}) | Lean4={ln:6s} ({r['lean_seconds']:.2f}s)"
            )
        print(
            f"  Pillar 7 Summary          : {p7['matched']}/{p7['total']} MATCH | "
            f"Exact States {p7['exact_state_matched']}/{p7['exact_state_total']} | "
            f"Lean4 Safe {p7['lean_safe_proved']}/{p7['lean_safe_total']} ZERO-SORRY | "
            f"Lean4 Neg {p7['lean_negatives_rejected']}/{p7['lean_negatives_total']} REJECTED"
        )
        if p7["tck_4lang"] is not None:
            t4 = p7["tck_4lang"]
            lstr = ", ".join(f"{lg}={t4.get(f'tck_{lg}_ok',0)}/{t4['tck_total']}" for lg in t4["langs"])
            print(f"  Pillar 7 4-Lang TCK       : {t4['tck_matched']}/{t4['tck_total']} PASS ({lstr})")
        print()

    # Pillar 8: Formal-Verification Theoretical Ceilings (Official Lean 4.36.0)
    p8: dict | None = None
    if args.run_ceilings:
        lean_bin_p8 = resolve_lean_bin(args.lean_bin)
        if not lean_bin_p8:
            raise SystemExit("error: --run-ceilings requested but `lean` binary not found")
        print(f"=== PILLAR 8: Theoretical Ceilings (∀N Cluster, Unbounded WF/SF Liveness, CompCert BitVec64 Refinement) ===")
        p8 = run_pillar8_theoretical_ceilings(
            ilvm_bin, lean_bin_p8, workers=args.workers, lean_timeout_s=args.lean_timeout
        )
        print(f"  Lean Version              : {p8['lean_version']}")
        for r in p8["cases"]:
            tag = "PASS" if r["passed"] else "FAIL!"
            kind = "PROVED" if r["expect_proved"] else "REJECT"
            print(
                f"  [{tag:5s}] ({kind:6s}) {r['label']:64s} | {r['seconds']:5.2f}s"
            )
            if not r["passed"]:
                print(f"           ERR: {r.get('err', '')}")
        s8a, s8b, s8c = p8["param_cluster"], p8["unbounded_liveness"], p8["codegen_refinement"]
        print(
            f"  8a ∀N Param Cluster       : {s8a['proved']}/{s8a['total']} ZERO-SORRY ({s8a['theorems_verified']} thms), "
            f"Neg {s8a['negatives_rejected']}/{s8a['negatives_total']} REJECTED"
        )
        print(
            f"  8b Unbounded Liveness     : {s8b['proved']}/{s8b['total']} ZERO-SORRY ({s8b['theorems_verified']} thms), "
            f"Neg {s8b['negatives_rejected']}/{s8b['negatives_total']} REJECTED"
        )
        print(
            f"  8c CompCert Refinement    : {s8c['proved']}/{s8c['total']} ZERO-SORRY ({s8c['theorems_verified']} thms), "
            f"Neg {s8c['negatives_rejected']}/{s8c['negatives_total']} REJECTED"
        )
        print(
            f"  Pillar 8 Total            : {p8['proved']}/{p8['total']} ZERO-SORRY ({p8['theorems_verified']} thms), "
            f"Neg {p8['negatives_rejected']}/{p8['negatives_total']} REJECTED\n"
        )

    # Pillar 9: Minimal-TCB Pareto Frontier (9a Real-Source 4-Lang TV, 9b Certified CPS Lowering, 9c 6-Kernel Paranoid Attestation)
    p9: dict | None = None
    if args.run_minimal_tcb:
        lean_bin_p9 = resolve_lean_bin(args.lean_bin)
        if not lean_bin_p9:
            raise SystemExit("error: --run-minimal-tcb requested but `lean` binary not found")
        print(
            "=== PILLAR 9: Minimal-TCB Pareto Frontier "
            "(9a 4-Lang Real-Source TV, 9b Certified CPS Lowering, 9c 6-Kernel Paranoid Attestation) ==="
        )
        p9 = run_pillar9_minimal_tcb_frontier(
            ilvm_bin,
            lean_bin_p9,
            workers=args.workers,
            lean_timeout_s=args.lean_timeout,
            export_bundle_dir=Path(args.export_bundle_dir) if args.export_bundle_dir else None,
            require_sandbox=args.require_sandbox,
            tcb_fuzz_count=args.tcb_fuzz_count,
            tcb_fuzz_seed=args.tcb_fuzz_seed,
        )
        print(f"  Lean Version              : {p9['lean_version']}")
        for r in p9["cases"]:
            tag = "PASS" if r["passed"] else "FAIL!"
            kind = "PROVED" if r["expect_proved"] else "REJECT"
            k_extra = f" [{r['kernels_count']}/6 kernels]" if "kernels_count" in r else ""
            sb_extra = " [bwrap]" if r.get("sandboxed") else ""
            print(
                f"  [{tag:5s}] ({kind:6s}) {r['label']:68s} | {r['seconds']:5.2f}s{k_extra}{sb_extra}"
            )
            if not r["passed"]:
                print(f"           ERR: {r.get('err', '')}")
        s9a = p9["real_source_tv"]
        s9b = p9["certified_lowering"]
        s9c = p9["multi_kernel_attestation"]
        s9d = p9.get("compiler_tv_fuzzer")
        print(
            f"  9a 4-Lang Real-Source TV  : {s9a['proved']}/{s9a['total']} ZERO-SORRY ({s9a['theorems_verified']} thms), "
            f"Neg {s9a['negatives_rejected']}/{s9a['negatives_total']} REJECTED"
        )
        print(
            f"  9b Certified CPS Lowering : {s9b['proved']}/{s9b['total']} ZERO-SORRY ({s9b['theorems_verified']} thms), "
            f"Neg {s9b['negatives_rejected']}/{s9b['negatives_total']} REJECTED"
        )
        print(
            f"  9c 6-Kernel Attestation   : {s9c['proved']}/{s9c['total']} x 6 KERNELS ({s9c['theorems_verified']} thms), "
            f"bwrap={s9c['sandboxed_count']}/{s9c['total']}, offline={s9c['offline_export_reverified']}/{s9c['offline_export_total']}, "
            f"Neg {s9c['negatives_rejected']}/{s9c['negatives_total']} REJECTED"
        )
        if s9d is not None:
            print(
                f"  9d Compiler TV/Low Fuzzer : {s9d['specs_fuzzed']} random specs (seed={s9d['seed']}) -> "
                f"TV {s9d['tv_proved']}/{s9d['tv_total']} (4 langs) + Lowering {s9d['lowering_proved']}/{s9d['lowering_total']} "
                f"({s9d['theorems_verified']} thms ZERO-SORRY)"
            )
        print(
            f"  Pillar 9 Total            : {p9['proved']}/{p9['total']} ZERO-SORRY ({p9['theorems_verified']} thms), "
            f"Neg {p9['negatives_rejected']}/{p9['negatives_total']} REJECTED\n"
        )

    p7_states_verified = (
        sum(max(0, r["tlc_states"]) for r in p7["cases"] if r["match"] and r["tlc_states"] > 0)
        if p7 is not None
        else 0
    )
    wall_s = time.perf_counter() - t_start
    print(
        f"TOTAL Wall Time : {wall_s:.1f} s | Total TLC Distinct States Cross-Verified: "
        f"{total_states_verified + cl_states_verified + p7_states_verified}"
    )

    out_path = Path(args.out_json)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    summary = {
        "seed": args.seed,
        "count": args.count,
        "wild_count": args.wild_count,
        "cluster_count": args.cluster_count,
        "closure_count": args.closure_count,
        "tla2tools_sha256": jar_sha256,
        "wall_seconds": round(wall_s, 2),
        "pillar1_summary": {"matched": p1_ok, "total": len(p1)},
        "pillar2_summary": {"matched": p2_ok, "total": len(p2)},
        "pillar3a_summary": {
            "matched": p3_ok,
            "total": len(p3),
            "verdict_matched": p3_v_ok,
            "state_matched": p3_s_ok,
            "por_matched": p3_por_ok,
            "por_total": len(p3_por),
            "distribution": dist,
            "by_family": by_family,
            "avg_ilvm_ms": round(ilvm_ms_avg, 2),
            "avg_tlc_ms": round(tlc_ms_avg, 2),
            "speedup_x": round(tlc_ms_avg / max(0.1, ilvm_ms_avg), 1),
            "total_tlc_states_verified": total_states_verified,
        },
        "pillar3b_cluster_summary": {
            "matched": cl_ok,
            "total": len(p3_cluster),
            "sym_matched": cl_sym_ok,
            "state_matched": cl_s_ok,
            "by_subfamily": cl_by_sub,
            "total_tlc_states_verified": cl_states_verified,
        },
        "pillar4_closure_summary": (
            {
                "langs": p4["langs"],
                "tck_matched": p4["tck_matched"],
                "tck_total": p4["tck_total"],
                **{f"tck_{lg}_ok": p4.get(f"tck_{lg}_ok", 0) for lg in p4["langs"]},
                "cex_replay_matched": p4["cex_replay_matched"],
                "cex_replay_total": p4["cex_replay_total"],
                "cex_replay_skipped": p4["cex_replay_skipped"],
            }
            if p4 is not None
            else None
        ),
        "pillar5_advanced_summary": {"matched": p5_ok, "total": len(p5)},
        "pillar6_lean4_summary": (
            {
                "lean_version": p6["lean_version"],
                "repo_proved": p6["repo_proved"],
                "repo_total": p6["repo_total"],
                "repo_calm_theorems": p6["repo_calm_theorems"],
                "random_proved": p6["random_proved"],
                "random_total": p6["random_total"],
                "random_calm_theorems": p6["random_calm_theorems"],
                "negatives_rejected": p6["negatives_rejected"],
                "negatives_total": p6["negatives_total"],
                "multiframe_proved": p6["multiframe_proved"],
                "multiframe_total": p6["multiframe_total"],
                "multiframe_calm_theorems": p6["multiframe_calm_theorems"],
                "multiframe_negatives_rejected": p6["multiframe_negatives_rejected"],
                "multiframe_negatives_total": p6["multiframe_negatives_total"],
                "cluster_proved": p6["cluster_proved"],
                "cluster_total": p6["cluster_total"],
                "cluster_calm_theorems": p6["cluster_calm_theorems"],
                "cluster_negatives_rejected": p6["cluster_negatives_rejected"],
                "cluster_negatives_total": p6["cluster_negatives_total"],
            }
            if p6 is not None
            else None
        ),
        "pillar7_third_party_summary": (
            {
                "upstream_repo": p7["upstream_repo"],
                "upstream_commit_sha": p7["upstream_commit_sha"],
                "manifest_files_verified": p7["manifest_files_verified"],
                "manifest_sha_mismatches": p7["manifest_sha_mismatches"],
                "matched": p7["matched"],
                "total": p7["total"],
                "exact_state_matched": p7["exact_state_matched"],
                "exact_state_total": p7["exact_state_total"],
                "lean_safe_proved": p7["lean_safe_proved"],
                "lean_safe_total": p7["lean_safe_total"],
                "lean_negatives_rejected": p7["lean_negatives_rejected"],
                "lean_negatives_total": p7["lean_negatives_total"],
                "lean_checked": p7["lean_checked"],
                "tck_4lang": p7["tck_4lang"],
            }
            if p7 is not None
            else None
        ),
        "pillar8_ceilings_summary": (
            {
                "lean_version": p8["lean_version"],
                "param_cluster": p8["param_cluster"],
                "unbounded_liveness": p8["unbounded_liveness"],
                "codegen_refinement": p8["codegen_refinement"],
                "proved": p8["proved"],
                "total": p8["total"],
                "theorems_verified": p8["theorems_verified"],
                "negatives_rejected": p8["negatives_rejected"],
                "negatives_total": p8["negatives_total"],
            }
            if p8 is not None
            else None
        ),
        "pillar9_minimal_tcb_summary": (
            {
                "lean_version": p9["lean_version"],
                "real_source_tv": p9["real_source_tv"],
                "certified_lowering": p9["certified_lowering"],
                "multi_kernel_attestation": p9["multi_kernel_attestation"],
                "export_bundle": p9.get("export_bundle"),
                "compiler_tv_fuzzer": p9.get("compiler_tv_fuzzer"),
                "proved": p9["proved"],
                "total": p9["total"],
                "theorems_verified": p9["theorems_verified"],
                "negatives_rejected": p9["negatives_rejected"],
                "negatives_total": p9["negatives_total"],
            }
            if p9 is not None
            else None
        ),
        "pillar1": p1,
        "pillar2": p2,
        "pillar5": p5,
        "pillar6": p6,
        "pillar7": p7,
        "pillar8": p8,
        "pillar9": p9,
        "discrepancies_p3a": diffs,
        "discrepancies_p3b_cluster": cl_diffs,
        "discrepancies_p4_tck": p4["tck_failures"] if p4 is not None else [],
        "discrepancies_p4_cex": p4["cex_failures"] if p4 is not None else [],
    }
    out_path.write_text(json.dumps(summary, indent=2))
    print(f"Report written  : {out_path}")

    p4_ok = True if p4 is None else (
        p4["tck_matched"] == p4["tck_total"] and p4["cex_replay_matched"] == p4["cex_replay_total"]
    )
    p6_ok = True if p6 is None else (
        p6["repo_proved"] == p6["repo_total"]
        and p6["random_proved"] == p6["random_total"]
        and p6["negatives_rejected"] == p6["negatives_total"]
        and p6["multiframe_proved"] == p6["multiframe_total"]
        and p6["multiframe_negatives_rejected"] == p6["multiframe_negatives_total"]
        and p6["cluster_proved"] == p6["cluster_total"]
        and p6["cluster_negatives_rejected"] == p6["cluster_negatives_total"]
    )
    p7_ok = True if p7 is None else (
        len(p7["manifest_sha_mismatches"]) == 0
        and p7["matched"] == p7["total"]
        and (
            p7["tck_4lang"] is None
            or p7["tck_4lang"]["tck_matched"] == p7["tck_4lang"]["tck_total"]
        )
    )
    p8_ok = True if p8 is None else (
        p8["proved"] == p8["total"]
        and p8["negatives_rejected"] == p8["negatives_total"]
    )
    p9_ok = True if p9 is None else (
        p9["proved"] == p9["total"]
        and p9["negatives_rejected"] == p9["negatives_total"]
    )
    all_ok = (
        p1_ok == len(p1)
        and p2_ok == len(p2)
        and p3_ok == len(p3)
        and cl_ok == len(p3_cluster)
        and p4_ok
        and p5_ok == len(p5)
        and p6_ok
        and p7_ok
        and p8_ok
        and p9_ok
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
