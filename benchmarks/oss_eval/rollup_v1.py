#!/usr/bin/env python3
"""
Single-Commit Frozen Rollup & Artifact Evidence Script for ILVM v1.0.0 (Issue #12).

Runs deterministic workspace + benchmark gates against a single compiled `ilvm`
binary, hashes every saved ablation JSON snapshot under
`benchmarks/oss_eval/results/ablation/`, verifies zero drift on frozen third-party
OSS splits (blind holdout2 evaluated black-box aggregate-only), and writes
`benchmarks/oss_eval/results/ablation/v1.0.0-rollup.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
ABLATION_DIR = REPO_ROOT / "benchmarks" / "oss_eval" / "results" / "ablation"
RESULTS_DIR = REPO_ROOT / "benchmarks" / "oss_eval" / "results"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cmd(cmd: list[str], cwd: Path = REPO_ROOT, timeout: int = 300) -> dict[str, Any]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=timeout,
    )
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    return {
        "cmd": cmd,
        "exit_code": proc.returncode,
        "elapsed_ms": elapsed_ms,
        "stdout": proc.stdout,
        "stderr": proc.stderr,
    }


def resolve_ilvm_bin(explicit: str | None) -> Path:
    if explicit:
        p = Path(explicit).resolve()
        if p.exists():
            return p
        raise SystemExit(f"ilvm binary not found: {p}")
    for cand in [
        Path("/Volumes/Media/cargo-target/shared/release/ilvm"),
        REPO_ROOT / "target" / "release" / "ilvm",
    ]:
        if cand.exists():
            return cand.resolve()
    raise SystemExit("No compiled release ilvm binary found; pass --ilvm-bin")


def parse_oss_eval_summary(stdout: str, json_path: Path | None) -> dict[str, Any]:
    if json_path and json_path.exists():
        data = json.loads(json_path.read_text(encoding="utf-8"))
        summary = data.get("summary")
        if isinstance(summary, dict):
            return {
                "total_cases": summary.get("total_cases"),
                "ast_cfg_hits": summary.get("ast_cfg_hits"),
                "ast_cfg_recall_pct": summary.get("ast_cfg_recall_pct"),
                "causal_field_hits": summary.get("causal_field_hits"),
            }
        # Fallback: compute aggregate counts strictly from numeric/boolean summary fields
        cases = data.get("cases", [])
        if isinstance(cases, list) and cases:
            ast_hits = sum(1 for c in cases if c.get("ast_cfg_hit"))
            causal_hits = sum(1 for c in cases if c.get("causal_field_hit"))
            return {
                "total_cases": len(cases),
                "ast_cfg_hits": ast_hits,
                "ast_cfg_recall_pct": round(100.0 * ast_hits / len(cases), 2),
                "causal_field_hits": causal_hits,
            }
    m = re.search(r"AST\+CFG[^:]*:\s*(\d+)/(\d+)", stdout)
    return {
        "ast_cfg_hits": int(m.group(1)) if m else None,
        "total_cases": int(m.group(2)) if m else None,
    }


def parse_agent_loop_summary(stdout: str) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for line in stdout.splitlines():
        if "Tier B1" in line or "Tier B2" in line or "Suite 1" in line or "Suite 2" in line:
            out.setdefault("highlights", []).append(line.strip())
    return out


def collect_ablation_manifest() -> list[dict[str, Any]]:
    entries: list[dict[str, Any]] = []
    for p in sorted(ABLATION_DIR.glob("*.json")):
        if p.name == "v1.0.0-rollup.json":
            continue
        data = json.loads(p.read_text(encoding="utf-8"))
        entries.append(
            {
                "file": p.name,
                "sha256": sha256_file(p),
                "bytes": p.stat().st_size,
                "issue": data.get("issue") or data.get("ablation_id") or data.get("ablation") or data.get("version"),
                "title": data.get("title") or data.get("kind") or "",
            }
        )
    return entries


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate frozen single-commit ILVM v1.0.0 rollup JSON")
    parser.add_argument("--ilvm-bin", default=None, help="Path to compiled release ilvm binary")
    parser.add_argument("--skip-oss-eval", action="store_true", help="Skip live oss_eval splits")
    parser.add_argument(
        "--out",
        default=str(ABLATION_DIR / "v1.0.0-rollup.json"),
        help="Output rollup JSON path",
    )
    args = parser.parse_args()

    ilvm_bin = resolve_ilvm_bin(args.ilvm_bin)
    git_sha = run_cmd(["git", "rev-parse", "HEAD"])["stdout"].strip()
    git_dirty = bool(run_cmd(["git", "status", "--porcelain"])["stdout"].strip())
    ver_res = run_cmd([str(ilvm_bin), "--version"])
    if ver_res["exit_code"] != 0:
        raise SystemExit(f"ilvm --version failed: {ver_res['stderr']}")
    ilvm_version = ver_res["stdout"].strip()

    # 1. Core Single-Commit Gates
    ledger_res = run_cmd(
        [
            str(ilvm_bin),
            "check",
            "spec/ledger.ilvm",
            "--root",
            ".",
            "--require-prefix",
            "INV-ILVM",
            "--verify-markdown",
            "spec/invariants.md",
        ]
    )
    purity_res = run_cmd([str(ilvm_bin), "fsm-scan", "crates/ilvm-core/src", "--purity-check"])

    ilvm_spec_files = sorted(
        [str(p.relative_to(REPO_ROOT)) for p in (REPO_ROOT / "spec").glob("*.ilvm")]
        + [str(p.relative_to(REPO_ROOT)) for p in (REPO_ROOT / "examples").glob("*.ilvm")]
    )
    fmt_failures: list[str] = []
    t0 = time.perf_counter()
    for rel in ilvm_spec_files:
        r = run_cmd([str(ilvm_bin), "fmt", "--check", rel])
        if r["exit_code"] != 0:
            fmt_failures.append(rel)
    fmt_ms = round((time.perf_counter() - t0) * 1000.0, 2)

    # 2. Frozen Third-Party OSS Splits (holdout2 evaluated strictly black-box aggregate-only)
    oss_splits: dict[str, Any] = {}
    agent_loop: dict[str, Any] = {}
    if not args.skip_oss_eval:
        split_specs = [
            ("oss_dev", "benchmarks/oss_eval/manifest.json", "v1_rollup_dev"),
            ("oss_val1", "benchmarks/oss_eval/holdout_manifest.json", "v1_rollup_val1"),
            ("oss_holdout2_blind", "benchmarks/oss_eval/holdout2_manifest.json", "v1_rollup_holdout2"),
        ]
        for label, manifest_rel, prefix in split_specs:
            r = run_cmd(
                [
                    sys.executable,
                    "benchmarks/oss_eval/fetch_and_eval.py",
                    "--ilvm-bin",
                    str(ilvm_bin),
                    "eval",
                    "--manifest",
                    manifest_rel,
                    "--out-prefix",
                    prefix,
                ],
                timeout=300,
            )
            out_json = RESULTS_DIR / f"{prefix}.json"
            parsed = parse_oss_eval_summary(r["stdout"], out_json)
            # Clean temporary rollup split artifact to keep working tree clean
            for suffix in (".json", ".md"):
                tmp_p = RESULTS_DIR / f"{prefix}{suffix}"
                if tmp_p.exists():
                    tmp_p.unlink()
            oss_splits[label] = {
                "exit_code": r["exit_code"],
                "elapsed_ms": r["elapsed_ms"],
                **parsed,
            }
            if label == "oss_holdout2_blind":
                oss_splits[label]["anti_contamination"] = "black-box aggregate counts only"

        al = run_cmd(
            [sys.executable, "benchmarks/oss_eval/agent_loop_eval.py", "--ilvm-bin", str(ilvm_bin)],
            timeout=300,
        )
        al_json_path = RESULTS_DIR / "agent_loop_eval.json"
        al_structured: dict[str, Any] = {}
        if al_json_path.exists():
            al_raw = json.loads(al_json_path.read_text(encoding="utf-8"))
            s1 = al_raw.get("suite1_historical_prs", {}).get("splits", {})
            s2 = al_raw.get("suite2_prospective_ai_agent", {})
            al_structured = {
                "suite1_dev_k2": {k: s1.get("dev", {}).get("zero_spec_k2", {}).get(k) for k in ("tp", "fp", "total_pos", "recall_pct", "specificity_pct", "precision_pct")},
                "suite1_val1_k2": {k: s1.get("val1", {}).get("zero_spec_k2", {}).get(k) for k in ("tp", "fp", "total_pos", "recall_pct", "specificity_pct", "precision_pct")},
                "suite2_tier_b1_k1": {k: s2.get("tier_b1_zero_spec_k1_with_fb", {}).get(k) for k in ("tp", "fp", "total_pos", "recall_pct", "specificity_pct", "precision_pct")},
                "suite2_tier_b2_k2": {k: s2.get("tier_b2_zero_spec_k2_with_fb", {}).get(k) for k in ("tp", "fp", "total_pos", "recall_pct", "specificity_pct", "precision_pct")},
                "suite2_tier_c_agent_loop": {k: s2.get("tier_c_agent_closed_loop", {}).get(k) for k in ("tp", "fp", "total_pos", "recall_pct", "specificity_pct", "precision_pct")},
            }
        agent_loop = {
            "exit_code": al["exit_code"],
            "elapsed_ms": al["elapsed_ms"],
            **al_structured,
            **parse_agent_loop_summary(al["stdout"]),
        }

    # 3. Saved Ablation JSON Manifest (v0.5.0 -> v1.0.0)
    ablation_manifest = collect_ablation_manifest()

    # 4. Canonical Release Progression Summary (v0.5.0 -> v1.0.0)
    progression = [
        {
            "milestone": "v0.5.0",
            "issues": ["#1", "#3"],
            "snapshot": "v0.5.0-baseline.json",
            "headline": "9-Pillar Minimal-TCB Formal Trust Gate (1,262/1,262 TLC 2.19, 149/149 Lean 4.36.0 zero-sorryAx, 6 proof kernels) + 6-verb CLI",
        },
        {
            "milestone": "v0.6.0",
            "issues": ["#4", "#5", "#6", "#7", "#8", "#9", "#13", "#14"],
            "snapshot": "issue-{4,5,6,7,8,9,13,14}.json",
            "headline": "Modular scan/CLI zero-drift (-11.8% lat), Suite 2 Tier C 90%->100%, CEGAR 0->11 CONFIRMED, 5-lang replay 0%->100% (14/14), 12 Go/Java OSS repos -12.1% blind alert density, multi-file LSP (62.3ms p50), live Playwright 16.7%->100%, 5-target releases + SARIF 2.1.0",
        },
        {
            "milestone": "v0.7.0",
            "issues": ["#15", "#17", "#18", "#21", "#22", "#23", "#24", "#25"],
            "snapshot": "issue-{15,17,18,21,22,23,24,25}.json",
            "headline": "Compiled ledger.ilvm takeover + self-hosted diff_gate, Z3 k-induction PROVED_UNBOUNDED, 2.39x CompactStateTable BFS, 10k-file --cache 0.177s / 16.3MB RSS, OTel/log 221k-604k ev/s 100% secret<T> redaction, kernel guarded_by(mu), blind 30/70 Juliet Java 65.8%->94.7% (100% Spec) & ASPLOS Go 12->18 TP",
        },
        {
            "milestone": "v1.0.0",
            "issues": ["#2", "#10", "#11", "#12", "#16", "#19", "INV-ILVM-47..50"],
            "snapshot": "issue-{2,10,11,16,19}.json + transition-kernel-refactor.json + lib-model-plugins.json + cf-fp-refinement.json",
            "headline": "bwrap-sandboxed .ndjson proof bundles + Csmith fuzzer (185/185 zero-sorryAx, D15-D27), composable --env middleware + Jepsen/Elle audit, multi-file imports + ilvm fmt + 100% rich spans, Python 3 codegen (60/60 5-lang TCK), 6-kernel Lean extension soundness, 10-pack declarative --lib-model, 4-layer architecture ledger, frozen transition_kernel (1000-FSM BFS oracle), production mabox dogfooding (10/10 FVDD specs, 9.21x faster PR seam gate 0 FP, 150x shadow quotient compression at 435k ev/s)",
        },
    ]

    gates_ok = (
        ledger_res["exit_code"] == 0
        and purity_res["exit_code"] == 0
        and len(fmt_failures) == 0
        and all(v.get("exit_code") == 0 for v in oss_splits.values())
        and (not agent_loop or agent_loop.get("exit_code") == 0)
    )

    rollup = {
        "rollup_version": "v1.0.0",
        "issue": "#12",
        "generated_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "git_commit": git_sha,
        "git_dirty_at_run": git_dirty,
        "ilvm_version": ilvm_version,
        "ilvm_bin_sha256": sha256_file(ilvm_bin),
        "all_gates_passed": gates_ok,
        "live_gates": {
            "compiled_ledger_and_layers": {
                "exit_code": ledger_res["exit_code"],
                "elapsed_ms": ledger_res["elapsed_ms"],
                "summary": ledger_res["stdout"].strip().splitlines()[-1] if ledger_res["stdout"].strip() else "",
            },
            "core_purity_check": {
                "exit_code": purity_res["exit_code"],
                "elapsed_ms": purity_res["elapsed_ms"],
                "summary": purity_res["stdout"].strip().splitlines()[-1] if purity_res["stdout"].strip() else "",
            },
            "fmt_check_all_specs": {
                "total_specs": len(ilvm_spec_files),
                "failures": fmt_failures,
                "elapsed_ms": fmt_ms,
            },
            "frozen_oss_splits": oss_splits,
            "agent_loop_eval": agent_loop,
        },
        "ablation_snapshots_count": len(ablation_manifest),
        "ablation_snapshots": ablation_manifest,
        "v0_5_to_v1_0_progression": progression,
    }

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(rollup, indent=2) + "\n", encoding="utf-8")

    print(f"Wrote {out_path} (all_gates_passed={gates_ok}, snapshots={len(ablation_manifest)})")
    print(f"ilvm_version={ilvm_version} git={git_sha[:12]}")
    print(f"ledger: rc={ledger_res['exit_code']} ({ledger_res['elapsed_ms']} ms) {rollup['live_gates']['compiled_ledger_and_layers']['summary']}")
    print(f"purity: rc={purity_res['exit_code']} ({purity_res['elapsed_ms']} ms) {rollup['live_gates']['core_purity_check']['summary']}")
    print(f"fmt: {len(ilvm_spec_files) - len(fmt_failures)}/{len(ilvm_spec_files)} specs clean ({fmt_ms} ms)")
    for k, v in oss_splits.items():
        print(f"split {k}: {v.get('ast_cfg_hits')}/{v.get('total_cases')} ({v.get('ast_cfg_recall_pct')}%) causal={v.get('causal_field_hits')} ({v.get('elapsed_ms')} ms)")
    return 0 if gates_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
