#!/usr/bin/env python3
from __future__ import annotations
"""Issue #10 Reproducible Ablation & Metric Gate Benchmark.

Measures all 3 Issue #10 exit metrics on the release `ilvm` binary:
1. Composable user-app x `--env` injected bug detection (OFF vs ON) across 6 buggy
   user `.ilvm` apps and 8 fixed/safe user `.ilvm` variants (Recall, Precision, Specificity, latency).
2. `GuardedPort<P>` runtime overhead (compiled `rustc -O`, raw vs guarded ns/tx over 200k txs).
3. `ilvm trace consistency` cycle-finding latency & accuracy on all 5 `examples/histories/`
   Jepsen/Elle fixtures plus scaled 50/200/500-tx Elle `list-append` histories.

Persists raw JSON to `benchmarks/oss_eval/results/ablation/issue-10.json`.
"""

import json
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HIST_DIR = ROOT / "examples" / "histories"
OUT_JSON = ROOT / "benchmarks" / "oss_eval" / "results" / "ablation" / "issue-10.json"


def find_release_bin() -> Path:
    candidates = [
        Path("/Volumes/Media/cargo-target/shared/release/ilvm"),
        ROOT / "target" / "release" / "ilvm",
    ]
    for c in candidates:
        if c.exists():
            return c
    raise FileNotFoundError("Release `ilvm` binary not found; run `cargo build --release -p ilvm-cli` first.")


def run_timed(cmd: list[str], cwd: Path | None = None) -> tuple[int, str, str, float]:
    t0 = time.perf_counter()
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    return p.returncode, p.stdout, p.stderr, round(dt_ms, 2)


def bench_user_app_env(ilvm: Path, tmp: Path) -> dict:
    apps = {
        "on_call_buggy.ilvm": """module on_call version 1
state OnCallRoster { alice_on_call: bool = true, bob_on_call: bool = true, }
invariant INV_AT_LEAST_ONE_ON_CALL "At least one doctor on call" { alice_on_call || bob_on_call }
flow alice_leave() requires alice_on_call && bob_on_call { if bob_on_call { alice_on_call = false; } }
flow bob_leave() requires alice_on_call && bob_on_call { if alice_on_call { bob_on_call = false; } }
""",
        "on_call_fenced.ilvm": """module on_call_fenced version 1
state OnCallRoster { alice_on_call: bool = true, bob_on_call: bool = true, roster_ver: u64 = 0, }
invariant INV_AT_LEAST_ONE_ON_CALL "At least one doctor on call" { alice_on_call || bob_on_call }
flow alice_leave() requires alice_on_call && bob_on_call { if bob_on_call { alice_on_call = false; roster_ver = roster_ver + 1; } }
flow bob_leave() requires alice_on_call && bob_on_call { if alice_on_call { bob_on_call = false; roster_ver = roster_ver + 1; } }
""",
        "bank_buggy.ilvm": """module bank_account version 1
state Account { balance: u64 = 0, monotonic committed_deposits: u64 = 0, }
invariant INV_NO_LOST_UPDATE "No lost update" { balance == committed_deposits }
flow deposit() requires balance < 2 && committed_deposits < 2 { balance = balance + 1; committed_deposits = committed_deposits + 1; }
""",
        "bank_cas.ilvm": """module bank_account_cas version 1
state Account { balance: u64 = 0, monotonic ver: u64 = 0, monotonic committed_deposits: u64 = 0, }
effects { readonly prepare_cas() -> (); }
invariant INV_NO_LOST_UPDATE "No lost update" { balance == committed_deposits }
flow deposit_cas() requires balance < 2 && committed_deposits < 2 {
  let snap_bal = balance; let snap_ver = ver;
  @cas_step perform prepare_cas() on { Rejected | Ambiguous => { return Err("retry"); } };
  if ver == snap_ver { balance = snap_bal + 1; ver = ver + 1; committed_deposits = committed_deposits + 1; }
}
""",
        "catalog.ilvm": """module catalog version 1
state Catalog { price: u64 = 1, }
invariant INV_PRICE_NONZERO "Price positive" { price >= 1 }
flow update_price() requires price < 3 { price = price + 1; }
""",
        "payment_buggy.ilvm": """module payment_buggy version 1
state Ledger { charged: bool = false, needs_reconcile: bool = false, }
effects { mutating charge_card() -> (); }
invariant INV_SAFE "Charged or reconciled" { !charged || !needs_reconcile }
flow process_order() requires !charged && !needs_reconcile {
  @charge perform charge_card() on { Rejected => { return Err("declined"); } Ambiguous => { needs_reconcile = true; return Err("amb"); } };
  charged = true;
}
""",
        "payment_idemp.ilvm": """module payment_idemp version 1
state Ledger { charged: bool = false, needs_reconcile: bool = false, }
effects { mutating idempotent(op_id) charge_card(op_id: u64) -> (); }
invariant INV_SAFE "Charged or reconciled" { !charged || !needs_reconcile }
flow process_order(op_id: u64) requires !charged && !needs_reconcile {
  @charge perform charge_card(op_id) on { Rejected => { return Err("declined"); } Ambiguous => { needs_reconcile = true; return Err("amb"); } };
  charged = true;
}
""",
        "profile_reader.ilvm": """module profile_reader version 1
type Status = enum { Active, Revoked }
state Session { status: Status = Active, bad_access: bool = false, }
effects {
  readonly read_status(cur: Status) -> Status;
  mutating revoke() -> () apply { status = Revoked; };
  mutating grant() -> () apply { if status == Revoked { bad_access = true; } };
}
invariant INV_NO_REVOKED_ACCESS "No access after revoke" { !bad_access }
flow do_revoke() requires status == Active { @rev perform revoke() on { Rejected | Ambiguous => { return Err("err"); } }; }
flow check_and_grant() {
  @rd let st = perform read_status(status) on { Rejected | Ambiguous => { return Err("err"); } };
  if st == Active { @gr perform grant() on { Rejected | Ambiguous => { return Err("err"); } }; }
}
""",
        "stack_buggy.ilvm": """module checkout_stack_buggy version 1
state Checkout { slot_a: bool = true, slot_b: bool = true, notified: bool = false, }
effects { mutating send_receipt() -> (); }
invariant INV_ONE_SLOT "One slot active" { slot_a || slot_b }
flow disable_a() requires slot_a && slot_b { if slot_b { slot_a = false; } }
flow disable_b() requires slot_a && slot_b { if slot_a { slot_b = false; } }
flow emit_receipt() requires !notified { @send perform send_receipt() on { Rejected | Ambiguous => { return Err("retry"); } }; notified = true; }
""",
        "stack_safe.ilvm": """module checkout_stack_safe version 1
state Checkout { slot_a: bool = true, slot_b: bool = true, notified: bool = false, }
effects { mutating idempotent(op_id) send_receipt(op_id: u64) -> (); }
invariant INV_ONE_SLOT "One slot active" { slot_a || slot_b }
flow disable_a() requires slot_a && slot_b { if slot_b { slot_a = false; } }
flow disable_b() requires slot_a && slot_b { if slot_a { slot_b = false; } }
flow emit_receipt(op_id: u64) requires !notified { @send perform send_receipt(op_id) on { Rejected | Ambiguous => { return Err("retry"); } }; notified = true; }
""",
    }
    app_dir = tmp / "apps"
    app_dir.mkdir(parents=True, exist_ok=True)
    for name, src in apps.items():
        (app_dir / name).write_text(src)

    cases = [
        # (case_id, file, env_arg, expected_buggy)
        ("write_skew_si_buggy", "on_call_buggy.ilvm", "storage:si", True),
        ("write_skew_ser_fixed", "on_call_buggy.ilvm", "storage:ser", False),
        ("write_skew_si_fenced_fixed", "on_call_fenced.ilvm", "storage:si", False),
        ("lost_update_rc_buggy", "bank_buggy.ilvm", "storage:rc", True),
        ("lost_update_si_fixed", "bank_buggy.ilvm", "storage:si", False),
        ("lost_update_rc_cas_fixed", "bank_cas.ilvm", "storage:rc", False),
        ("lookaside_cache_buggy", "catalog.ilvm", "cache:lookaside", True),
        ("lookaside_cache_fenced_fixed", "catalog.ilvm", "cache:lookaside-fenced", False),
        ("mq_double_apply_buggy", "payment_buggy.ilvm", "queue:at_least_once", True),
        ("mq_dedup_env_fixed", "payment_buggy.ilvm", "queue:at_least_once_idempotent", False),
        ("mq_user_idempotent_fixed", "payment_idemp.ilvm", "queue:at_least_once", False),
        ("eventual_stale_read_buggy", "profile_reader.ilvm", "storage:eventual", True),
        ("linearizable_read_fixed", "profile_reader.ilvm", "storage:linearizable", False),
        ("combined_stack_buggy", "stack_buggy.ilvm", "storage:si,cache:lookaside,queue:at_least_once", True),
        ("combined_stack_fixed", "stack_safe.ilvm", "storage:ser,cache:lookaside-fenced,queue:at_least_once", False),
    ]

    rows = []
    off_tp = off_fp = off_fn = off_tn = 0
    on_tp = on_fp = on_fn = on_tn = 0
    on_latencies = []

    for cid, fname, env_arg, is_buggy in cases:
        fpath = str(app_dir / fname)
        rc_off, _, _, ms_off = run_timed([str(ilvm), "check", fpath])
        rc_on, _, _, ms_on = run_timed([str(ilvm), "check", fpath, "--env", env_arg])
        flagged_off = rc_off != 0
        flagged_on = rc_on != 0
        on_latencies.append(ms_on)

        if is_buggy:
            if flagged_off: off_tp += 1
            else: off_fn += 1
            if flagged_on: on_tp += 1
            else: on_fn += 1
        else:
            if flagged_off: off_fp += 1
            else: off_tn += 1
            if flagged_on: on_fp += 1
            else: on_tn += 1

        rows.append({
            "case": cid,
            "env": env_arg,
            "expected_buggy": is_buggy,
            "off_flagged": flagged_off,
            "on_flagged": flagged_on,
            "off_ms": ms_off,
            "on_ms": ms_on,
        })

    def metrics(tp, fp, fn, tn):
        rec = round(100.0 * tp / (tp + fn), 2) if (tp + fn) else 0.0
        prec = round(100.0 * tp / (tp + fp), 2) if (tp + fp) else 100.0
        spec = round(100.0 * tn / (tn + fp), 2) if (tn + fp) else 100.0
        return {"tp": tp, "fp": fp, "fn": fn, "tn": tn, "recall_pct": rec, "precision_pct": prec, "specificity_pct": spec}

    return {
        "baseline_no_env_off": metrics(off_tp, off_fp, off_fn, off_tn),
        "composable_env_on": metrics(on_tp, on_fp, on_fn, on_tn),
        "avg_on_latency_ms": round(sum(on_latencies) / len(on_latencies), 2),
        "max_on_latency_ms": max(on_latencies),
        "cases": rows,
    }


def bench_guarded_port_overhead(ilvm: Path, tmp: Path) -> dict:
    out_dir = tmp / "ports"
    rc, _, err, _ = run_timed([
        str(ilvm), "build", "--emit", "middleware-port",
        "--lang", "rust,ts,go,java", "--adapter", "postgres,redis,kafka,etcd",
        "--out", str(out_dir),
    ])
    assert rc == 0, f"emit middleware-port failed: {err}"

    rs_port = (out_dir / "ilvm_middleware_ports.rs").read_text()
    bench_rs = tmp / "bench_guarded_port.rs"
    bench_rs.write_text(rs_port + r"""
use std::hint::black_box;
use std::time::Instant;

fn run_workload<P: SerializableTxPort>(port: &mut P, iters: usize) -> (i64, f64) {
    let t0 = Instant::now();
    let mut acc: i64 = 0;
    for i in 0..iters {
        let mut tx = port.begin();
        let v = port.read(&tx, "bal");
        port.write(&mut tx, "bal", v + 1);
        let _ = black_box(port.commit(tx));
        acc = acc.wrapping_add(v ^ (i as i64));
    }
    let ns_per_tx = t0.elapsed().as_nanos() as f64 / (iters as f64);
    (black_box(acc), ns_per_tx)
}

fn main() {
    let iters = 200_000usize;
    let mut raw = SerializableInMemoryStore::new(&[("bal", 0), ("doc_a", 1), ("doc_b", 1)]);
    let mut guarded = GuardedPort::new(SerializableInMemoryStore::new(&[("bal", 0), ("doc_a", 1), ("doc_b", 1)]));
    // Warmup
    let _ = run_workload(&mut raw, 10_000);
    let _ = run_workload(&mut guarded, 10_000);

    // 5 interleaved trials, take median
    let mut raw_samples = Vec::new();
    let mut guarded_samples = Vec::new();
    for _ in 0..5 {
        let (_, r_ns) = run_workload(&mut raw, iters);
        let (_, g_ns) = run_workload(&mut guarded, iters);
        raw_samples.push(r_ns);
        guarded_samples.push(g_ns);
    }
    raw_samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
    guarded_samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let raw_med = raw_samples[2];
    let guarded_med = guarded_samples[2];
    let delta_ns = guarded_med - raw_med;
    let overhead_pct = if raw_med > 0.0 { (delta_ns / raw_med) * 100.0 } else { 0.0 };
    println!(
        "{{\"iterations_per_trial\":{},\"trials\":5,\"raw_median_ns_per_tx\":{:.2},\"guarded_median_ns_per_tx\":{:.2},\"delta_ns_per_tx\":{:.2},\"overhead_pct\":{:.2},\"guarded_commits\":{}}}",
        iters, raw_med, guarded_med, delta_ns, overhead_pct, guarded.commits
    );
}
""")
    bench_bin = tmp / "bench_guarded_port"
    rc, _, err, _ = run_timed(["rustc", "-O", "--edition", "2021", str(bench_rs), "-o", str(bench_bin)])
    assert rc == 0, f"rustc -O failed: {err}"
    rc, out, err, _ = run_timed([str(bench_bin)])
    assert rc == 0, f"bench_guarded_port failed: {err}"
    return json.loads(out.strip())


def bench_jepsen_elle_audit(ilvm: Path, tmp: Path) -> dict:
    fixtures = [
        ("elle_dirty_write_g0", HIST_DIR / "elle_dirty_write_g0.jsonl", "ru", False, "G0"),
        ("elle_lost_update_rc", HIST_DIR / "elle_lost_update.jsonl", "rc", True, None),
        ("elle_lost_update_si", HIST_DIR / "elle_lost_update.jsonl", "si", False, "G-SI"),
        ("elle_write_skew_si", HIST_DIR / "elle_write_skew.jsonl", "si", True, None),
        ("elle_write_skew_ser", HIST_DIR / "elle_write_skew.jsonl", "ser", False, "G2-item"),
        ("elle_serializable_ok", HIST_DIR / "elle_serializable_ok.jsonl", "ser", True, None),
        ("jepsen_kv_non_linearizable", HIST_DIR / "jepsen_kv_non_linearizable.jsonl", "linearizable", False, "NON_LINEARIZABLE"),
    ]
    fixture_results = []
    for name, path, model, expect_ok, expect_anom in fixtures:
        rc, out, err, ms = run_timed([
            str(ilvm), "trace", "consistency", str(path), "--model", model, "--format", "json"
        ])
        rep = json.loads(out)
        assert rep["ok"] == expect_ok, f"{name}: expected ok={expect_ok}, got {rep}"
        if expect_anom is not None:
            assert any(v["anomaly"] == expect_anom for v in rep["violations"]), f"{name}: missing {expect_anom} in {rep}"
        fixture_results.append({
            "fixture": name,
            "model": model,
            "ok": rep["ok"],
            "transactions_checked": rep["transactions_checked"],
            "operations_checked": rep["operations_checked"],
            "dsg_edges": rep["dsg_edges"],
            "detected_anomalies": [v["anomaly"] for v in rep["violations"]],
            "wall_ms": ms,
        })

    # Scaling benchmark: 50, 200, 500 transactions Elle list-append with injected G2-item at tail
    scale_results = []
    for n_tx in [50, 200, 500]:
        lines = []
        # Chain of (n_tx - 2) clean serializable appends across 10 keys
        per_key_lists: dict[str, list[int]] = {f"k{i}": [] for i in range(10)}
        idx = 0
        for i in range(1, n_tx - 1):
            k = f"k{i % 10}"
            prev = list(per_key_lists[k])
            per_key_lists[k].append(i)
            lines.append(json.dumps({
                "index": idx, "time": idx, "process": i % 8, "type": "ok", "f": "txn",
                "value": [["r", k, prev], ["append", k, i]],
            }))
            idx += 1
        # Inject a minimal G2-item Write Skew cycle at the tail on two fresh keys (wx, wy)
        lines.append(json.dumps({
            "index": idx, "time": idx, "process": 0, "type": "ok", "f": "txn",
            "value": [["r", "wx", []], ["append", "wy", 9001]],
        }))
        idx += 1
        lines.append(json.dumps({
            "index": idx, "time": idx, "process": 1, "type": "ok", "f": "txn",
            "value": [["r", "wy", []], ["append", "wx", 9002]],
        }))
        hfile = tmp / f"elle_scale_{n_tx}.jsonl"
        hfile.write_text("\n".join(lines) + "\n")
        rc, out, err, ms = run_timed([
            str(ilvm), "trace", "consistency", str(hfile), "--model", "ser", "--format", "json"
        ])
        rep = json.loads(out)
        assert not rep["ok"] and any(v["anomaly"] == "G2-item" for v in rep["violations"]), f"scale {n_tx}: {rep}"
        scale_results.append({
            "transactions": rep["transactions_checked"],
            "operations": rep["operations_checked"],
            "dsg_edges": rep["dsg_edges"],
            "detected_anomaly": rep["violations"][0]["anomaly"],
            "cycle": rep["violations"][0]["cycle"],
            "wall_ms": ms,
        })

    return {
        "fixtures": fixture_results,
        "scaling_elle_list_append": scale_results,
    }


def main():
    ilvm = find_release_bin()
    tmp = Path(tempfile.mkdtemp(prefix="ilvm_issue10_bench_"))
    try:
        res = {
            "issue": 10,
            "title": "Composable User-App x Middleware Consistency Checking, 4-Lang Port TCKs & Jepsen/Elle Audit",
            "binary": str(ilvm),
            "pillar1_user_app_middleware_env_ablation": bench_user_app_env(ilvm, tmp),
            "pillar2_guarded_port_runtime_overhead": bench_guarded_port_overhead(ilvm, tmp),
            "pillar3_jepsen_elle_trace_audit": bench_jepsen_elle_audit(ilvm, tmp),
        }
        OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
        OUT_JSON.write_text(json.dumps(res, indent=2) + "\n")
        print(json.dumps(res, indent=2))
        print(f"\nSaved snapshot to {OUT_JSON}")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()
