#!/usr/bin/env python3
"""Issue #19 Metric Gate Benchmark:
Measures:
1. 5-Language Differential TCK Pass Matrix (Rust, TS/Node, Python 3, Go, Java) across all 12
   flagship specs (including `codex_agent_harness.ilvm`, `quorum_ec_write.ilvm`, and self-hosted
   `spec/cegar_verifier.ilvm` & `spec/diff_gate.ilvm`).
2. End-to-End TCK Compile+Run Wall-Clock Latency & Pure FSM Step Throughput across all 5 languages.
3. Pillar 4 / Pillar 7 CI Wall-Clock Impact (measuring Python's marginal runtime across 37 specs).
4. `ilvm-core` purity check (0 violations).
"""

import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT_JSON = REPO_ROOT / "benchmarks/oss_eval/results/ablation/issue-19.json"

FLAGSHIP_SPECS = [
    "examples/sandbox_migrate_v1.ilvm",
    "examples/sandbox_migrate_v2.ilvm",
    "examples/codex_agent_harness.ilvm",
    "examples/quorum_ec_write.ilvm",
    "examples/minio_ec_quorum_heal.ilvm",
    "examples/ray_plasma_lifecycle.ilvm",
    "examples/frontend_checkout_flow.ilvm",
    "examples/liveness_retry_ok.ilvm",
    "examples/distributed_leader_lease.ilvm",
    "examples/async_close_race.ilvm",
    "spec/cegar_verifier.ilvm",
    "spec/diff_gate.ilvm",
]

SENTINELS = {
    "rust": "ILVM_TEST_HARNESS_OK",
    "ts": "ILVM_TEST_HARNESS_TS_OK",
    "python": "ILVM_TEST_HARNESS_PYTHON_OK",
    "go": "ILVM_TEST_HARNESS_GO_OK",
    "java": "ILVM_TEST_HARNESS_JAVA_OK",
}


def find_ilvm_bin() -> str:
    for c in [
        "/Volumes/Media/cargo-target/shared/release/ilvm",
        str(REPO_ROOT / "target/release/ilvm"),
        "/Volumes/Media/cargo-target/shared/debug/ilvm",
    ]:
        if os.path.isfile(c) and os.access(c, os.X_OK):
            return c
    raise SystemExit("ilvm release binary not found")


def find_java_tools() -> tuple[str, str]:
    candidates = []
    if os.environ.get("JAVA_HOME"):
        candidates.append(pathlib.Path(os.environ["JAVA_HOME"]) / "bin")
    for p in sorted(pathlib.Path("/opt/homebrew/opt").glob("openjdk*/bin")):
        candidates.append(p)
    for d in candidates:
        jc = d / "javac"
        jv = d / "java"
        if jc.is_file() and jv.is_file():
            return str(jc), str(jv)
    return shutil.which("javac") or "javac", shutil.which("java") or "java"


def eval_5lang_tck_matrix(bin_path: str, env: dict) -> dict:
    langs = ["rust", "ts", "python", "go", "java"]
    per_lang = {lg: {"passed": 0, "total": len(FLAGSHIP_SPECS), "times_ms": [], "failures": []} for lg in langs}
    matrix = []

    for rel in FLAGSHIP_SPECS:
        sp = REPO_ROOT / rel
        row = {"spec": rel}
        with tempfile.TemporaryDirectory(prefix="ilvm_5lang_") as td:
            for lg in langs:
                out_dir = pathlib.Path(td) / lg
                t0 = time.perf_counter()
                p = subprocess.run(
                    [bin_path, "test-harness", str(sp), "--lang", lg, "--out", str(out_dir), "--run"],
                    capture_output=True,
                    text=True,
                    env=env,
                    timeout=90,
                )
                ms = round((time.perf_counter() - t0) * 1000.0, 2)
                combined = p.stdout + "\n" + p.stderr
                ok = p.returncode == 0 and SENTINELS[lg] in combined
                row[f"{lg}_ok"] = ok
                row[f"{lg}_ms"] = ms
                per_lang[lg]["times_ms"].append(ms)
                if ok:
                    per_lang[lg]["passed"] += 1
                else:
                    per_lang[lg]["failures"].append({"spec": rel, "err": combined.strip()[:300]})
        matrix.append(row)

    summary = {}
    for lg in langs:
        ts = per_lang[lg]["times_ms"]
        summary[lg] = {
            "passed": per_lang[lg]["passed"],
            "total": per_lang[lg]["total"],
            "pass_pct": round(100.0 * per_lang[lg]["passed"] / per_lang[lg]["total"], 1),
            "avg_compile_and_run_ms": round(sum(ts) / len(ts), 2),
            "total_compile_and_run_ms": round(sum(ts), 2),
            "failures": per_lang[lg]["failures"],
        }
    return {"summary": summary, "matrix": matrix}


def bench_step_throughput(bin_path: str, env: dict) -> dict:
    """Measure pure FSM step() throughput (steps/sec & ns/step) across Rust, TS, Python, Go, Java
    on `examples/sandbox_migrate_v1.ilvm` (5 steps per full migration cycle)."""
    sp = REPO_ROOT / "examples/sandbox_migrate_v1.ilvm"
    results = {}
    with tempfile.TemporaryDirectory(prefix="ilvm_perf5_") as td:
        td_p = pathlib.Path(td)
        subprocess.run(
            [bin_path, "build", str(sp), "--emit", "rust,ts,python,go,java", "--out", str(td_p)],
            check=True,
            capture_output=True,
            text=True,
        )

        # 1. Python (20,000 full 5-step cycles = 100,000 steps)
        py_bench = td_p / "bench.py"
        py_bench.write_text(
            """import sys, time
sys.path.insert(0, '.')
import sandbox_migrate_v1 as m
N = 20000
inp0 = m.InputStartMigrate(target=m.NodeId.NodeB)
o1 = m.InputResume(outcome=m.OutcomeBumpFenceOk(value=2))
o2 = m.InputResume(outcome=m.OutcomeCheckpointOk(value="ok"))
o3 = m.InputResume(outcome=m.OutcomeFenceNodeOk())
o4 = m.InputResume(outcome=m.OutcomeStartOnOk())
t0 = time.perf_counter()
for _ in range(N):
    r = m.step(m.initial_machine(), inp0)
    r = m.step(r.machine, o1)
    r = m.step(r.machine, o2)
    r = m.step(r.machine, o3)
    r = m.step(r.machine, o4)
dt = time.perf_counter() - t0
steps = N * 5
print(f"{steps/dt:.1f} {(dt*1e9)/steps:.1f}")
"""
        )
        p = subprocess.run([sys.executable, str(py_bench)], cwd=td_p, capture_output=True, text=True, check=True)
        sps, ns = map(float, p.stdout.strip().split())
        results["python"] = {"steps": 100000, "steps_per_sec": round(sps, 1), "ns_per_step": round(ns, 1)}

        # 2. TypeScript / Node (50,000 cycles = 250,000 steps)
        ts_bench = td_p / "bench.ts"
        ts_bench.write_text(
            """import * as m from "./sandbox_migrate_v1.ts";
const N = 50000;
const inp0: m.Input = { kind: "StartMigrate", target: "NodeB" };
const o1: m.Input = { kind: "Resume", outcome: { kind: "BumpFenceOk", value: 2 } };
const o2: m.Input = { kind: "Resume", outcome: { kind: "CheckpointOk", value: "ok" } };
const o3: m.Input = { kind: "Resume", outcome: { kind: "FenceNodeOk" } };
const o4: m.Input = { kind: "Resume", outcome: { kind: "StartOnOk" } };
for (let w = 0; w < 1000; w++) {
  let r = m.step(m.initialMachine(), inp0);
  r = m.step(r.machine, o1); r = m.step(r.machine, o2); r = m.step(r.machine, o3); r = m.step(r.machine, o4);
}
const t0 = performance.now();
for (let i = 0; i < N; i++) {
  let r = m.step(m.initialMachine(), inp0);
  r = m.step(r.machine, o1);
  r = m.step(r.machine, o2);
  r = m.step(r.machine, o3);
  r = m.step(r.machine, o4);
}
const dt = (performance.now() - t0) / 1000.0;
const steps = N * 5;
console.log(`${(steps/dt).toFixed(1)} ${((dt*1e9)/steps).toFixed(1)}`);
"""
        )
        p = subprocess.run(["node", str(ts_bench)], cwd=td_p, capture_output=True, text=True, check=True)
        sps, ns = map(float, p.stdout.strip().split())
        results["ts"] = {"steps": 250000, "steps_per_sec": round(sps, 1), "ns_per_step": round(ns, 1)}

        # 3. Rust (-O, 200,000 cycles = 1,000,000 steps)
        rs_bench = td_p / "bench.rs"
        rs_bench.write_text(
            """mod sandbox_migrate_v1;
use sandbox_migrate_v1 as sut;
use std::time::Instant;
fn main() {
    let n = 200_000usize;
    let mut acc = 0u64;
    let t0 = Instant::now();
    for _ in 0..n {
        let mut m = sut::Machine::new();
        let _ = m.step(sut::Input::StartMigrate { target: sut::NodeId::NodeB }).unwrap();
        let _ = m.step(sut::Input::Resume(sut::EffectOutcome::BumpFenceOk(2))).unwrap();
        let _ = m.step(sut::Input::Resume(sut::EffectOutcome::CheckpointOk("ok".into()))).unwrap();
        let _ = m.step(sut::Input::Resume(sut::EffectOutcome::FenceNodeOk)).unwrap();
        let _ = m.step(sut::Input::Resume(sut::EffectOutcome::StartOnOk)).unwrap();
        acc = acc.wrapping_add(m.state.fence);
    }
    let dt = t0.elapsed().as_secs_f64();
    let steps = (n * 5) as f64;
    std::hint::black_box(acc);
    println!("{:.1} {:.1}", steps / dt, (dt * 1e9) / steps);
}
"""
        )
        rs_bin = td_p / "bench_rs"
        subprocess.run(["rustc", "-O", "--edition", "2021", str(rs_bench), "-o", str(rs_bin)], check=True, capture_output=True)
        p = subprocess.run([str(rs_bin)], capture_output=True, text=True, check=True)
        sps, ns = map(float, p.stdout.strip().split())
        results["rust"] = {"steps": 1000000, "steps_per_sec": round(sps, 1), "ns_per_step": round(ns, 1)}

        # 4. Go (200,000 cycles = 1,000,000 steps)
        go_dir = td_p / "gobench"
        go_dir.mkdir()
        (go_dir / "go.mod").write_text("module ilvm.local/bench\n\ngo 1.21\n")
        shutil.copy(td_p / "sandbox_migrate_v1.go", go_dir / "sandbox_migrate_v1.go")
        # Read package name from generated go file
        go_pkg = [l.split()[1] for l in (go_dir / "sandbox_migrate_v1.go").read_text().splitlines() if l.startswith("package ")][0]
        (go_dir / "bench_test.go").write_text(
            f"""package {go_pkg}
import ("fmt"; "testing"; "time")
func TestStepThroughput(t *testing.T) {{
    const N = 200000
    var acc uint64
    t0 := time.Now()
    for i := 0; i < N; i++ {{
        m := NewMachine()
        _, _ = m.Step(Input{{Kind: InputStartMigrate, StartMigrateTarget: NodeIdNodeB}})
        _, _ = m.Step(Input{{Kind: InputResume, Outcome: EffectOutcome{{Kind: OutcomeBumpFenceOk, BumpFenceValue: 2}}}})
        _, _ = m.Step(Input{{Kind: InputResume, Outcome: EffectOutcome{{Kind: OutcomeCheckpointOk, CheckpointValue: "ok"}}}})
        _, _ = m.Step(Input{{Kind: InputResume, Outcome: EffectOutcome{{Kind: OutcomeFenceNodeOk}}}})
        _, _ = m.Step(Input{{Kind: InputResume, Outcome: EffectOutcome{{Kind: OutcomeStartOnOk}}}})
        acc += m.State.Fence
    }}
    dt := time.Since(t0).Seconds()
    steps := float64(N * 5)
    fmt.Printf("GO_BENCH %.1f %.1f %d\\n", steps/dt, (dt*1e9)/steps, acc)
}}
"""
        )
        p = subprocess.run(["go", "test", "-v", "-run", "TestStepThroughput"], cwd=go_dir, capture_output=True, text=True, check=True)
        for line in p.stdout.splitlines():
            if line.startswith("GO_BENCH "):
                parts = line.split()
                results["go"] = {"steps": 1000000, "steps_per_sec": round(float(parts[1]), 1), "ns_per_step": round(float(parts[2]), 1)}

        # 5. Java (200,000 cycles = 1,000,000 steps)
        jc, jv = env["ILVM_CEGAR_JAVAC"], env["ILVM_CEGAR_JAVA"]
        java_bench = td_p / "BenchJava.java"
        java_bench.write_text(
            """public class BenchJava {
    public static void main(String[] args) {
        int warmup = 10000, N = 200000;
        long acc = 0;
        for (int i = 0; i < warmup; i++) {
            var m = new SandboxMigrateV1.Machine();
            m.step(SandboxMigrateV1.Input.startMigrate(SandboxMigrateV1.NodeId.NodeB));
            m.step(SandboxMigrateV1.Input.resume(SandboxMigrateV1.EffectOutcome.bumpFenceOk(2L)));
            m.step(SandboxMigrateV1.Input.resume(SandboxMigrateV1.EffectOutcome.checkpointOk("ok")));
            m.step(SandboxMigrateV1.Input.resume(SandboxMigrateV1.EffectOutcome.fenceNodeOk()));
            m.step(SandboxMigrateV1.Input.resume(SandboxMigrateV1.EffectOutcome.startOnOk()));
        }
        long t0 = System.nanoTime();
        for (int i = 0; i < N; i++) {
            var m = new SandboxMigrateV1.Machine();
            m.step(SandboxMigrateV1.Input.startMigrate(SandboxMigrateV1.NodeId.NodeB));
            m.step(SandboxMigrateV1.Input.resume(SandboxMigrateV1.EffectOutcome.bumpFenceOk(2L)));
            m.step(SandboxMigrateV1.Input.resume(SandboxMigrateV1.EffectOutcome.checkpointOk("ok")));
            m.step(SandboxMigrateV1.Input.resume(SandboxMigrateV1.EffectOutcome.fenceNodeOk()));
            m.step(SandboxMigrateV1.Input.resume(SandboxMigrateV1.EffectOutcome.startOnOk()));
            acc += m.state.fence;
        }
        double dt = (System.nanoTime() - t0) / 1e9;
        double steps = N * 5.0;
        System.out.printf("%.1f %.1f %d%n", steps / dt, (dt * 1e9) / steps, acc);
    }
}
"""
        )
        subprocess.run([jc, str(td_p / "SandboxMigrateV1.java"), str(java_bench)], check=True, capture_output=True, text=True)
        p = subprocess.run([jv, "-cp", str(td_p), "BenchJava"], capture_output=True, text=True, check=True)
        parts = p.stdout.strip().split()
        results["java"] = {"steps": 1000000, "steps_per_sec": round(float(parts[0]), 1), "ns_per_step": round(float(parts[1]), 1)}

    return results


def eval_third_party_tlaplus_python_closure(bin_path: str, env: dict) -> dict:
    """Measure live Python TCK across all 7 official `tlaplus/Examples` ported `.ilvm` specs."""
    tp_dir = REPO_ROOT / "benchmarks/tlc_oracle/third_party_tlaplus_examples/ilvm_specs"
    specs = sorted(tp_dir.glob("*.ilvm"))
    passed = 0
    times_ms = []
    details = []
    for sp in specs:
        # Check if spec itself is safe under `ilvm check` (buggy negative controls skipped for passing TCK)
        chk = subprocess.run([bin_path, "check", str(sp)], capture_output=True, text=True)
        if chk.returncode != 0:
            continue
        with tempfile.TemporaryDirectory() as td:
            t0 = time.perf_counter()
            p = subprocess.run(
                [bin_path, "test-harness", str(sp), "--lang", "python", "--out", td, "--run"],
                capture_output=True,
                text=True,
                env=env,
                timeout=60,
            )
            ms = round((time.perf_counter() - t0) * 1000.0, 2)
            ok = p.returncode == 0 and SENTINELS["python"] in p.stdout
            times_ms.append(ms)
            passed += int(ok)
            details.append({"spec": sp.name, "ok": ok, "ms": ms})
    return {
        "passed": passed,
        "total": len(details),
        "total_ms": round(sum(times_ms), 2),
        "avg_ms": round(sum(times_ms) / len(times_ms), 2) if times_ms else 0.0,
        "details": details,
    }


def main() -> None:
    bin_path = find_ilvm_bin()
    subprocess.run([bin_path, "--version"], capture_output=True, text=True)
    jc, jv = find_java_tools()
    env = os.environ.copy()
    env["ILVM_CEGAR_JAVAC"] = jc
    env["ILVM_CEGAR_JAVA"] = jv
    env["ILVM_CEGAR_PYTHON"] = sys.executable

    tck = eval_5lang_tck_matrix(bin_path, env)
    perf = bench_step_throughput(bin_path, env)
    tp_py = eval_third_party_tlaplus_python_closure(bin_path, env)
    purity = subprocess.run(
        [bin_path, "fsm-scan", str(REPO_ROOT / "crates/ilvm-core/src"), "--purity-check"],
        capture_output=True,
        text=True,
    )

    py_avg_ms = tck["summary"]["python"]["avg_compile_and_run_ms"]
    # Estimate CI Job 3 marginal wall-clock impact for 47 specs (40 Pillar 4 + 7 Pillar 7) across 4 workers:
    ci_marginal_s = round((47 * py_avg_ms / 1000.0) / 4.0, 2)

    report = {
        "issue": 19,
        "title": "Tier-3 Python Codegen (--emit python), Differential TCK & 5-Language Live Execution Closure",
        "binary": bin_path,
        "before_3a06711": {
            "supported_tier3_langs": ["rust", "ts", "go", "java"],
            "python_tck_passed": 0,
            "python_tck_total": len(FLAGSHIP_SPECS),
        },
        "after_issue19": {
            "supported_tier3_langs": ["rust", "ts", "python", "go", "java"],
            "five_language_tck_matrix": tck,
            "step_throughput_5lang": perf,
            "pillar7_tlaplus_examples_python": tp_py,
            "estimated_ci_job3_marginal_wall_clock_sec": ci_marginal_s,
            "ilvm_core_purity_ok": purity.returncode == 0,
        },
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Wrote {OUT_JSON}\n")
    print("=== 5-LANGUAGE DIFFERENTIAL TCK MATRIX (12 FLAGSHIP SPECS) ===")
    for lg, s in tck["summary"].items():
        print(f"  {lg:7s}: {s['passed']}/{s['total']} ({s['pass_pct']}%) | avg {s['avg_compile_and_run_ms']} ms | total {s['total_compile_and_run_ms']} ms")
    print("\n=== PURE FSM STEP THROUGHPUT (sandbox_migrate_v1) ===")
    for lg, p in perf.items():
        print(f"  {lg:7s}: {p['steps_per_sec']:>12,.1f} steps/s | {p['ns_per_step']:>7.1f} ns/step")
    print(f"\nPillar 7 tlaplus/Examples Python TCK: {tp_py['passed']}/{tp_py['total']} ({tp_py['total_ms']} ms total)")
    print(f"Estimated CI Job 3 marginal wall-clock impact (47 specs / 4 workers): +{ci_marginal_s} s")
    print(f"ilvm-core purity OK: {purity.returncode == 0}")


if __name__ == "__main__":
    main()
