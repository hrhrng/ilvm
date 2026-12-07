use std::fs;
use std::path::PathBuf;
use std::process::Command;

use ilvm_core::checker::CheckConfig;
use ilvm_core::emit::rust::RustEmitOptions;
use ilvm_core::{check_source, emit_rust_fvdd_from_source, mutate_source};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

/// INV-ILVM-24: Pragmatic Control-Plane Self-Hosting CI Gate.
///
/// Proves that:
/// 1. `spec/cegar_verifier.ilvm` passes Multi-shot BFS + Tarjan SCC Liveness with 0 dead checkpoints.
/// 2. `spec/cegar_verifier.ilvm` achieves 100% anti-vacuity mutation score.
/// 3. `crates/ilvm-cli/src/cegar_verifier_v1/` (actively wired into `ilvm-cli --verify-repro`)
///    matches `ilvm build spec/cegar_verifier.ilvm --emit rust --layout fvdd` BYTE-FOR-BYTE (zero drift!).
/// 4. `ilvm fsm-scan crates/ilvm-cli/src/cegar_verifier_v1 --purity-check` passes with 0 violations.
/// 5. `ilvm diff --bidirectional` CLI passes safe v1<->v2 rollback and rejects irreversible v2->v1 rollback.
#[test]
fn test_self_hosted_cegar_verifier_zero_drift_100pct_mutation_and_cli_bidirectional_diff() {
    let root = repo_root();
    let spec_path = root.join("spec/cegar_verifier.ilvm");
    let spec_src = fs::read_to_string(&spec_path).expect("read spec/cegar_verifier.ilvm");

    // 1. Formal Safety + Tarjan SCC Liveness check on self-hosted CEGAR verifier spec
    let (ir, report) = check_source(&spec_src, &CheckConfig::default()).expect("check cegar_verifier");
    assert!(
        report.is_ok(),
        "self-hosted spec/cegar_verifier.ilvm must pass Safety + Liveness: {report:?}"
    );
    assert!(
        report.unreachable_checkpoints(&ir).is_empty(),
        "self-hosted spec must have 0 unreachable checkpoints"
    );

    // 2. 100% Anti-Vacuity Mutation Testing
    let (_, mrep) = mutate_source(&spec_src, &CheckConfig::default()).expect("mutate cegar_verifier");
    assert_eq!(
        mrep.mutation_score_pct(),
        100,
        "self-hosted spec/cegar_verifier.ilvm must kill 100% of mutants: {mrep:?}"
    );
    assert!(mrep.killed >= 3, "expected at least 3 killed mutants");

    // 3. Zero-drift byte-for-byte check against `crates/ilvm-cli/src/cegar_verifier_v1/`
    let (_, generated_files) =
        emit_rust_fvdd_from_source(&spec_src, RustEmitOptions::default()).expect("emit fvdd");
    let checked_in_dir = root.join("crates/ilvm-cli/src/cegar_verifier_v1");
    for (fname, expected_content) in &generated_files {
        let actual_path = checked_in_dir.join(fname);
        let actual_content = fs::read_to_string(&actual_path).unwrap_or_else(|e| {
            panic!(
                "missing self-hosted file `{}`: {e} (regenerate via `ilvm build spec/cegar_verifier.ilvm --emit rust --layout fvdd --out crates/ilvm-cli/src/`)",
                actual_path.display()
            )
        });
        assert_eq!(
            &actual_content,
            expected_content,
            "ZERO-DRIFT VIOLATION: `{}` drifted from `spec/cegar_verifier.ilvm`! Regenerate with `ilvm build spec/cegar_verifier.ilvm --emit rust --layout fvdd --out crates/ilvm-cli/src/`.",
            actual_path.display()
        );
    }

    // 4. Purity check on self-hosted pure core via compiled `ilvm` CLI binary
    let bin = env!("CARGO_BIN_EXE_ilvm");
    let purity = Command::new(bin)
        .args([
            "fsm-scan",
            checked_in_dir.to_str().unwrap(),
            "--purity-check",
        ])
        .output()
        .expect("run ilvm fsm-scan --purity-check");
    assert!(
        purity.status.success(),
        "self-hosted cegar_verifier_v1 must pass --purity-check!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&purity.stdout),
        String::from_utf8_lossy(&purity.stderr)
    );

    // 5. CLI `ilvm diff --bidirectional` pass & fail checks
    let tmp = std::env::temp_dir().join(format!("ilvm_bidir_cli_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();
    let v1_path = tmp.join("v1.ilvm");
    let v2_ok_path = tmp.join("v2_ok.ilvm");
    let v2_bad_path = tmp.join("v2_bad.ilvm");

    fs::write(
        &v1_path,
        r#"
module svc version 1
type P = enum { Idle, Active }
state S { p: P = Idle }
effects { mutating go() -> (); }
invariant INV_1 "trivially checked" { p == Idle || p == Active }
flow f() requires p == Idle {
  @step_a perform go() on { Rejected | Ambiguous => { return Err("e"); } };
  p = Active;
}
"#,
    )
    .unwrap();
    fs::write(
        &v2_ok_path,
        r#"
module svc version 2
type P = enum { Idle, Active }
state S { p: P = Idle }
effects {
  mutating go() -> ();
  readonly check_ok() -> bool;
}
invariant INV_1 "trivially checked" { p == Idle || p == Active }
flow f() requires p == Idle {
  @step_a2 perform go() on { Rejected | Ambiguous => { return Err("e"); } };
  @step_probe let _ok = perform check_ok() on { Rejected | Ambiguous => { return Err("p"); } };
  p = Active;
}
migrate v1 -> v2 { @step_a => @step_a2 }
migrate v2 -> v1 { @step_a2 => @step_a, @step_probe => @step_a }
"#,
    )
    .unwrap();
    fs::write(
        &v2_bad_path,
        r#"
module svc version 2
type P = enum { Idle, Active }
state S { p: P = Idle }
effects {
  mutating go() -> ();
  readonly check_ok() -> bool;
}
invariant INV_1 "trivially checked" { p == Idle || p == Active }
flow f() requires p == Idle {
  @step_a2 perform go() on { Rejected | Ambiguous => { return Err("e"); } };
  @step_probe let _ok = perform check_ok() on { Rejected | Ambiguous => { return Err("p"); } };
  p = Active;
}
migrate v1 -> v2 { @step_a => @step_a2 }
"#,
    )
    .unwrap();

    let ok_out = Command::new(bin)
        .args([
            "diff",
            v1_path.to_str().unwrap(),
            v2_ok_path.to_str().unwrap(),
            "--bidirectional",
        ])
        .output()
        .expect("run ilvm diff --bidirectional ok");
    assert!(
        ok_out.status.success()
            && String::from_utf8_lossy(&ok_out.stdout).contains("OK bidirectional canary upgrade & rollback"),
        "expected OK bidirectional diff!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&ok_out.stdout),
        String::from_utf8_lossy(&ok_out.stderr)
    );

    let bad_out = Command::new(bin)
        .args([
            "diff",
            v1_path.to_str().unwrap(),
            v2_bad_path.to_str().unwrap(),
            "--bidirectional",
        ])
        .output()
        .expect("run ilvm diff --bidirectional bad");
    assert!(
        !bad_out.status.success()
            && String::from_utf8_lossy(&bad_out.stderr).contains("FAIL canary rollback"),
        "expected FAIL canary rollback!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&bad_out.stdout),
        String::from_utf8_lossy(&bad_out.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_cli_validate_and_test_harness_outbox_crash_sim_rust_and_ts() {
    let root = repo_root();
    let bin = env!("CARGO_BIN_EXE_ilvm");
    let tmp = std::env::temp_dir().join(format!("ilvm_harness_cli_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // 1. `ilvm validate` passes on codex_agent_harness.ilvm
    let val_ok = Command::new(bin)
        .args([
            "validate",
            root.join("examples/codex_agent_harness.ilvm").to_str().unwrap(),
        ])
        .output()
        .expect("run ilvm validate ok");
    assert!(
        val_ok.status.success() && String::from_utf8_lossy(&val_ok.stdout).contains("OK validate"),
        "ilvm validate failed!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&val_ok.stdout),
        String::from_utf8_lossy(&val_ok.stderr)
    );

    // 2. `ilvm validate` rejects secret leakage statically (`E_SECRET_LEAK`)
    let leak_spec = tmp.join("leak.ilvm");
    fs::write(
        &leak_spec,
        "module s version 1\nstate S { k: secret<string> = secret(\"x\") }\neffects { readonly p(s: string) -> (); }\nflow f() { @a perform p(k) on { Rejected | Ambiguous => { return Err(\"e\"); } }; }\n",
    )
    .unwrap();
    let val_bad = Command::new(bin)
        .args(["validate", leak_spec.to_str().unwrap()])
        .output()
        .expect("run ilvm validate bad");
    assert!(
        !val_bad.status.success()
            && String::from_utf8_lossy(&val_bad.stderr).contains("E_SECRET_LEAK"),
        "expected E_SECRET_LEAK from ilvm validate!\nstderr:\n{}",
        String::from_utf8_lossy(&val_bad.stderr)
    );

    // 3. `ilvm test-harness --lang rust --run` executes TCK + Outbox Crash-Point Simulator on sandbox_migrate_v1
    let rs_out = tmp.join("rs_sandbox");
    let th_rs = Command::new(bin)
        .args([
            "test-harness",
            root.join("examples/sandbox_migrate_v1.ilvm").to_str().unwrap(),
            "--lang",
            "rust",
            "--out",
            rs_out.to_str().unwrap(),
            "--run",
        ])
        .output()
        .expect("run ilvm test-harness rust");
    assert!(
        th_rs.status.success()
            && String::from_utf8_lossy(&th_rs.stdout).contains("ILVM_TEST_HARNESS_OK"),
        "Rust test-harness failed!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&th_rs.stdout),
        String::from_utf8_lossy(&th_rs.stderr)
    );

    // 4. `ilvm test-harness --lang ts --run` executes TCK + Outbox Crash-Point Simulator on codex_agent_harness
    let ts_out = tmp.join("ts_codex");
    let th_ts = Command::new(bin)
        .args([
            "test-harness",
            root.join("examples/codex_agent_harness.ilvm").to_str().unwrap(),
            "--lang",
            "ts",
            "--out",
            ts_out.to_str().unwrap(),
            "--run",
        ])
        .output()
        .expect("run ilvm test-harness ts");
    assert!(
        th_ts.status.success()
            && String::from_utf8_lossy(&th_ts.stdout).contains("ILVM_TEST_HARNESS_TS_OK"),
        "TS test-harness failed!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&th_ts.stdout),
        String::from_utf8_lossy(&th_ts.stderr)
    );

    // 5. `ilvm test-harness` exports BFS counterexample regression test on buggy spec
    let cex_out = tmp.join("rs_buggy");
    let th_bug = Command::new(bin)
        .args([
            "test-harness",
            root.join("examples/sandbox_migrate_v1_buggy.ilvm").to_str().unwrap(),
            "--lang",
            "rust",
            "--out",
            cex_out.to_str().unwrap(),
        ])
        .output()
        .expect("run ilvm test-harness buggy");
    assert!(th_bug.status.success());
    let exported = fs::read_to_string(cex_out.join("sandbox_migrate_buggy_v1_harness.rs"))
        .expect("read exported buggy harness");
    assert!(
        exported.contains("regression_bfs_counterexample_inv_s1"),
        "buggy spec harness must export regression_bfs_counterexample_inv_s1!"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_v031_cegar_pkg_discovery_inconclusive_livelock_precision_and_targeted_concurrency() {
    let bin = env!("CARGO_BIN_EXE_ilvm");
    let tmp = std::env::temp_dir().join(format!(
        "ilvm_v031_hardening_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // 1a. Multi-file Python package with relative import (`from ._helper import ...`)
    //     Verifies `--verify-repro` auto-discovers package root & imports natively!
    let pkg_root = tmp.join("py_pkg_ok");
    let pkg_dir = pkg_root.join("mypkg");
    fs::create_dir_all(&pkg_dir).unwrap();
    fs::write(pkg_dir.join("__init__.py"), "").unwrap();
    fs::write(
        pkg_dir.join("_helper.py"),
        "def make_handle():\n    return object()\n",
    )
    .unwrap();
    let sut_py = pkg_dir.join("client.py");
    fs::write(
        &sut_py,
        r#"from ._helper import make_handle

class PkgClient:
    def __init__(self):
        self.closed = False
        self.handle = None

    def open(self):
        if self.closed:
            return
        self.handle = make_handle()

    def close(self):
        self.closed = True
"#,
    )
    .unwrap();
    let cegar_pkg_ok = Command::new(bin)
        .args([
            "fsm-check",
            sut_py.to_str().unwrap(),
            "--type",
            "PkgClient",
            "--verify-repro",
        ])
        .output()
        .expect("run --verify-repro on multi-file python package");
    let pkg_out = String::from_utf8_lossy(&cegar_pkg_ok.stdout);
    assert!(
        !cegar_pkg_ok.status.success() && pkg_out.contains("CEGAR-CONFIRMED ON REAL CODE"),
        "expected package-relative import Python CEGAR to confirm bug!\nstdout:\n{pkg_out}\nstderr:\n{}",
        String::from_utf8_lossy(&cegar_pkg_ok.stderr)
    );

    // 1b. Missing third-party dependency -> explicit Fail-Closed `[CEGAR-INCONCLUSIVE: ...]`
    let missing_dep_py = tmp.join("missing_dep.py");
    fs::write(
        &missing_dep_py,
        r#"import nonexistent_ilvm_dep_xyz_999

class DepClient:
    def __init__(self):
        self.closed = False
        self.handle = None

    def open(self):
        self.handle = object()

    def close(self):
        self.closed = True
"#,
    )
    .unwrap();
    let cegar_inc = Command::new(bin)
        .args([
            "fsm-check",
            missing_dep_py.to_str().unwrap(),
            "--type",
            "DepClient",
            "--verify-repro",
        ])
        .output()
        .expect("run --verify-repro on missing dep python");
    let inc_out = String::from_utf8_lossy(&cegar_inc.stdout);
    assert!(
        !cegar_inc.status.success()
            && inc_out.contains("[CEGAR-INCONCLUSIVE]")
            && inc_out.contains("nonexistent_ilvm_dep_xyz_999"),
        "expected Fail-Closed explicit [CEGAR-INCONCLUSIVE] diagnostic!\nstdout:\n{inc_out}\nstderr:\n{}",
        String::from_utf8_lossy(&cegar_inc.stderr)
    );

    // 2. `LIVELOCK_TRAP` structural precision:
    //    Healthy long-lived async server with no teardown (`S -> @io -> S`) must NOT false-alarm `LIVELOCK_TRAP`.
    let steady_server_py = tmp.join("steady_server.py");
    fs::write(
        &steady_server_py,
        r#"import asyncio

class SteadyServer:
    def __init__(self):
        self.started = False
        self.ready = False

    async def handle(self, flag: bool):
        self.started = True
        await asyncio.sleep(0)
        self.ready = flag
"#,
    )
    .unwrap();
    let steady_out = Command::new(bin)
        .args([
            "fsm-check",
            steady_server_py.to_str().unwrap(),
            "--type",
            "SteadyServer",
        ])
        .output()
        .expect("run fsm-check on steady server");
    let steady_stdout = String::from_utf8_lossy(&steady_out.stdout);
    assert!(
        !steady_stdout.contains("LIVELOCK_TRAP"),
        "steady long-lived server with no teardown must not false-alarm LIVELOCK_TRAP!\nstdout:\n{steady_stdout}"
    );

    // 3. Targeted `--concurrency 2` + non-shadowed concurrent post-await race:
    //    Class has BOTH a sequential post-close resurrection AND a distinct post-`.await` concurrent race
    //    plus unrelated noise flags/methods (pruned by sound conflict POR).
    let dual_race_py = tmp.join("dual_race.py");
    fs::write(
        &dual_race_py,
        r#"import asyncio

class DualRaceTransport:
    def __init__(self):
        self.closed = False
        self.stream = None
        self.metrics_a = False
        self.metrics_b = False

    def touch_metrics(self, flag: bool):
        self.metrics_a = flag
        self.metrics_b = not flag

    async def connect(self):
        await asyncio.sleep(0)
        self.stream = object()

    def close(self):
        self.closed = True
        self.stream = None
"#,
    )
    .unwrap();
    let k1 = Command::new(bin)
        .args([
            "fsm-check",
            dual_race_py.to_str().unwrap(),
            "--type",
            "DualRaceTransport",
            "--concurrency",
            "1",
        ])
        .output()
        .expect("run k=1 on DualRaceTransport");
    let k1_out = String::from_utf8_lossy(&k1.stdout);
    assert!(
        k1_out.contains("TERMINAL_RESURRECTION") && !k1_out.contains("CONCURRENT_"),
        "expected sequential TERMINAL_RESURRECTION at k=1!\nstdout:\n{k1_out}"
    );

    let k2 = Command::new(bin)
        .args([
            "fsm-check",
            dual_race_py.to_str().unwrap(),
            "--type",
            "DualRaceTransport",
            "--concurrency",
            "2",
        ])
        .output()
        .expect("run k=2 on DualRaceTransport");
    let k2_out = String::from_utf8_lossy(&k2.stdout);
    assert!(
        k2_out.contains("CONCURRENT_TERMINAL_RESURRECTION")
            || k2_out.contains("INV_TEARDOWN_CLEAN"),
        "expected k=2 targeted race probe to surface distinct concurrent post-await race!\nstdout:\n{k2_out}"
    );

    let _ = fs::remove_dir_all(&tmp);
}
