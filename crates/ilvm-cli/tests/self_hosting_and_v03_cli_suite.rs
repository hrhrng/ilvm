use std::fs;
use std::path::PathBuf;
use std::process::Command;

use ilvm_core::checker::CheckConfig;
use ilvm_core::emit::rust::RustEmitOptions;
use ilvm_core::ledger_ilvm::{
    check_ledger_markdown_drift, parse_and_validate_ledger, verify_compiled_ledger_paths,
};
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
        let actual_content = fs::read_to_string(&actual_path)
            .unwrap_or_else(|e| {
                panic!(
                    "missing self-hosted file `{}`: {e} (regenerate via `ilvm build spec/cegar_verifier.ilvm --emit rust --layout fvdd --out crates/ilvm-cli/src/`)",
                    actual_path.display()
                )
            })
            .replace("\r\n", "\n");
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

    // 4. Two-stage `--audit` architecture ("Heuristic Locator -> Strict Formal Judge"):
    //    4a. Clean Rust async poll struct (1 Option + proper close guard):
    //        default `fsm-check` skips it; `--audit` locates it AND formal BFS proves it CLEAN (exit 0)!
    let clean_poll_rs = tmp.join("clean_poll_driver.rs");
    fs::write(
        &clean_poll_rs,
        r#"
pub struct InnerTask(u32);
pub struct CleanPollDriver {
    pending: Option<InnerTask>,
}
impl CleanPollDriver {
    pub fn new() -> Self { Self { pending: None } }
    pub fn poll(&mut self) {
        if self.pending.is_none() {
            self.pending = Some(InnerTask(1));
        } else {
            let _ = self.pending.take();
        }
    }
}
"#,
    )
    .unwrap();
    let audit_clean = Command::new(bin)
        .args([
            "fsm-check",
            clean_poll_rs.to_str().unwrap(),
            "--audit",
            "--format",
            "json",
        ])
        .output()
        .expect("run --audit on CleanPollDriver");
    let audit_clean_out = String::from_utf8_lossy(&audit_clean.stdout);
    assert!(
        audit_clean.status.success()
            && audit_clean_out.contains("\"types_checked\": 1")
            && audit_clean_out.contains("\"blocking_violations\": false"),
        "expected --audit to locate CleanPollDriver and formal BFS to prove it CLEAN (0 FP)!\nstdout:\n{audit_clean_out}"
    );

    //    4b. Buggy TS reactive Subject class (`BehaviorSubject` + leaked `WeakMap` on `close()`):
    //        default `fsm-check` skips it; `--audit` locates it AND formal BFS proves `INV_TEARDOWN_CLEAN`!
    let buggy_reactive_ts = tmp.join("buggy_reactive_worker.ts");
    fs::write(
        &buggy_reactive_ts,
        r#"
export class BuggyReactiveWorker {
  private readonly stateSubject = new BehaviorSubject("INIT");
  private readonly activeTasks = new WeakMap();

  start(k: object, v: object): void {
    this.stateSubject.next("RUNNING");
    this.activeTasks.set(k, v);
  }

  close(): void {
    this.stateSubject.complete();
  }
}
"#,
    )
    .unwrap();
    let def_reactive = Command::new(bin)
        .args([
            "fsm-check",
            buggy_reactive_ts.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .expect("run default fsm-check on BuggyReactiveWorker");
    assert!(
        String::from_utf8_lossy(&def_reactive.stdout).contains("\"types_checked\": 0"),
        "default mode should remain strict and skip reactive-subject heuristic"
    );
    let aud_reactive = Command::new(bin)
        .args([
            "fsm-check",
            buggy_reactive_ts.to_str().unwrap(),
            "--audit",
            "--format",
            "json",
        ])
        .output()
        .expect("run --audit fsm-check on BuggyReactiveWorker");
    let aud_reactive_out = String::from_utf8_lossy(&aud_reactive.stdout);
    assert!(
        !aud_reactive.status.success()
            && aud_reactive_out.contains("\"types_checked\": 1")
            && aud_reactive_out.contains("INV_TEARDOWN_CLEAN"),
        "expected --audit locator + formal BFS judge to catch BuggyReactiveWorker teardown leak!\nstdout:\n{aud_reactive_out}"
    );

    //    4c. Rust `impl Drop` ownership soundness: safe Rust cannot call methods after `Drop::drop`!
    //        A clean `Drop` struct must pass with 0 `TERMINAL_RESURRECTION` false alarms.
    let rust_drop_ok = tmp.join("rust_drop_clean.rs");
    fs::write(
        &rust_drop_ok,
        r#"
pub struct Handle(u32);
pub struct CleanDropOwner {
    handle: Option<Handle>,
}
impl CleanDropOwner {
    pub fn new() -> Self { Self { handle: None } }
    pub fn acquire(&mut self) { self.handle = Some(Handle(1)); }
}
impl Drop for CleanDropOwner {
    fn drop(&mut self) { let _ = self.handle.take(); }
}
"#,
    )
    .unwrap();
    let drop_out = Command::new(bin)
        .args([
            "fsm-check",
            rust_drop_ok.to_str().unwrap(),
            "--type",
            "CleanDropOwner",
            "--audit",
        ])
        .output()
        .expect("run fsm-check on CleanDropOwner");
    let drop_stdout = String::from_utf8_lossy(&drop_out.stdout);
    assert!(
        drop_out.status.success() && !drop_stdout.contains("TERMINAL_RESURRECTION"),
        "Rust Drop::drop must not produce impossible use-after-drop TERMINAL_RESURRECTION!\nstdout:\n{drop_stdout}"
    );

    //    4d. Reusable container `clear()` without a terminal latch must not trigger `TERMINAL_RESURRECTION`.
    let reusable_q = tmp.join("reusable_queue.rs");
    fs::write(
        &reusable_q,
        r#"
use std::collections::VecDeque;
pub struct ReusableQueue {
    items: VecDeque<u32>,
    backup: VecDeque<u32>,
}
impl ReusableQueue {
    pub fn new() -> Self { Self { items: VecDeque::new(), backup: VecDeque::new() } }
    pub fn push(&mut self, v: u32) { self.items.push_back(v); self.backup.push_back(v); }
    pub fn clear(&mut self) { self.items.clear(); self.backup.clear(); }
}
"#,
    )
    .unwrap();
    let rq_out = Command::new(bin)
        .args([
            "fsm-check",
            reusable_q.to_str().unwrap(),
            "--type",
            "ReusableQueue",
            "--audit",
        ])
        .output()
        .expect("run fsm-check on ReusableQueue");
    let rq_stdout = String::from_utf8_lossy(&rq_out.stdout);
    assert!(
        rq_out.status.success() && !rq_stdout.contains("TERMINAL_RESURRECTION"),
        "reusable clear() without closed latch must not trigger TERMINAL_RESURRECTION!\nstdout:\n{rq_stdout}"
    );

    //    4e. Rust interior-mutability `if let Some(x) = self.inner.borrow_mut().take()` in `Drop`
    //        must be recognized as clearing `inner` cleanly (0 false `INV_TEARDOWN_CLEAN`).
    let refcell_drop = tmp.join("refcell_drop.rs");
    fs::write(
        &refcell_drop,
        r#"
use std::cell::RefCell;
pub struct Handle(u32);
pub struct RefCellTakeDropOwner {
    inner: RefCell<Option<Handle>>,
}
impl RefCellTakeDropOwner {
    pub fn new() -> Self { Self { inner: RefCell::new(Some(Handle(1))) } }
}
impl Drop for RefCellTakeDropOwner {
    fn drop(&mut self) {
        if let Some(_h) = self.inner.borrow_mut().take() {}
    }
}
"#,
    )
    .unwrap();
    let rcd_out = Command::new(bin)
        .args([
            "fsm-check",
            refcell_drop.to_str().unwrap(),
            "--type",
            "RefCellTakeDropOwner",
            "--audit",
        ])
        .output()
        .expect("run fsm-check on RefCellTakeDropOwner");
    let rcd_stdout = String::from_utf8_lossy(&rcd_out.stdout);
    assert!(
        rcd_out.status.success() && !rcd_stdout.contains("INV_TEARDOWN_CLEAN"),
        "Rust `if let Some(_) = self.inner.borrow_mut().take()` in Drop must clear inner cleanly!\nstdout:\n{rcd_stdout}"
    );

    //    4f. Pure-RAII Rust `Drop::drop` (only asserting/logging; compiler drops owned fields)
    //        must NOT false-alarm `INV_TEARDOWN_CLEAN`, while an explicit asymmetric `Drop` still does.
    let raii_drop = tmp.join("raii_drop.rs");
    fs::write(
        &raii_drop,
        r#"
pub struct Sleep(u32);
pub struct RaiiAssertDropOwner {
    sleep: Option<Sleep>,
    count: usize,
}
impl RaiiAssertDropOwner {
    pub fn new() -> Self { Self { sleep: None, count: 0 } }
    pub fn arm(&mut self) { self.sleep = Some(Sleep(1)); }
}
impl Drop for RaiiAssertDropOwner {
    fn drop(&mut self) {
        assert_eq!(self.count, 0);
    }
}
"#,
    )
    .unwrap();
    let raii_out = Command::new(bin)
        .args([
            "fsm-check",
            raii_drop.to_str().unwrap(),
            "--type",
            "RaiiAssertDropOwner",
            "--audit",
        ])
        .output()
        .expect("run fsm-check on RaiiAssertDropOwner");
    let raii_stdout = String::from_utf8_lossy(&raii_out.stdout);
    assert!(
        raii_out.status.success() && !raii_stdout.contains("INV_TEARDOWN_CLEAN"),
        "Pure-RAII Rust Drop::drop must not false-alarm INV_TEARDOWN_CLEAN!\nstdout:\n{raii_stdout}"
    );

    //    4g. 1-field self-loop extraction boundary (`permit = None` only) where flows CAN fire
    //        from Init must NOT emit spurious `DEADLOCK_S0`.
    let one_field = tmp.join("one_field_self_loop.rs");
    fs::write(
        &one_field,
        r#"
pub struct Permit(u32);
pub struct OneFieldSelfLoopDriver {
    permit: Option<Permit>,
}
impl OneFieldSelfLoopDriver {
    pub fn new() -> Self { Self { permit: None } }
    pub fn call(&mut self) { self.permit = None; }
}
"#,
    )
    .unwrap();
    let of_out = Command::new(bin)
        .args([
            "fsm-check",
            one_field.to_str().unwrap(),
            "--type",
            "OneFieldSelfLoopDriver",
            "--audit",
        ])
        .output()
        .expect("run fsm-check on OneFieldSelfLoopDriver");
    let of_stdout = String::from_utf8_lossy(&of_out.stdout);
    assert!(
        of_out.status.success() && !of_stdout.contains("DEADLOCK"),
        "1-field self-loop extraction boundary with fireable flows must not emit DEADLOCK_S0!\nstdout:\n{of_stdout}"
    );

    //    4h. Multi-field pure-monotonic occupancy (`VecDeque` push/pop_front without bulk `.clear()`)
    //        must NOT emit spurious `DEADLOCK`, while a wedged clearable queue (`.clear()` blocked
    //        by a guard) MUST still report `DEADLOCK`!
    let mono_q = tmp.join("monotonic_queues.rs");
    fs::write(
        &mono_q,
        r#"
use std::collections::VecDeque;
pub struct MonotonicOccupancyQueues {
    dial_queue: VecDeque<u32>,
    events_out: VecDeque<u32>,
}
impl MonotonicOccupancyQueues {
    pub fn new() -> Self { Self { dial_queue: VecDeque::new(), events_out: VecDeque::new() } }
    pub fn send_request(&mut self, v: u32) { self.dial_queue.push_back(v); }
    pub fn on_event(&mut self, v: u32) { self.events_out.push_back(v); }
    pub fn poll_next(&mut self) -> Option<u32> { self.dial_queue.pop_front().or_else(|| self.events_out.pop_front()) }
}
"#,
    )
    .unwrap();
    let mq_out = Command::new(bin)
        .args([
            "fsm-check",
            mono_q.to_str().unwrap(),
            "--type",
            "MonotonicOccupancyQueues",
            "--audit",
        ])
        .output()
        .expect("run fsm-check on MonotonicOccupancyQueues");
    let mq_stdout = String::from_utf8_lossy(&mq_out.stdout);
    assert!(
        mq_out.status.success() && !mq_stdout.contains("DEADLOCK"),
        "Pure-monotonic *_nonempty occupancy abstraction without bulk clear must not emit DEADLOCK!\nstdout:\n{mq_stdout}"
    );

    let wedged_q = tmp.join("wedged_clearable_queue.rs");
    fs::write(
        &wedged_q,
        r#"
use std::collections::VecDeque;
pub struct WedgedClearableQueue {
    locked: bool,
    items: VecDeque<u32>,
}
impl WedgedClearableQueue {
    pub fn new() -> Self { Self { locked: false, items: VecDeque::new() } }
    pub fn enqueue(&mut self, v: u32) { self.items.push_back(v); }
    pub fn lock_forever(&mut self) { self.locked = true; }
    pub fn reset(&mut self) {
        if !self.locked {
            self.items.clear();
        }
    }
}
"#,
    )
    .unwrap();
    let wq_out = Command::new(bin)
        .args([
            "fsm-check",
            wedged_q.to_str().unwrap(),
            "--type",
            "WedgedClearableQueue",
            "--audit",
        ])
        .output()
        .expect("run fsm-check on WedgedClearableQueue");
    let wq_stdout = String::from_utf8_lossy(&wq_out.stdout);
    assert!(
        !wq_out.status.success() && wq_stdout.contains("DEADLOCK"),
        "Wedged clearable queue where .clear() is blocked by locked=true must still report DEADLOCK!\nstdout:\n{wq_stdout}"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_v032_lightweight_invariants_and_diff_base_ci_gate() {
    let bin = env!("CARGO_BIN_EXE_ilvm");
    let tmp = std::env::temp_dir().join(format!(
        "ilvm_v032_inv_diff_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // ------------------------------------------------------------------
    // 1. `@ilvm-invariant` annotations across Rust, TypeScript, and Python
    //    + Tier 2 -> Tier 3 `fsm-extract` carry-over
    // ------------------------------------------------------------------
    let rust_inv_buggy = tmp.join("payment_buggy.rs");
    fs::write(
        &rust_inv_buggy,
        r#"
/// @ilvm-invariant INV_NO_DOUBLE_FINAL "Settled and cancelled must be mutually exclusive": !(settled && cancelled)
pub struct PaymentGate {
    settled: bool,
    cancelled: bool,
}
impl PaymentGate {
    pub fn new() -> Self { Self { settled: false, cancelled: false } }
    pub fn settle(&mut self) { self.settled = true; }
    pub fn cancel(&mut self) { self.cancelled = true; }
}
"#,
    )
    .unwrap();
    let out_rb = Command::new(bin)
        .args([
            "fsm-check",
            rust_inv_buggy.to_str().unwrap(),
            "--type",
            "PaymentGate",
        ])
        .output()
        .expect("run fsm-check on Rust @ilvm-invariant buggy");
    let rb_stdout = String::from_utf8_lossy(&out_rb.stdout);
    assert!(
        !out_rb.status.success()
            && rb_stdout.contains("INV_NO_DOUBLE_FINAL")
            && rb_stdout.contains("EXACT"),
        "expected @ilvm-invariant INV_NO_DOUBLE_FINAL EXACT counterexample!\nstdout:\n{rb_stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&out_rb.stderr)
    );

    let ext_rb = Command::new(bin)
        .args([
            "fsm-extract",
            rust_inv_buggy.to_str().unwrap(),
            "--type",
            "PaymentGate",
        ])
        .output()
        .expect("run fsm-extract on PaymentGate");
    let ext_rb_out = String::from_utf8_lossy(&ext_rb.stdout);
    assert!(
        ext_rb.status.success() && ext_rb_out.contains("invariant INV_NO_DOUBLE_FINAL"),
        "expected fsm-extract to preserve @ilvm-invariant into generated .ilvm!\nstdout:\n{ext_rb_out}"
    );

    let rust_inv_fixed = tmp.join("payment_fixed.rs");
    fs::write(
        &rust_inv_fixed,
        r#"
/// @ilvm-invariant INV_NO_DOUBLE_FINAL "Settled and cancelled must be mutually exclusive": !(settled && cancelled)
pub struct PaymentGate {
    settled: bool,
    cancelled: bool,
}
impl PaymentGate {
    pub fn new() -> Self { Self { settled: false, cancelled: false } }
    pub fn settle(&mut self) {
        if self.cancelled { return; }
        self.settled = true;
    }
    pub fn cancel(&mut self) {
        if self.settled { return; }
        self.cancelled = true;
    }
}
"#,
    )
    .unwrap();
    let out_rf = Command::new(bin)
        .args([
            "fsm-check",
            rust_inv_fixed.to_str().unwrap(),
            "--type",
            "PaymentGate",
        ])
        .output()
        .expect("run fsm-check on Rust @ilvm-invariant fixed");
    assert!(
        out_rf.status.success(),
        "fixed PaymentGate should pass @ilvm-invariant!\nstdout:\n{}",
        String::from_utf8_lossy(&out_rf.stdout)
    );

    // TypeScript annotation with source field names (`this.closed => !this.timer`)
    let ts_inv = tmp.join("agent_session.ts");
    fs::write(
        &ts_inv,
        r#"
// @ilvm-invariant INV_TS_TIMER: this.closed => !this.timer
export class AgentSession {
  closed: boolean = false;
  timer: any = null;

  arm(): void {
    this.timer = setTimeout(() => {}, 10);
  }
  stop(): void {
    this.closed = true;
  }
}
"#,
    )
    .unwrap();
    let out_ts = Command::new(bin)
        .args(["fsm-check", ts_inv.to_str().unwrap(), "--type", "AgentSession"])
        .output()
        .expect("run fsm-check on TS @ilvm-invariant");
    let ts_stdout = String::from_utf8_lossy(&out_ts.stdout);
    assert!(
        !out_ts.status.success() && ts_stdout.contains("INV_TS_TIMER"),
        "expected TS @ilvm-invariant INV_TS_TIMER violation!\nstdout:\n{ts_stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&out_ts.stderr)
    );

    // Python annotation with Pythonic `not` / `and` + leading `_` field names
    let py_inv = tmp.join("stream_pool.py");
    fs::write(
        &py_inv,
        r#"
# @ilvm-invariant INV_PY_POOL: not (self._closed and self._tasks)
class StreamPool:
    def __init__(self):
        self._closed = False
        self._tasks = []

    def add(self, t):
        self._tasks.append(t)

    def mark_closed(self):
        self._closed = True
"#,
    )
    .unwrap();
    let out_py = Command::new(bin)
        .args(["fsm-check", py_inv.to_str().unwrap(), "--type", "StreamPool"])
        .output()
        .expect("run fsm-check on Python @ilvm-invariant");
    let py_stdout = String::from_utf8_lossy(&out_py.stdout);
    assert!(
        !out_py.status.success() && py_stdout.contains("INV_PY_POOL"),
        "expected Python @ilvm-invariant INV_PY_POOL violation!\nstdout:\n{py_stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&out_py.stderr)
    );

    // ------------------------------------------------------------------
    // 2. Sound Auto-Mined Relational `debug_assert!` + 0 FP on 1-field precondition
    // ------------------------------------------------------------------
    let assert_buggy = tmp.join("lease_buggy.rs");
    fs::write(
        &assert_buggy,
        r#"
pub struct Lease(u32);
pub struct LeaseWorker {
    closed: bool,
    lease: Option<Lease>,
}
impl LeaseWorker {
    pub fn new() -> Self { Self { closed: false, lease: None } }
    pub fn acquire(&mut self) {
        // Local 1-field precondition — must NOT become a bogus global `!closed` invariant!
        assert!(!self.closed);
        self.lease = Some(Lease(1));
    }
    pub fn mark_done(&mut self) {
        self.closed = true;
    }
    pub fn check_state(&self) {
        if self.closed {
            debug_assert!(self.lease.is_none());
        }
    }
}
"#,
    )
    .unwrap();
    let out_ab = Command::new(bin)
        .args([
            "fsm-check",
            assert_buggy.to_str().unwrap(),
            "--type",
            "LeaseWorker",
        ])
        .output()
        .expect("run fsm-check on auto-mined debug_assert! buggy");
    let ab_stdout = String::from_utf8_lossy(&out_ab.stdout);
    assert!(
        !out_ab.status.success() && ab_stdout.contains("INV_ASSERT_1"),
        "expected auto-mined relational debug_assert! INV_ASSERT_1 violation!\nstdout:\n{ab_stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&out_ab.stderr)
    );

    let assert_clean = tmp.join("lease_clean.rs");
    fs::write(
        &assert_clean,
        r#"
pub struct Lease(u32);
pub struct LeaseWorker {
    closed: bool,
    lease: Option<Lease>,
}
impl LeaseWorker {
    pub fn new() -> Self { Self { closed: false, lease: None } }
    pub fn acquire(&mut self) {
        assert!(!self.closed);
        if self.closed { return; }
        self.lease = Some(Lease(1));
    }
    pub fn mark_done(&mut self) {
        self.closed = true;
        self.lease = None;
    }
    pub fn check_state(&self) {
        if self.closed {
            debug_assert!(self.lease.is_none());
        }
    }
}
"#,
    )
    .unwrap();
    let out_ac = Command::new(bin)
        .args([
            "fsm-check",
            assert_clean.to_str().unwrap(),
            "--type",
            "LeaseWorker",
        ])
        .output()
        .expect("run fsm-check on auto-mined debug_assert! clean");
    assert!(
        out_ac.status.success(),
        "clean LeaseWorker must pass (0 FP on 1-field precondition assert!(!self.closed))!\nstdout:\n{}",
        String::from_utf8_lossy(&out_ac.stdout)
    );

    // ------------------------------------------------------------------
    // 3. CLI `--invariant <expr>` injection + Fail-Closed unknown-field diagnostic
    // ------------------------------------------------------------------
    let bare_worker = tmp.join("bare_worker.rs");
    fs::write(
        &bare_worker,
        r#"
pub struct Lease(u32);
pub struct BareWorker {
    closed: bool,
    lease: Option<Lease>,
}
impl BareWorker {
    pub fn new() -> Self { Self { closed: false, lease: None } }
    pub fn acquire(&mut self) { self.lease = Some(Lease(1)); }
    pub fn seal(&mut self) { self.closed = true; }
}
"#,
    )
    .unwrap();
    let out_cli_inv = Command::new(bin)
        .args([
            "fsm-check",
            bare_worker.to_str().unwrap(),
            "--type",
            "BareWorker",
            "--invariant",
            "INV_SEALED_CLEAN: closed => !lease",
        ])
        .output()
        .expect("run fsm-check with --invariant");
    let cli_inv_out = String::from_utf8_lossy(&out_cli_inv.stdout);
    assert!(
        !out_cli_inv.status.success() && cli_inv_out.contains("INV_SEALED_CLEAN"),
        "expected CLI --invariant INV_SEALED_CLEAN violation!\nstdout:\n{cli_inv_out}\nstderr:\n{}",
        String::from_utf8_lossy(&out_cli_inv.stderr)
    );

    let out_cli_bad = Command::new(bin)
        .args([
            "fsm-check",
            bare_worker.to_str().unwrap(),
            "--type",
            "BareWorker",
            "--invariant",
            "closed => !typo_field",
        ])
        .output()
        .expect("run fsm-check with invalid --invariant");
    let cli_bad_err = String::from_utf8_lossy(&out_cli_bad.stderr);
    assert!(
        !out_cli_bad.status.success()
            && cli_bad_err.contains("unknown identifier `typo_field`")
            && cli_bad_err.contains("available fields:"),
        "invalid --invariant must fail closed with available fields hint!\nstderr:\n{cli_bad_err}"
    );

    // ------------------------------------------------------------------
    // 4. Incremental CI Diff Gate (`--diff-base <path>` AND real git `--diff-base HEAD`)
    // ------------------------------------------------------------------
    // 4a. File-path diff: pre-existing debt in both base and head -> DIFF-PASS (exit 0)
    let diff_base_f = tmp.join("brownfield_base.rs");
    let diff_head_same = tmp.join("brownfield_head_same.rs");
    let brownfield_src = r#"
pub struct Sock(u32);
pub struct LegacyConn {
    closed: bool,
    sock: Option<Sock>,
    extra: bool,
}
impl LegacyConn {
    pub fn new() -> Self { Self { closed: false, sock: None, extra: false } }
    pub fn open(&mut self) { self.sock = Some(Sock(1)); }
    pub fn close(&mut self) { self.closed = true; }
    pub fn ping(&mut self) { self.extra = true; }
}
"#;
    fs::write(&diff_base_f, brownfield_src).unwrap();
    fs::write(
        &diff_head_same,
        brownfield_src.replace("self.extra = true;", "self.extra = false;"),
    )
    .unwrap();
    let out_diff_pass = Command::new(bin)
        .args([
            "fsm-check",
            diff_head_same.to_str().unwrap(),
            "--type",
            "LegacyConn",
            "--diff-base",
            diff_base_f.to_str().unwrap(),
        ])
        .output()
        .expect("run --diff-base on brownfield unchanged debt");
    let dp_stdout = String::from_utf8_lossy(&out_diff_pass.stdout);
    assert!(
        out_diff_pass.status.success()
            && dp_stdout.contains("[DIFF-PASS]")
            && dp_stdout.contains("PRE-EXISTING"),
        "brownfield pre-existing debt with 0 new regressions must exit 0 [DIFF-PASS]!\nstdout:\n{dp_stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&out_diff_pass.stderr)
    );

    // 4b. Real Git repository `--diff-base HEAD`:
    //     - Commit clean PaymentGate -> introduce regression -> DIFF-REGRESSION (exit != 0, JSON)
    //     - Commit buggy PaymentGate -> fix in working tree -> DIFF-FIXED (exit 0)
    let repo_dir = tmp.join("git_diff_repo");
    fs::create_dir_all(&repo_dir).unwrap();
    let run_git = |args: &[&str]| {
        let st = Command::new("git")
            .current_dir(&repo_dir)
            .args(args)
            .status()
            .expect("invoke git");
        assert!(st.success(), "git {args:?} failed");
    };
    run_git(&["init", "-q"]);
    run_git(&["config", "user.email", "ilvm-test@example.com"]);
    run_git(&["config", "user.name", "ILVM Test"]);
    fs::copy(&rust_inv_fixed, repo_dir.join("payment.rs")).unwrap();
    run_git(&["add", "payment.rs"]);
    run_git(&["commit", "-q", "-m", "clean baseline"]);

    // Introduce regression in working tree vs HEAD
    fs::copy(&rust_inv_buggy, repo_dir.join("payment.rs")).unwrap();
    let out_git_reg = Command::new(bin)
        .args([
            "fsm-check",
            repo_dir.to_str().unwrap(),
            "--diff-base",
            "HEAD",
            "--format",
            "json",
        ])
        .output()
        .expect("run --diff-base HEAD on regression");
    let gr_stdout = String::from_utf8_lossy(&out_git_reg.stdout);
    assert!(
        !out_git_reg.status.success()
            && gr_stdout.contains("\"diff_mode\": true")
            && gr_stdout.contains("\"blocking_regressions\": true")
            && gr_stdout.contains("\"new_count\": 1")
            && gr_stdout.contains("INV_NO_DOUBLE_FINAL"),
        "git --diff-base HEAD must block newly introduced regression!\nstdout:\n{gr_stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&out_git_reg.stderr)
    );

    // Commit buggy state, then apply fix in working tree -> DIFF-FIXED (exit 0)
    run_git(&["add", "payment.rs"]);
    run_git(&["commit", "-q", "-m", "buggy state"]);
    fs::copy(&rust_inv_fixed, repo_dir.join("payment.rs")).unwrap();
    let out_git_fix = Command::new(bin)
        .args([
            "fsm-check",
            repo_dir.to_str().unwrap(),
            "--diff-base",
            "HEAD",
        ])
        .output()
        .expect("run --diff-base HEAD on fix");
    let gf_stdout = String::from_utf8_lossy(&out_git_fix.stdout);
    assert!(
        out_git_fix.status.success()
            && gf_stdout.contains("[DIFF-FIXED]")
            && gf_stdout.contains("[FIXED |")
            && gf_stdout.contains("INV_NO_DOUBLE_FINAL"),
        "git --diff-base HEAD must report [DIFF-FIXED] and exit 0 when violation is resolved!\nstdout:\n{gf_stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&out_git_fix.stderr)
    );

    // ------------------------------------------------------------------
    // 5. TS visibility/getter/helper-inlining & Python @property/assert-guard/idempotent teardown
    // ------------------------------------------------------------------
    // 5a. TS `#private` cleanup helper inlined into `public close()` + `get closed()` guard -> CLEAN
    let ts_clean_hub = tmp.join("ts_clean_hub.ts");
    fs::write(
        &ts_clean_hub,
        r#"
export class CleanEventHub {
  #closed: boolean = false;
  #pending = new Set<string>();

  get closed(): boolean {
    return this.#closed;
  }

  public enqueue(ev: string): void {
    if (this.closed) return;
    this.#record(ev);
  }

  #record(ev: string): void {
    this.#pending.add(ev);
  }

  #clearPending(): void {
    this.#pending.clear();
  }

  public close(): void {
    if (!this.closed) {
      this.#closed = true;
      this.#clearPending();
    }
  }
}
"#,
    )
    .unwrap();
    let out_ts_clean = Command::new(bin)
        .args([
            "fsm-check",
            ts_clean_hub.to_str().unwrap(),
            "--type",
            "CleanEventHub",
            "--audit",
        ])
        .output()
        .expect("run fsm-check on TS CleanEventHub");
    assert!(
        out_ts_clean.status.success(),
        "TS CleanEventHub with #private helper inlining & get closed() must pass CLEAN!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_ts_clean.stdout),
        String::from_utf8_lossy(&out_ts_clean.stderr)
    );

    // 5b. Python `@property closed` + guarded idempotent `close()` + `self._release()` helper -> CLEAN
    let py_clean_sess = tmp.join("py_clean_session.py");
    fs::write(
        &py_clean_sess,
        r#"
class CleanPySession:
    def __init__(self):
        self._connector = object()

    @property
    def closed(self) -> bool:
        return self._connector is None

    def _release(self) -> None:
        self._connector = None

    async def close(self) -> None:
        if not self.closed:
            self._release()
"#,
    )
    .unwrap();
    let out_py_clean = Command::new(bin)
        .args([
            "fsm-check",
            py_clean_sess.to_str().unwrap(),
            "--type",
            "CleanPySession",
            "--audit",
        ])
        .output()
        .expect("run fsm-check on Python CleanPySession");
    assert!(
        out_py_clean.status.success(),
        "Python CleanPySession with @property + guarded idempotent close + _release() must pass CLEAN!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_py_clean.stdout),
        String::from_utf8_lossy(&out_py_clean.stderr)
    );

    // 5c. Python `assert self._resp is not None` precondition guard prevents bogus Init -> __aexit__!
    let py_cm_assert = tmp.join("py_cm_assert.py");
    fs::write(
        &py_cm_assert,
        r#"
class CleanAsyncCm:
    def __init__(self):
        self._resp = None
        self._closed = False

    async def __aenter__(self):
        if self._closed:
            return None
        self._resp = object()
        return self._resp

    async def __aexit__(self, exc_type, exc, tb):
        assert self._resp is not None
        self._resp.close()
        self._closed = True
"#,
    )
    .unwrap();
    let out_py_cm = Command::new(bin)
        .args([
            "fsm-check",
            py_cm_assert.to_str().unwrap(),
            "--type",
            "CleanAsyncCm",
            "--audit",
        ])
        .output()
        .expect("run fsm-check on Python CleanAsyncCm");
    assert!(
        out_py_cm.status.success(),
        "Python CleanAsyncCm with assert precondition guard must pass CLEAN!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_py_cm.stdout),
        String::from_utf8_lossy(&out_py_cm.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}

/// INV-ILVM-43: Expanded Control-Plane Self-Hosting (`spec/diff_gate.ilvm` -> `diff_gate_v1/`)
/// and Full Compiled `spec/ledger.ilvm` Takeover + Zero-Drift `spec/invariants.md` CI Gate.
///
/// Proves that:
/// 1. `spec/diff_gate.ilvm` passes Multi-shot BFS Safety + Tarjan SCC Liveness with 0 dead checkpoints.
/// 2. `spec/diff_gate.ilvm` achieves 100% anti-vacuity mutation kill score (9/9 mutants killed).
/// 3. `crates/ilvm-cli/src/diff_gate_v1/` (actively wired into `ilvm diff --base` with `FailFast` RV)
///    matches `ilvm build spec/diff_gate.ilvm --emit rust --layout fvdd` BYTE-FOR-BYTE (zero drift!).
/// 4. `ilvm fsm-scan crates/ilvm-cli/src/diff_gate_v1 --purity-check` passes with 0 violations.
/// 5. Real `ilvm diff --base` runtime fails closed on invalid `--ledger` and invalid `--base` ref.
/// 6. Compiled `spec/ledger.ilvm` holds 100% of `INV-ILVM-1..=43`, passes path verification,
///    matches `spec/invariants.md` byte-for-byte, and rejects tampered views (`E_LEDGER_VIEW_DRIFT`),
///    broken module paths (`E_LEDGER_BROKEN_PATH`), and vacuous scopes (`E_VACUOUS_CONTRACT_SCOPE`).
#[test]
fn test_self_hosted_diff_gate_and_compiled_ledger_zero_drift() {
    let root = repo_root();
    let bin = env!("CARGO_BIN_EXE_ilvm");

    // 1. Formal Safety + Tarjan SCC Liveness check on self-hosted `spec/diff_gate.ilvm`
    let diff_spec_path = root.join("spec/diff_gate.ilvm");
    let diff_spec_src = fs::read_to_string(&diff_spec_path).expect("read spec/diff_gate.ilvm");
    let (ir, report) =
        check_source(&diff_spec_src, &CheckConfig::default()).expect("check diff_gate.ilvm");
    assert!(
        report.is_ok(),
        "self-hosted spec/diff_gate.ilvm must pass Safety + Liveness: {report:?}"
    );
    assert!(
        report.unreachable_checkpoints(&ir).is_empty(),
        "spec/diff_gate.ilvm must have 0 unreachable checkpoints"
    );

    // 2. 100% Anti-Vacuity Mutation Testing on `spec/diff_gate.ilvm`
    let (_, mrep) =
        mutate_source(&diff_spec_src, &CheckConfig::default()).expect("mutate diff_gate.ilvm");
    assert_eq!(
        mrep.mutation_score_pct(),
        100,
        "self-hosted spec/diff_gate.ilvm must kill 100% of mutants: {mrep:?}"
    );
    assert!(
        mrep.killed >= 9,
        "expected at least 9 killed mutants on spec/diff_gate.ilvm, got {}",
        mrep.killed
    );

    // 3. Byte-for-byte zero-drift check against `crates/ilvm-cli/src/diff_gate_v1/`
    let (_, generated_files) =
        emit_rust_fvdd_from_source(&diff_spec_src, RustEmitOptions::default())
            .expect("emit fvdd diff_gate_v1");
    let checked_in_dir = root.join("crates/ilvm-cli/src/diff_gate_v1");
    for (fname, expected_content) in &generated_files {
        let actual_path = checked_in_dir.join(fname);
        let actual_content = fs::read_to_string(&actual_path)
            .unwrap_or_else(|e| {
                panic!(
                    "missing self-hosted file `{}`: {e} (regenerate via `ilvm build spec/diff_gate.ilvm --emit rust --layout fvdd --out crates/ilvm-cli/src/`)",
                    actual_path.display()
                )
            })
            .replace("\r\n", "\n");
        assert_eq!(
            &actual_content,
            expected_content,
            "ZERO-DRIFT VIOLATION: `{}` drifted from `spec/diff_gate.ilvm`! Regenerate with `ilvm build spec/diff_gate.ilvm --emit rust --layout fvdd --out crates/ilvm-cli/src/`.",
            actual_path.display()
        );
    }

    // 4. Purity check on self-hosted `diff_gate_v1` pure core
    let purity = Command::new(bin)
        .args([
            "fsm-scan",
            checked_in_dir.to_str().unwrap(),
            "--purity-check",
        ])
        .output()
        .expect("run ilvm fsm-scan --purity-check on diff_gate_v1");
    assert!(
        purity.status.success(),
        "self-hosted diff_gate_v1 must pass --purity-check!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&purity.stdout),
        String::from_utf8_lossy(&purity.stderr)
    );

    // 5. Full compiled `spec/ledger.ilvm` takeover & zero-drift `spec/invariants.md`
    let ledger_src =
        fs::read_to_string(root.join("spec/ledger.ilvm")).expect("read spec/ledger.ilvm");
    let ledger = parse_and_validate_ledger(&ledger_src, &["INV-ILVM".to_string()])
        .expect("spec/ledger.ilvm must parse and validate cleanly");
    assert!(
        ledger.obligations.len() >= 43,
        "expected >= 43 INV-ILVM obligations in spec/ledger.ilvm, found {}",
        ledger.obligations.len()
    );
    for n in 1..=43 {
        let expected_id = format!("INV-ILVM-{n}");
        assert!(
            ledger.obligations.iter().any(|o| o.id == expected_id),
            "missing `{expected_id}` in compiled spec/ledger.ilvm"
        );
    }
    let broken_paths = verify_compiled_ledger_paths(&ledger, |rel| root.join(rel).exists());
    assert!(
        broken_paths.is_empty(),
        "compiled spec/ledger.ilvm has broken paths: {broken_paths:?}"
    );
    let invariants_md =
        fs::read_to_string(root.join("spec/invariants.md")).expect("read spec/invariants.md");
    assert!(
        check_ledger_markdown_drift(&ledger, &invariants_md).is_none(),
        "spec/invariants.md drifted from compiled spec/ledger.ilvm!"
    );

    // 6. Negative anti-vacuity checks via live CLI binary
    let tmp = std::env::temp_dir().join(format!("ilvm_diff_gate_ledger_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // 6a. Tampered Markdown view MUST fail closed with E_LEDGER_VIEW_DRIFT
    let tampered_md = tmp.join("tampered_invariants.md");
    fs::write(
        &tampered_md,
        format!("{invariants_md}\n| `INV-FAKE-1` | drift |\n"),
    )
    .unwrap();
    let drift_out = Command::new(bin)
        .args([
            "check",
            root.join("spec/ledger.ilvm").to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--verify-markdown",
            tampered_md.to_str().unwrap(),
        ])
        .output()
        .expect("run ledger check with tampered view");
    assert!(
        !drift_out.status.success()
            && String::from_utf8_lossy(&drift_out.stderr).contains("E_LEDGER_VIEW_DRIFT"),
        "tampered Markdown view must fail closed with E_LEDGER_VIEW_DRIFT!\nstderr:\n{}",
        String::from_utf8_lossy(&drift_out.stderr)
    );

    // 6b. Broken module path in compiled ledger MUST fail closed with E_LEDGER_BROKEN_PATH
    let broken_ledger = tmp.join("broken_path.ilvm");
    fs::write(
        &broken_ledger,
        r#"
ledger broken_paths version 1
obligation INV-ILVM-999 {
  category: Safety,
  description: "References missing module",
  modules: ["crates/ilvm-core/src/does_not_exist_999.rs"],
  anti_vacuity: "test_neg_broken_path",
}
"#,
    )
    .unwrap();
    let broken_out = Command::new(bin)
        .args([
            "check",
            broken_ledger.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .expect("run ledger check on broken module path");
    assert!(
        !broken_out.status.success()
            && String::from_utf8_lossy(&broken_out.stderr).contains("E_LEDGER_BROKEN_PATH"),
        "missing module path must fail closed with E_LEDGER_BROKEN_PATH!\nstderr:\n{}",
        String::from_utf8_lossy(&broken_out.stderr)
    );

    // 6c. Empty `modules: []` scope MUST fail closed with E_VACUOUS_CONTRACT_SCOPE
    let vac_ledger = tmp.join("vacuous_modules.ilvm");
    fs::write(
        &vac_ledger,
        r#"
ledger vacuous_mod version 1
obligation INV-ILVM-998 {
  category: Safety,
  description: "Empty modules list",
  modules: [],
  anti_vacuity: "test_neg_vacuous_modules",
}
"#,
    )
    .unwrap();
    let vac_out = Command::new(bin)
        .args([
            "check",
            vac_ledger.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .expect("run ledger check on vacuous modules");
    assert!(
        !vac_out.status.success()
            && String::from_utf8_lossy(&vac_out.stderr).contains("E_VACUOUS_CONTRACT_SCOPE"),
        "empty modules list must fail closed with E_VACUOUS_CONTRACT_SCOPE!\nstderr:\n{}",
        String::from_utf8_lossy(&vac_out.stderr)
    );

    // 6d. Self-hosted `diff_gate_v1` live Fail-Closed checks on `ilvm diff --base`:
    //     invalid compiled `--ledger` and invalid `--base` ref MUST fail closed!
    let clean_rs = tmp.join("clean_gate.rs");
    fs::write(
        &clean_rs,
        r#"
pub struct Gate { pub closed: bool }
impl Gate { pub fn close(&mut self) { self.closed = true; } }
"#,
    )
    .unwrap();
    let bad_exempt_ledger = tmp.join("invalid_exempt.ilvm");
    fs::write(
        &bad_exempt_ledger,
        r#"
ledger bad_ex version 1
obligation INV-X-1 {
  category: Safety,
  description: "bad",
  modules: ["crates/ilvm-core/src/lib.rs"],
  anti_vacuity: "TBD",
}
"#,
    )
    .unwrap();
    let diff_bad_ledger = Command::new(bin)
        .args([
            "diff",
            clean_rs.to_str().unwrap(),
            "--base",
            clean_rs.to_str().unwrap(),
            "--ledger",
            bad_exempt_ledger.to_str().unwrap(),
        ])
        .output()
        .expect("run ilvm diff with invalid ledger");
    assert!(
        !diff_bad_ledger.status.success()
            && String::from_utf8_lossy(&diff_bad_ledger.stderr)
                .contains("E_LEDGER_VACUOUS_NEGATIVE"),
        "ilvm diff with invalid compiled ledger must fail closed via diff_gate_v1!\nstderr:\n{}",
        String::from_utf8_lossy(&diff_bad_ledger.stderr)
    );

    let diff_bad_base = Command::new(bin)
        .args([
            "diff",
            clean_rs.to_str().unwrap(),
            "--base",
            "nonexistent-git-ref-or-path-99999",
        ])
        .output()
        .expect("run ilvm diff with invalid base");
    assert!(
        !diff_bad_base.status.success(),
        "ilvm diff with invalid --base must fail closed via diff_gate_v1!"
    );

    // 6e. Backward-compatibility check: legacy `ledger-check` passes generated `spec/invariants.md`
    let legacy_out = Command::new(bin)
        .args([
            "ledger-check",
            root.join("spec/invariants.md").to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--require-prefix",
            "INV-ILVM",
        ])
        .output()
        .expect("run legacy ledger-check");
    let legacy_stdout = String::from_utf8_lossy(&legacy_out.stdout);
    let inv_count: usize = legacy_stdout
        .split("INV-ILVM=")
        .nth(1)
        .and_then(|rest| rest.split(']').next())
        .and_then(|n| n.parse().ok())
        .unwrap_or(0);
    assert!(
        legacy_out.status.success() && inv_count >= 46,
        "legacy ledger-check must stay 100% compatible with generated spec/invariants.md (>= 46 invariants)!\nstdout:\n{}\nstderr:\n{}",
        legacy_stdout,
        String::from_utf8_lossy(&legacy_out.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}
