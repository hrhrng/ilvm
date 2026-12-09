//! End-to-End Integration, Real-Solver & Performance Gate Suite for Issue #18:
//! 1. Real external `z3` SMT-LIB 2.6 verification (`ilvm smt` & `ilvm check --smt`):
//!    - Unbounded `k-induction` proofs (`PROVED_UNBOUNDED`) on flagship specs
//!    - `SAT` counterexamples on buggy specs + deep unbounded `u64` arithmetic bugs
//!      missed by bounded BFS (`max_u64_bound = 4`)
//!    - Sound `idempotent(key)` + `Map<K, V>` + `Option<T>` + `readonly` SMT semantics
//! 2. `CompactStateTable` (`compact_table: false` vs `true`) exact BFS bit-for-bit equivalence.
//! 3. Content-hashed monorepo incremental scan cache (`--cache`) exact equivalence.
//! 4. Generated Rust core `#[global_allocator]` `0`-alloc & `< 50ns/step` live perf gate.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use ilvm_core::checker::CheckConfig;
use ilvm_core::check_source;

fn ilvm_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ilvm")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn z3_available() -> bool {
    Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

#[test]
fn test_issue18_real_z3_unbounded_kinduction_and_deep_numeric_counterexamples() {
    if !z3_available() {
        eprintln!("skipping live z3 test: `z3` binary not found in PATH");
        return;
    }
    let root = repo_root();

    // 1. Flagship safe specs MUST be PROVED_UNBOUNDED by real Z3 k-induction
    for rel in [
        "examples/sandbox_migrate_v1.ilvm",
        "spec/cegar_verifier.ilvm",
        "spec/diff_gate.ilvm",
        "examples/frontend_checkout_flow.ilvm",
        "examples/distributed_leader_lease.ilvm",
        "examples/minio_ec_quorum_heal.ilvm",
        "examples/quorum_ec_write.ilvm",
    ] {
        let out = Command::new(ilvm_bin())
            .args([
                "smt",
                root.join(rel).to_str().unwrap(),
                "--mode",
                "kinduction",
                "--depth",
                "4",
                "--format",
                "json",
            ])
            .output()
            .expect("run ilvm smt");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.contains("\"status\":\"PROVED_UNBOUNDED\""),
            "expected PROVED_UNBOUNDED on {rel}, got ok={} stdout={stdout} stderr={stderr}",
            out.status.success()
        );
    }

    // 2. Buggy specs MUST yield COUNTEREXAMPLE_FOUND via real Z3 BMC (and `ilvm check --smt`)
    for rel in [
        "examples/sandbox_migrate_v1_buggy.ilvm",
        "examples/stale_read_buggy.ilvm",
    ] {
        let out = Command::new(ilvm_bin())
            .args([
                "check",
                root.join(rel).to_str().unwrap(),
                "--smt",
                "--mode",
                "bmc",
                "--depth",
                "6",
                "--format",
                "json",
            ])
            .output()
            .expect("run ilvm check --smt");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            !out.status.success() && stdout.contains("\"status\":\"COUNTEREXAMPLE_FOUND\""),
            "expected COUNTEREXAMPLE_FOUND on {rel}, got ok={} stdout={stdout}",
            out.status.success()
        );
    }

    // 3. Unbounded u64 arithmetic bug missed by bounded BFS (`max_u64_bound = 4`), CAUGHT LIVE BY Z3!
    let tmp = std::env::temp_dir().join(format!("ilvm_issue18_smt_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();
    let deep_num_spec = tmp.join("deep_quota_bug.ilvm");
    let deep_src = r#"
module deep_quota_bug version 1

state Quota {
  used: u64 = 0,
  breached: bool = false,
}

effects {
  readonly probe_ok() -> bool;
}

invariant INV_NO_QUOTA_BREACH "quota must never exceed 500" {
  breached == false
}

flow charge(amount: u64) requires amount <= 1000 {
  used = used + amount;
  if used > 500 {
    breached = true;
  }
  return Ok();
}
"#;
    fs::write(&deep_num_spec, deep_src).unwrap();

    // Bounded BFS (max_u64_bound = 4) clips at 4 and CANNOT see `used > 500`!
    let (_, bfs_rep) = check_source(deep_src, &CheckConfig::default()).expect("bfs check");
    assert!(
        bfs_rep.violation.is_none() && bfs_rep.u64_bound_clipped,
        "bounded BFS (max_u64_bound=4) should clip without seeing used > 500"
    );

    // Live Z3 BMC immediately catches `amount = 501` in 1 step!
    let z3_deep = Command::new(ilvm_bin())
        .args([
            "smt",
            deep_num_spec.to_str().unwrap(),
            "--mode",
            "bmc",
            "--depth",
            "2",
            "--format",
            "json",
        ])
        .output()
        .expect("run z3 on deep_quota_bug");
    let z3_deep_out = String::from_utf8_lossy(&z3_deep.stdout);
    assert!(
        !z3_deep.status.success() && z3_deep_out.contains("\"status\":\"COUNTEREXAMPLE_FOUND\""),
        "live Z3 MUST catch unbounded u64 bug missed by bounded BFS, got:\n{z3_deep_out}"
    );

    // 4. Sound `idempotent(key)` + `Map<K, V>` + `Option<T>` SMT verification
    let idemp_safe = tmp.join("idemp_safe.ilvm");
    let idemp_buggy = tmp.join("idemp_buggy.ilvm");
    fs::write(
        &idemp_safe,
        r#"
module idemp_safe version 1

type Key = enum { K1, K2 }
type Phase = enum { Ready, Done }

state Ledger {
  phase: Phase = Ready,
  charges: u64 = 0,
  receipts: map<Key, u64> = {},
  last_key: option<Key> = None,
}

effects {
  mutating idempotent(op_key) debit(op_key: Key) -> ()
    apply {
      charges = charges + 1;
      receipts.insert(op_key, charges);
    };
}

invariant INV_AT_MOST_ONE_PER_KEY "idempotent debit on K1 can never charge more than once" {
  charges <= 1
}

flow pay_k1() {
  last_key = Some(K1);
  @do_debit
  perform debit(K1) on {
    Rejected | Ambiguous => { return Err("retry"); }
  };
  phase = Done;
  return Ok();
}
"#,
    )
    .unwrap();
    fs::write(
        &idemp_buggy,
        r#"
module idemp_buggy version 1

type Key = enum { K1, K2 }
type Phase = enum { Ready, Done }

state Ledger {
  phase: Phase = Ready,
  charges: u64 = 0,
  receipts: map<Key, u64> = {},
  last_key: option<Key> = None,
}

effects {
  // BUG: missing `idempotent(op_key)` -> Cancel/Ambiguous + retry double-charges!
  mutating debit(op_key: Key) -> ()
    apply {
      charges = charges + 1;
      receipts.insert(op_key, charges);
    };
}

invariant INV_AT_MOST_ONE_PER_KEY "debit on K1 must never double-charge" {
  charges <= 1
}

flow pay_k1() {
  last_key = Some(K1);
  @do_debit
  perform debit(K1) on {
    Rejected | Ambiguous => { return Err("retry"); }
  };
  phase = Done;
  return Ok();
}
"#,
    )
    .unwrap();

    let safe_out = Command::new(ilvm_bin())
        .args(["smt", idemp_safe.to_str().unwrap(), "--mode", "bmc", "--depth", "6", "--format", "json"])
        .output()
        .expect("z3 idemp safe");
    assert!(
        safe_out.status.success()
            && String::from_utf8_lossy(&safe_out.stdout).contains("\"status\":\"SAFE_BOUNDED\""),
        "idempotent(op_key) spec must be SAFE under Z3: {}",
        String::from_utf8_lossy(&safe_out.stdout)
    );

    let buggy_out = Command::new(ilvm_bin())
        .args(["smt", idemp_buggy.to_str().unwrap(), "--mode", "bmc", "--depth", "6", "--format", "json"])
        .output()
        .expect("z3 idemp buggy");
    assert!(
        !buggy_out.status.success()
            && String::from_utf8_lossy(&buggy_out.stdout)
                .contains("\"status\":\"COUNTEREXAMPLE_FOUND\""),
        "non-idempotent spec must be COUNTEREXAMPLE_FOUND under Z3: {}",
        String::from_utf8_lossy(&buggy_out.stdout)
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_issue18_compact_state_table_exact_bfs_equivalence() {
    use std::time::Instant;
    let root = repo_root();
    let mut legacy_total_ns: u128 = 0;
    let mut compact_total_ns: u128 = 0;
    let mut total_states: usize = 0;
    let mut total_edges: usize = 0;

    for rel in [
        "examples/sandbox_migrate_v1.ilvm",
        "spec/diff_gate.ilvm",
        "examples/codex_agent_harness.ilvm",
        "examples/minio_ec_quorum_heal.ilvm",
    ] {
        let src = fs::read_to_string(root.join(rel)).unwrap();
        let cfg_legacy = CheckConfig {
            compact_table: false,
            max_u64_bound: 6,
            ..CheckConfig::default()
        };
        let cfg_compact = CheckConfig {
            compact_table: true,
            max_u64_bound: 6,
            ..CheckConfig::default()
        };
        let t0 = Instant::now();
        let (_, r_leg) = check_source(&src, &cfg_legacy).expect("legacy bfs");
        legacy_total_ns += t0.elapsed().as_nanos();

        let t1 = Instant::now();
        let (_, r_cmp) = check_source(&src, &cfg_compact).expect("compact bfs");
        compact_total_ns += t1.elapsed().as_nanos();

        total_states += r_cmp.states_explored;
        total_edges += r_cmp.edges_explored;
        assert_eq!(r_leg.states_explored, r_cmp.states_explored, "{rel} states mismatch");
        assert_eq!(r_leg.edges_explored, r_cmp.edges_explored, "{rel} edges mismatch");
        assert_eq!(r_leg.reachable_checkpoints, r_cmp.reachable_checkpoints, "{rel} cps mismatch");
        assert_eq!(r_leg.reachable_outcomes, r_cmp.reachable_outcomes, "{rel} outcomes mismatch");
        assert_eq!(r_leg.reachable_states, r_cmp.reachable_states, "{rel} state order mismatch");
        assert_eq!(r_leg.violation, r_cmp.violation, "{rel} violation mismatch");
        assert_eq!(r_leg.liveness_violation, r_cmp.liveness_violation, "{rel} liveness mismatch");
    }
    let leg_ms = (legacy_total_ns as f64) / 1_000_000.0;
    let cmp_ms = (compact_total_ns as f64) / 1_000_000.0;
    let leg_sps = (total_states as f64) / (leg_ms / 1000.0).max(1e-6);
    let cmp_sps = (total_states as f64) / (cmp_ms / 1000.0).max(1e-6);
    println!(
        "COMPACT_BFS states={total_states} edges={total_edges} legacy_ms={leg_ms:.2} compact_ms={cmp_ms:.2} legacy_sps={leg_sps:.0} compact_sps={cmp_sps:.0} speedup={:.2}x",
        leg_ms / cmp_ms.max(1e-6)
    );
}

#[test]
fn test_issue18_incremental_scan_cache_zero_drift() {
    let tmp = std::env::temp_dir().join(format!("ilvm_issue18_cache_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    let repo = tmp.join("repo");
    fs::create_dir_all(&repo).unwrap();
    let cache = tmp.join("scan.cache");

    fs::write(
        repo.join("a.rs"),
        r#"
use std::sync::Mutex;
pub struct A { m: Mutex<bool>, ready: bool }
impl A {
    pub fn bad(&self) {
        let _g = self.m.lock().unwrap();
        let _g2 = self.m.lock().unwrap();
    }
}
"#,
    )
    .unwrap();
    fs::write(
        repo.join("b.go"),
        r#"
package p
import "sync"
type B struct { mu sync.Mutex; ok bool }
func (b *B) Step(bad bool) error {
    b.mu.Lock()
    if bad { return errFail }
    b.ok = true
    b.mu.Unlock()
    return nil
}
"#,
    )
    .unwrap();

    let scan_uncached = || {
        let out = Command::new(ilvm_bin())
            .args(["fsm-scan", repo.to_str().unwrap(), "--ast", "--format", "json"])
            .output()
            .expect("uncached scan");
        String::from_utf8_lossy(&out.stdout).to_string()
    };
    let scan_cached = || {
        let out = Command::new(ilvm_bin())
            .args([
                "fsm-scan",
                repo.to_str().unwrap(),
                "--ast",
                "--cache",
                cache.to_str().unwrap(),
                "--format",
                "json",
            ])
            .output()
            .expect("cached scan");
        String::from_utf8_lossy(&out.stdout).to_string()
    };

    let strip_matrices = |json: &str| -> String {
        if let Some(pos) = json.find("\"matrices\":") {
            json[..pos].to_string()
        } else {
            json.to_string()
        }
    };
    let base_full = scan_uncached();
    let cold_cached = scan_cached();
    let warm_cached = scan_cached();
    assert_eq!(
        strip_matrices(&base_full),
        strip_matrices(&cold_cached),
        "cold cached findings must match uncached byte-for-byte"
    );
    assert_eq!(
        strip_matrices(&base_full),
        strip_matrices(&warm_cached),
        "warm cached findings must match uncached byte-for-byte"
    );

    // Mutate `b.go` to fix the lock leak and verify incremental rescan updates cleanly!
    fs::write(
        repo.join("b.go"),
        r#"
package p
import "sync"
type B struct { mu sync.Mutex; ok bool }
func (b *B) Step(bad bool) error {
    b.mu.Lock()
    defer b.mu.Unlock()
    if bad { return errFail }
    b.ok = true
    return nil
}
"#,
    )
    .unwrap();
    let after_full = scan_uncached();
    let after_inc = scan_cached();
    assert_eq!(
        strip_matrices(&after_full),
        strip_matrices(&after_inc),
        "incremental rescan findings after edit must match full scan byte-for-byte"
    );
    assert_ne!(
        strip_matrices(&base_full),
        strip_matrices(&after_inc),
        "editing b.go must update cached findings"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_issue18_generated_rust_core_zero_alloc_and_sub_50ns_perf_gate() {
    let root = repo_root();
    let tmp = std::env::temp_dir().join(format!("ilvm_issue18_perf_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // Emit `--no-std` zero-alloc Rust core for `examples/sandbox_migrate_v1.ilvm`
    let build_out = Command::new(ilvm_bin())
        .args([
            "build",
            root.join("examples/sandbox_migrate_v1.ilvm").to_str().unwrap(),
            "--emit",
            "rust",
            "--no-std",
            "--out",
            tmp.to_str().unwrap(),
        ])
        .output()
        .expect("emit rust core");
    assert!(
        build_out.status.success(),
        "emit rust core failed: {}",
        String::from_utf8_lossy(&build_out.stderr)
    );

    // Compile and run a standalone `-O` Rust binary with a custom `#[global_allocator]` counter
    let bench_rs = tmp.join("perf_gate.rs");
    fs::write(
        &bench_rs,
        r#"
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

struct CountingAlloc;
static ALLOC_COUNT: AtomicUsize = AtomicUsize::new(0);
static COUNTING_ENABLED: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if COUNTING_ENABLED.load(Ordering::Relaxed) != 0 {
            ALLOC_COUNT.fetch_add(1, Ordering::Relaxed);
        }
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static GLOBAL: CountingAlloc = CountingAlloc;

extern crate sut;

fn main() {
    let mut m = sut::Machine::new();
    let iters: usize = 200_000; // 200k full 5-step migrations = 1,000,000 state transitions!
    let mut effects_emitted: usize = 0;

    // Warmup
    let _ = m.observe(
        sut::Input::StartMigrate { target: sut::NodeId::NodeB },
        sut::OnViolation::FailFast,
        |_| {},
        |_| panic!("warmup violation"),
    );
    let _ = m.observe(sut::Input::Resume(sut::EffectOutcome::Rejected), sut::OnViolation::FailFast, |_| {}, |_| panic!("warmup"));

    ALLOC_COUNT.store(0, Ordering::SeqCst);
    COUNTING_ENABLED.store(1, Ordering::SeqCst);
    let t0 = Instant::now();

    for i in 0..iters {
        let (old, target) = if i % 2 == 0 {
            (sut::NodeId::NodeA, sut::NodeId::NodeB)
        } else {
            (sut::NodeId::NodeB, sut::NodeId::NodeA)
        };
        let next_fence = std::hint::black_box((i as u64) + 2);
        let target = std::hint::black_box(target);
        m.observe(sut::Input::StartMigrate { target }, sut::OnViolation::FailFast, |_| effects_emitted += 1, |ev| panic!("inv1 i={i}: {ev:?}")).unwrap();
        m.observe(sut::Input::Resume(sut::EffectOutcome::BumpFenceOk(next_fence)), sut::OnViolation::FailFast, |_| effects_emitted += 1, |ev| panic!("inv2 i={i}: {ev:?}")).unwrap();
        m.observe(sut::Input::Resume(sut::EffectOutcome::CheckpointOk(std::hint::black_box("snap"))), sut::OnViolation::FailFast, |_| effects_emitted += 1, |ev| panic!("inv3 i={i}: {ev:?}")).unwrap();
        m.state.live_nodes.remove(&old);
        m.observe(sut::Input::Resume(sut::EffectOutcome::FenceNodeOk), sut::OnViolation::FailFast, |_| effects_emitted += 1, |ev| panic!("inv4 i={i}: {ev:?}")).unwrap();
        m.state.live_nodes.insert(target);
        m.observe(sut::Input::Resume(sut::EffectOutcome::StartOnOk), sut::OnViolation::FailFast, |_| effects_emitted += 1, |ev| panic!("inv5 i={i}: {ev:?}")).unwrap();
        std::hint::black_box(&m);
    }
    std::hint::black_box(effects_emitted);

    let elapsed_ns = t0.elapsed().as_nanos() as f64;
    COUNTING_ENABLED.store(0, Ordering::SeqCst);
    let allocs = ALLOC_COUNT.load(Ordering::SeqCst);
    let total_steps = iters * 5;
    let ns_per_step = elapsed_ns / (total_steps as f64);
    println!("PERF_GATE steps={total_steps} effects={effects_emitted} allocs={allocs} ns_per_step={ns_per_step:.2}");
    assert_eq!(allocs, 0, "generated no_std Rust core MUST perform 0 heap allocations!");
    assert!(ns_per_step < 50.0, "expected < 50ns/step, got {ns_per_step:.2}ns/step");
}
"#,
    )
    .unwrap();

    let lib_rlib = tmp.join("libsut.rlib");
    let compile_lib = Command::new("rustc")
        .args([
            "-O",
            "--edition=2024",
            "--crate-type=lib",
            "--crate-name=sut",
            tmp.join("sandbox_migrate_v1.rs").to_str().unwrap(),
            "-o",
            lib_rlib.to_str().unwrap(),
        ])
        .output()
        .expect("compile no_std rlib");
    assert!(
        compile_lib.status.success(),
        "rustc no_std rlib failed:\n{}",
        String::from_utf8_lossy(&compile_lib.stderr)
    );

    let perf_bin = tmp.join("perf_gate_bin");
    let compile = Command::new("rustc")
        .args([
            "-O",
            "--edition=2024",
            "--extern",
            &format!("sut={}", lib_rlib.display()),
            bench_rs.to_str().unwrap(),
            "-o",
            perf_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile perf gate");
    assert!(
        compile.status.success(),
        "rustc perf gate failed:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&perf_bin).output().expect("run perf gate");
    let out = String::from_utf8_lossy(&run.stdout);
    let err = String::from_utf8_lossy(&run.stderr);
    println!("{}", out.trim());
    assert!(
        run.status.success() && out.contains("allocs=0"),
        "perf gate failed:\nstdout: {out}\nstderr: {err}"
    );
    let _ = fs::remove_dir_all(&tmp);
}
