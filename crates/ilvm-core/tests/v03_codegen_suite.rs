use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use ilvm_core::checker::{CheckConfig, format_check_report_json};
use ilvm_core::emit::Target;
use ilvm_core::emit::rust::RustEmitOptions;
use ilvm_core::{
    check_source, compile_source, diff_bidirectional_sources, emit_from_source,
    emit_rust_from_source, emit_rust_fvdd_from_source, mutate_source, traces_from_source,
};

static TMP_ID: AtomicU64 = AtomicU64::new(0);

fn fresh_tmp(tag: &str) -> PathBuf {
    let n = TMP_ID.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("ilvm_v03_{tag}_{}_{}", std::process::id(), n));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

const SANDBOX_V1_SRC: &str = include_str!("../../../examples/sandbox_migrate_v1.ilvm");

#[test]
fn test_v03_zero_alloc_hot_path_and_nostd_compilation() {
    let dir = fresh_tmp("nostd_zero_alloc");

    // 1. Strict `#![no_std]` library compilation (0 `std`, 0 `alloc`, u64 bitmask sets, &'static str)
    let (_, nostd_rs) =
        emit_rust_from_source(SANDBOX_V1_SRC, RustEmitOptions { no_std: true, ..RustEmitOptions::default() }).expect("emit no_std");
    assert!(nostd_rs.contains("#![no_std]"));
    assert!(nostd_rs.contains("pub struct NodeIdSet(u64);"));
    assert!(!nostd_rs.contains("BTreeSet"));
    assert!(!nostd_rs.contains("Vec<"));
    assert!(!nostd_rs.contains("String"));

    let nostd_file = dir.join("sandbox_nostd.rs");
    let nostd_rlib = dir.join("libsandbox_nostd.rlib");
    fs::write(&nostd_file, &nostd_rs).unwrap();
    let nostd_compile = Command::new("rustc")
        .args([
            "--edition",
            "2021",
            "--crate-type",
            "lib",
            nostd_file.to_str().unwrap(),
            "-o",
            nostd_rlib.to_str().unwrap(),
        ])
        .output()
        .expect("compile #![no_std] rlib");
    assert!(
        nostd_compile.status.success(),
        "emitted --no-std Rust MUST compile cleanly as a pure #![no_std] crate!\nstderr:\n{}\ncode:\n{}",
        String::from_utf8_lossy(&nostd_compile.stderr),
        nostd_rs
    );

    // 2. Hard 0-heap-allocation proof via custom `#[global_allocator]` counting allocator
    //    across 10,000 full migration cycles (50,000 transitions) on optimized `-O` code!
    let bench_file = dir.join("zero_alloc_bench.rs");
    let bench_bin = dir.join("zero_alloc_bench_bin");
    let bench_src = r#"
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Instant;

struct CountingAlloc;
static TRACKING: AtomicBool = AtomicBool::new(false);
static ALLOC_COUNT: AtomicUsize = AtomicUsize::new(0);

#[allow(unsafe_code)]
unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if TRACKING.load(Ordering::Relaxed) {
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

use sandbox_nostd::*;

fn main() {
    let mut m = Machine::new();
    let mut port: InMemoryPort<4> = InMemoryPort::new();
    let mut target = NodeId::NodeB;

    // Warmup
    let res = drive_with_port(&mut m, Input::StartMigrate { target }, &mut port, 16).unwrap();
    assert_eq!(res, Some(Ok(())));
    assert_eq!(m.state.owner, NodeId::NodeB);

    // Measure 10,000 full 5-step migrations = 50,000 transitions under zero-alloc tracking!
    ALLOC_COUNT.store(0, Ordering::SeqCst);
    TRACKING.store(true, Ordering::SeqCst);
    let t0 = Instant::now();
    let cycles = 10_000usize;
    for _ in 0..cycles {
        target = if m.state.owner == NodeId::NodeA { NodeId::NodeB } else { NodeId::NodeA };
        let mut p: InMemoryPort<4> = InMemoryPort::new();
        let fin = drive_with_port(&mut m, Input::StartMigrate { target }, &mut p, 16).unwrap();
        assert_eq!(fin, Some(Ok(())));
        assert!(m.check_invariants().is_ok());
    }
    let elapsed = t0.elapsed();
    TRACKING.store(false, Ordering::SeqCst);

    let allocs = ALLOC_COUNT.load(Ordering::SeqCst);
    let total_steps = cycles * 5;
    let ns_per_step = (elapsed.as_nanos() as f64) / (total_steps as f64);
    println!("ZERO_ALLOC_PROOF allocs={allocs} steps={total_steps} ns_per_step={ns_per_step:.2}");
    assert_eq!(allocs, 0, "hot-path step_into + InMemoryPort MUST perform 0 heap allocations!");
}
"#;
    fs::write(&bench_file, bench_src).unwrap();

    let comp = Command::new("rustc")
        .args([
            "--edition",
            "2021",
            "-O",
            "--extern",
            &format!("sandbox_nostd={}", nostd_rlib.to_str().unwrap()),
            bench_file.to_str().unwrap(),
            "-o",
            bench_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile zero-alloc bench");
    assert!(
        comp.status.success(),
        "zero-alloc bench must compile!\nstderr:\n{}",
        String::from_utf8_lossy(&comp.stderr)
    );
    let run = Command::new(&bench_bin).output().expect("run zero-alloc bench");
    let out = String::from_utf8_lossy(&run.stdout);
    eprintln!("  {out}");
    assert!(
        run.status.success() && out.contains("ZERO_ALLOC_PROOF allocs=0"),
        "expected ZERO_ALLOC_PROOF allocs=0!\nstdout:\n{out}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

const QUORUM_EC_SRC: &str = include_str!("../../../examples/quorum_ec_write.ilvm");
const STALE_READ_BUGGY_SRC: &str = include_str!("../../../examples/stale_read_buggy.ilvm");

#[test]
fn test_v03_quorum_bfs_fail_closed_race_parallel_and_nostd_rust_codegen() {
    let dir = fresh_tmp("quorum_v03");

    // 1. Sound MinIO-style quorum(2 of 3) passes BFS + Tarjan SCC Liveness + 100% mutation score
    let (ir, report) = check_source(QUORUM_EC_SRC, &CheckConfig::default()).expect("check quorum");
    assert!(report.is_ok(), "quorum_ec_write must pass safety + liveness: {report:?}");
    assert!(report.unreachable_checkpoints(&ir).is_empty());
    let (_, mrep) = mutate_source(QUORUM_EC_SRC, &CheckConfig::default()).expect("mutate quorum");
    assert_eq!(mrep.mutation_score_pct(), 100, "quorum_ec_write must achieve 100% mutation score");

    // 2. Negative: buggy quorum(2 of 3) returning to Idle on QuorumFailed leaks partial write on DiskA
    let buggy_quorum = QUORUM_EC_SRC.replace(
        "phase = NeedsHeal;\n      return Err(\"needs_heal\");",
        "phase = Idle;\n      return Err(\"blind_reset\");",
    );
    let (_, bad_rep) = check_source(&buggy_quorum, &CheckConfig::default()).expect("check buggy quorum");
    let cex = bad_rep
        .violation
        .expect("buggy quorum must violate INV_CLEAN_IDLE on partial write + QuorumFailed");
    assert_eq!(cex.invariant_id, "INV_CLEAN_IDLE");

    // 3. Negative: Fail-Closed rejects mutating quorum missing `Ambiguous` handler
    let missing_amb = r#"
module q_no_amb version 1
type Disk = enum { A, B }
state S { written: set<Disk> = {} }
effects { mutating w(d: Disk) -> () apply { written.insert(d); }; }
flow f() {
  @q quorum(1 of 2) {
    perform w(A);
    perform w(B);
  } on {
    QuorumFailed => { return Err("f"); }
  };
}
"#;
    let diags = compile_source(missing_amb).expect_err("must reject missing Ambiguous on mutating quorum");
    assert!(
        diags.iter().any(|d| d.code == "E_MISSING_AMBIGUOUS_HANDLER"),
        "expected E_MISSING_AMBIGUOUS_HANDLER, got {diags:?}"
    );

    // 4. Negative: invalid quorum bounds (k > n) and branch count mismatch rejected statically
    let bad_bounds = r#"
module q_bad version 1
type Disk = enum { A, B }
state S { ok: bool = false }
effects { readonly ping(d: Disk) -> bool; }
flow f() {
  @q quorum(3 of 2) {
    perform ping(A);
  } on {
    QuorumFailed | Ambiguous => { return Err("f"); }
  };
}
"#;
    let diags = compile_source(bad_bounds).expect_err("must reject k > n and branch count mismatch");
    assert!(diags.iter().any(|d| d.code == "E_QUORUM_BOUNDS"));
    assert!(diags.iter().any(|d| d.code == "E_QUORUM_COUNT"));

    // 5. Structured concurrency duality: `1 of 2` (race) and `2 of 2` (parallel / join_all)
    let race_and_parallel = r#"
module race_par version 1
type Mirror = enum { M1, M2 }
type Stage = enum { Idle, Fetched, Synced }
state S {
  stage: Stage = Idle,
  synced: set<Mirror> = {},
}
effects {
  readonly fetch(m: Mirror) -> bool;
  mutating replicate(m: Mirror) -> () apply { synced.insert(m); };
}
invariant INV_SYNCED_BOTH "Synced requires both mirrors (2 of 2 parallel join_all)" {
  stage == Synced => synced.len() == 2
}
flow run() requires stage == Idle {
  @race_fetch quorum(1 of 2) {
    perform fetch(M1);
    perform fetch(M2);
  } on {
    QuorumMet => { stage = Fetched; }
    QuorumFailed | Ambiguous => { return Err("fetch_failed"); }
  };
  @par_rep quorum(2 of 2) {
    perform replicate(M1);
    perform replicate(M2);
  } on {
    QuorumMet => { stage = Synced; return Ok(); }
    QuorumFailed | Ambiguous => { synced = {}; stage = Idle; return Err("rep_failed"); }
  };
}
"#;
    let (_, rp_rep) = check_source(race_and_parallel, &CheckConfig::default()).expect("check race+parallel");
    assert!(rp_rep.is_ok(), "race (1 of 2) + parallel (2 of 2) must pass: {rp_rep:?}");

    // 6. Zero-alloc `#![no_std]` Rust codegen for `quorum(2 of 3)` + live `rustc` execution + TS check
    let (_, nostd_rs) =
        emit_rust_from_source(QUORUM_EC_SRC, RustEmitOptions { no_std: true, ..RustEmitOptions::default() }).expect("emit no_std quorum");
    assert!(nostd_rs.contains("#![no_std]"));
    assert!(nostd_rs.contains("pub struct DiskSet(u64);"));
    assert!(nostd_rs.contains("quorum_ok_mask: u64"));
    assert!(nostd_rs.contains("ResumeBranch { branch: u8, outcome: EffectOutcome }"));

    let q_lib = dir.join("quorum_nostd.rs");
    let q_rlib = dir.join("libquorum_nostd.rlib");
    fs::write(&q_lib, &nostd_rs).unwrap();
    let comp_lib = Command::new("rustc")
        .args([
            "--edition",
            "2021",
            "--crate-type",
            "lib",
            q_lib.to_str().unwrap(),
            "-o",
            q_rlib.to_str().unwrap(),
        ])
        .output()
        .expect("compile #![no_std] quorum rlib");
    assert!(
        comp_lib.status.success(),
        "quorum --no-std rlib must compile cleanly!\nstderr:\n{}\ncode:\n{}",
        String::from_utf8_lossy(&comp_lib.stderr),
        nostd_rs
    );

    let driver_rs = dir.join("quorum_driver.rs");
    let driver_bin = dir.join("quorum_driver_bin");
    fs::write(
        &driver_rs,
        r#"
use quorum_nostd::*;

fn main() {
    // (a) Happy short-circuit: 2 of 3 Ok -> QuorumMet (Committed) without waiting for 3rd branch!
    let mut m = Machine::new();
    let mut port: InMemoryPort<8> = InMemoryPort::new();
    let fin = drive_with_port(&mut m, Input::StartPutObject, &mut port, 16).unwrap();
    assert_eq!(fin, Some(Ok(())));
    assert_eq!(m.state.phase, WritePhase::Committed);
    assert_eq!(m.state.written_disks.len(), 2, "short-circuit quorum(2 of 3) must finish after 2 Ok disks");
    assert_eq!(port.executed_count, 2);
    assert!(m.check_invariants().is_ok());

    // (b) QuorumFailed (1 Ok + 2 Rejected) -> NeedsHeal (never Idle with partial shard!)
    let mut m2 = Machine::new();
    let mut p2: InMemoryPort<8> = InMemoryPort::new();
    p2.scripted[0] = Some(EffectOutcome::WriteShardOk);
    p2.scripted[1] = Some(EffectOutcome::Rejected);
    p2.scripted[2] = Some(EffectOutcome::Rejected);
    let fin2 = drive_with_port(&mut m2, Input::StartPutObject, &mut p2, 16).unwrap();
    assert_eq!(fin2, Some(Err("needs_heal")));
    assert_eq!(m2.state.phase, WritePhase::NeedsHeal);
    assert_eq!(m2.state.written_disks.len(), 1);
    assert!(m2.check_invariants().is_ok());

    // (c) Heal returns cleanly to Idle with 0 shards
    let mut p3: InMemoryPort<4> = InMemoryPort::new();
    let fin3 = drive_with_port(&mut m2, Input::StartHeal, &mut p3, 16).unwrap();
    assert_eq!(fin3, Some(Ok(())));
    assert_eq!(m2.state.phase, WritePhase::Idle);
    assert_eq!(m2.state.written_disks.len(), 0);
    assert!(m2.check_invariants().is_ok());

    // (d) Duplicate branch resume fails closed without corrupting active frame
    let mut m4 = Machine::new();
    let mut emitted = 0usize;
    m4.step_into(Input::StartPutObject, |_| emitted += 1).unwrap();
    assert_eq!(emitted, 3);
    m4.step_into(Input::ResumeBranch { branch: 0, outcome: EffectOutcome::WriteShardOk }, |_| {}).unwrap();
    assert!(m4.step_into(Input::ResumeBranch { branch: 0, outcome: EffectOutcome::WriteShardOk }, |_| {}).is_err());

    println!("QUORUM_RUST_NOSTD_OK");
}
"#,
    )
    .unwrap();
    let comp_drv = Command::new("rustc")
        .args([
            "--edition",
            "2021",
            "--extern",
            &format!("quorum_nostd={}", q_rlib.to_str().unwrap()),
            driver_rs.to_str().unwrap(),
            "-o",
            driver_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile quorum driver");
    assert!(
        comp_drv.status.success(),
        "quorum driver failed to compile!\nstderr:\n{}",
        String::from_utf8_lossy(&comp_drv.stderr)
    );
    let run_drv = Command::new(&driver_bin).output().expect("run quorum driver");
    assert!(
        run_drv.status.success() && String::from_utf8_lossy(&run_drv.stdout).contains("QUORUM_RUST_NOSTD_OK"),
        "quorum driver failed!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run_drv.stdout),
        String::from_utf8_lossy(&run_drv.stderr)
    );

    // 7. TypeScript quorum backend runs cleanly in Node
    let (_, ts_q) = emit_from_source(QUORUM_EC_SRC, Target::TypeScript).expect("emit quorum ts");
    let ts_file = dir.join("quorum_ec.ts");
    fs::write(&ts_file, &ts_q).unwrap();
    let node_q = Command::new("node")
        .args([
            "-e",
            &format!(
                "import {{ pathToFileURL }} from 'node:url';\n\
                 const mod = await import(pathToFileURL({:?}).href);\n\
                 let m = {{ state: mod.initialState(), activeFrame: null }};\n\
                 let r = mod.step(m, {{ kind: 'StartPutObject' }});\n\
                 if (r.effects.length !== 3) process.exit(1);\n\
                 r = mod.step(r.machine, {{ kind: 'ResumeBranch', branch: 0, outcome: {{ kind: 'WriteShardOk' }} }});\n\
                 if (r.machine.activeFrame === null) process.exit(2);\n\
                 r = mod.step(r.machine, {{ kind: 'ResumeBranch', branch: 2, outcome: {{ kind: 'WriteShardOk' }} }});\n\
                 if (r.machine.state.phase !== 'Committed') process.exit(3);\n\
                 console.log('QUORUM_TS_OK');",
                ts_file.to_string_lossy()
            ),
        ])
        .output()
        .expect("run quorum ts");
    assert!(
        node_q.status.success() && String::from_utf8_lossy(&node_q.stdout).contains("QUORUM_TS_OK"),
        "quorum TS failed!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&node_q.stdout),
        String::from_utf8_lossy(&node_q.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_v03_stale_read_adversarial_bfs_catches_toctou_and_passes_when_fenced() {
    // 1. Buggy Informer stale-read TOCTOU caught via adversarial `StaleRead(Active)`
    let (ir, rep) = check_source(STALE_READ_BUGGY_SRC, &CheckConfig::default()).expect("check stale buggy");
    let cex = rep
        .violation
        .as_ref()
        .expect("stale_read_buggy must violate INV_NO_WRITE_AFTER_DELETE");
    assert_eq!(cex.invariant_id, "INV_NO_WRITE_AFTER_DELETE");
    assert!(
        cex.trace.iter().any(|s| s.event.contains("-> StaleRead(Active)")),
        "counterexample must explicitly show adversarial StaleRead(Active): {:?}",
        cex.trace
    );
    let json = format_check_report_json(&ir, &rep);
    assert!(json.contains("StaleRead"), "JSON fix_hint must explain StaleRead: {json}");

    // 2. Contrast: same flow with linearizable `readonly` (NO `stale_allowed`) passes cleanly
    let linearizable_src = STALE_READ_BUGGY_SRC.replace("readonly stale_allowed ", "readonly ");
    let (_, lin_rep) = check_source(&linearizable_src, &CheckConfig::default()).expect("check linearizable");
    assert!(
        lin_rep.is_ok(),
        "linearizable readonly without stale_allowed should pass: {lin_rep:?}"
    );

    // 3. Fixed with CAS/authoritative version fencing: passes EVEN WITH `readonly stale_allowed`!
    let fenced_src = r#"
module stale_read_fenced version 1
type ObjPhase = enum { Active, Deleted }
state ResourceStore {
  authoritative: ObjPhase = Active,
  monotonic version: u64 = 1,
  corrupted_write: bool = false,
}
effects {
  readonly stale_allowed read_informer_version(cur: u64) -> u64;
  mutating delete_resource() -> () apply {
    authoritative = Deleted;
    version = version + 1;
  };
  mutating cas_patch(expected_ver: u64) -> () apply {
    if expected_ver == version {
      if authoritative == Deleted {
        corrupted_write = true;
      }
    }
  };
}
invariant INV_NO_WRITE_AFTER_DELETE "fenced CAS patch never lands on deleted object" {
  corrupted_write == false
}
flow delete_obj() requires authoritative == Active {
  @del perform delete_resource() on { Rejected | Ambiguous => { return Err("d"); } };
}
flow patch_fenced() requires authoritative == Active {
  @read_ver let seen_ver = perform read_informer_version(version) on {
    Rejected | Ambiguous => { return Err("r"); }
  };
  // Only issue CAS patch when authoritative version matches or server rejects stale expected_ver
  if seen_ver == version {
    @cas_write perform cas_patch(seen_ver) on {
      Rejected | Ambiguous => { return Err("w"); }
    };
  }
}
"#;
    let (_, fenced_rep) = check_source(fenced_src, &CheckConfig::default()).expect("check fenced");
    assert!(fenced_rep.is_ok(), "fenced stale_allowed spec must pass: {fenced_rep:?}");

    // 4. Negative validation: `stale_allowed` is rejected on `mutating` effects
    let invalid_mut_stale = r#"
module bad_stale version 1
state S { x: u64 = 0 }
effects { mutating stale_allowed write_x() -> u64; }
flow f() { @a perform write_x() on { Rejected | Ambiguous => { return Err("e"); } }; }
"#;
    let diags = compile_source(invalid_mut_stale).expect_err("must reject stale_allowed on mutating");
    assert!(diags.iter().any(|d| d.code == "E_STALE_ON_MUTATING"));
}

#[test]
fn test_v03_bidirectional_canary_rollback_lens() {
    let v1 = r#"
module canary_job version 1
type Phase = enum { Idle, Running, Done }
state Job {
  phase: Phase = Idle,
  monotonic epoch: u64 = 1,
}
effects {
  mutating start_job(e: u64) -> ();
  mutating finish_job() -> ();
}
invariant INV_EPOCH_POS "epoch stays >= 1" { epoch >= 1 }
flow run() requires phase == Idle {
  phase = Running;
  @start_v1 perform start_job(epoch) on {
    Rejected | Ambiguous => { phase = Idle; return Err("start_err"); }
  };
  @finish perform finish_job() on {
    Rejected | Ambiguous => { return Err("finish_err"); }
  };
  phase = Done;
}
"#;

    // Safe v2: adds a new checkpoint `@probe` + a `ghost` field AND declares BOTH v1->v2 and v2->v1 lenses!
    let v2_safe_rollback = r#"
module canary_job version 2
type Phase = enum { Idle, Running, Done }
state Job {
  phase: Phase = Idle,
  monotonic epoch: u64 = 1,
  ghost probed: bool = false,
}
effects {
  mutating start_job(e: u64) -> ();
  readonly probe_job() -> bool;
  mutating finish_job() -> ();
}
invariant INV_EPOCH_POS "epoch stays >= 1" { epoch >= 1 }
flow run() requires phase == Idle {
  phase = Running;
  @start_v2 perform start_job(epoch) on {
    Rejected | Ambiguous => { phase = Idle; return Err("start_err"); }
  };
  @finish perform finish_job() on {
    Rejected | Ambiguous => { return Err("finish_err"); }
  };
  @probe let ok = perform probe_job() on {
    Rejected | Ambiguous => { return Err("probe_err"); }
  };
  probed = ok;
  phase = Done;
}
migrate v1 -> v2 {
  @start_v1 => @start_v2,
  @finish   => @finish,
}
migrate v2 -> v1 {
  @start_v2 => @start_v1,
  @probe    => @finish,
  @finish   => @finish,
}
"#;

    let rep = diff_bidirectional_sources(v1, v2_safe_rollback, &CheckConfig::default())
        .expect("bidirectional diff");
    assert!(
        rep.is_compatible(),
        "bidirectional v1 <-> v2 with explicit rollback lens must pass: {rep:?}"
    );
    assert!(rep.forward.states_migrated_and_verified > 0);
    assert!(rep.rollback.states_migrated_and_verified > 0);

    // Negative 1: missing `migrate v2 -> v1` -> forward passes, rollback FAILS!
    let v2_no_rollback_lens = v2_safe_rollback
        .split("migrate v2 -> v1")
        .next()
        .unwrap();
    let rep_no_rev = diff_bidirectional_sources(v1, v2_no_rollback_lens, &CheckConfig::default())
        .expect("bidirectional diff without reverse lens");
    assert!(rep_no_rev.forward.is_compatible(), "forward v1 -> v2 should pass");
    assert!(!rep_no_rev.rollback.is_compatible(), "rollback v2 -> v1 MUST fail without reverse mapping");
    assert!(
        rep_no_rev
            .rollback
            .issues
            .iter()
            .any(|d| d.code == "E_UPGRADE_DROPPED_CHECKPOINT"),
        "expected E_UPGRADE_DROPPED_CHECKPOINT on rollback, got {:?}",
        rep_no_rev.rollback.issues
    );

    // Negative 2: non-ghost persisted field added in v2 breaks rollback safety (`E_UPGRADE_DROPPED_FIELD`)!
    let v2_irreversible_schema = v2_safe_rollback.replace("ghost probed: bool = false,", "probed: bool = false,");
    let rep_irrev = diff_bidirectional_sources(v1, &v2_irreversible_schema, &CheckConfig::default())
        .expect("bidirectional diff with non-ghost field");
    assert!(rep_irrev.forward.is_compatible(), "forward v1 -> v2 should pass");
    assert!(!rep_irrev.rollback.is_compatible(), "rollback v2 -> v1 MUST flag dropped non-ghost field");
    assert!(
        rep_irrev
            .rollback
            .issues
            .iter()
            .any(|d| d.code == "E_UPGRADE_DROPPED_FIELD"),
        "expected E_UPGRADE_DROPPED_FIELD on rollback, got {:?}",
        rep_irrev.rollback.issues
    );
}

const CODEX_HARNESS_SRC: &str = include_str!("../../../examples/codex_agent_harness.ilvm");

#[test]
fn test_v03_value_types_secret_non_leakage_pure_fn_and_quantifiers() {
    let dir = fresh_tmp("v03_value_types");

    // 1. Full Codex Agent Harness passes BFS Safety + Tarjan SCC Liveness with 0 dead checkpoints
    let (ir, report) = check_source(CODEX_HARNESS_SRC, &CheckConfig::default()).expect("check codex");
    assert!(
        report.is_ok(),
        "codex_agent_harness must pass Safety + Liveness: {report:?}"
    );
    assert!(
        report.unreachable_checkpoints(&ir).is_empty(),
        "codex_agent_harness must have 0 unreachable checkpoints"
    );

    // 2. Negative: `secret<T>` cannot leak into a non-secret effect parameter (`E_SECRET_LEAK`)
    let leaky_secret = r#"
module secret_leak version 1
state S { tok: secret<string> = secret("s") }
effects { readonly log_plain(msg: string) -> (); }
flow f() {
  @l perform log_plain(tok) on { Rejected | Ambiguous => { return Err("e"); } };
}
"#;
    let diags = compile_source(leaky_secret).expect_err("must reject leaking secret<string> into string");
    assert!(
        diags.iter().any(|d| d.code == "E_SECRET_LEAK"),
        "expected E_SECRET_LEAK, got {diags:?}"
    );

    // 3. Negative: `forall t in tool_results : is_tool_allowed(mode, t)` catches unauthorized RunTests in ReadOnly mode!
    let buggy_auth = CODEX_HARNESS_SRC.replace(
        "perform invoke_tool(ReadFile) on {",
        "perform invoke_tool(RunTests) on {",
    );
    let (_, bad_rep) = check_source(&buggy_auth, &CheckConfig::default()).expect("check buggy auth");
    let cex = bad_rep
        .violation
        .expect("must violate INV_TOOLS_AUTHORIZED via forall + pure fn");
    assert_eq!(cex.invariant_id, "INV_TOOLS_AUTHORIZED");

    // 4. Generated Rust compiles cleanly, redacts Secret<T> in Debug, enforces Typed Rejected(code) & InterruptUserStop!
    let (_, rs_code) =
        emit_rust_from_source(CODEX_HARNESS_SRC, RustEmitOptions::default()).expect("emit codex rs");
    let rs_file = dir.join("codex_core.rs");
    let drv_file = dir.join("codex_driver.rs");
    let drv_bin = dir.join("codex_driver_bin");
    fs::write(&rs_file, &rs_code).unwrap();
    fs::write(
        &drv_file,
        r#"
#[path = "codex_core.rs"]
mod codex;

fn main() {
    let mut m = codex::Machine::new();
    // Secret<T> MUST redact in Debug formatting (never leak "sk-redacted")
    let dbg_str = format!("{:?}", m.state.api_key);
    assert_eq!(dbg_str, "<REDACTED>");
    assert!(!dbg_str.contains("sk-redacted"));

    // Pure function check
    assert!(codex::is_tool_allowed(codex::ApprovalMode::ReadOnly, codex::ToolId::ReadFile));
    assert!(!codex::is_tool_allowed(codex::ApprovalMode::ReadOnly, codex::ToolId::RunTests));
    assert!(codex::is_tool_allowed(codex::ApprovalMode::WorkspaceWrite, codex::ToolId::RunTests));

    // Typed Rejected(RateLimited) returns cleanly to Idle
    let mut effs = Vec::new();
    m.step_into(codex::Input::StartRunTurn { req_mode: codex::ApprovalMode::WorkspaceWrite }, |e| effs.push(e)).unwrap();
    assert_eq!(effs.len(), 1);
    let fin = m.step_into(codex::Input::Resume(codex::EffectOutcome::AuthSessionRejected(codex::ToolErr::RateLimited)), |_| {}).unwrap();
    assert_eq!(fin, Some(Err("retry_rate_limit")));
    assert_eq!(m.state.phase, codex::TurnPhase::Idle);

    // Start again -> auth Ok -> parks at quorum(2 of 2) @run_tools -> InterruptUserStop cleans up!
    m.step_into(codex::Input::StartRunTurn { req_mode: codex::ApprovalMode::WorkspaceWrite }, |_| {}).unwrap();
    let mut q_effs = Vec::new();
    m.step_into(codex::Input::Resume(codex::EffectOutcome::AuthSessionOk), |e| q_effs.push(e)).unwrap();
    assert_eq!(q_effs.len(), 2);
    assert_eq!(m.state.phase, codex::TurnPhase::RunningTools);
    let fin_stop = m.step_into(codex::Input::InterruptUserStop, |_| {}).unwrap();
    assert_eq!(fin_stop, Some(Err("cancelled_by_user")));
    assert_eq!(m.state.phase, codex::TurnPhase::Cancelled);
    assert!(m.state.tool_results.is_empty());
    assert!(m.check_invariants().is_ok());

    println!("CODEX_RUST_OK");
}
"#,
    )
    .unwrap();

    let comp = Command::new("rustc")
        .args([
            "--edition",
            "2021",
            drv_file.to_str().unwrap(),
            "-o",
            drv_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile codex rust");
    assert!(
        comp.status.success(),
        "codex rust driver must compile!\nstderr:\n{}\ncode:\n{}",
        String::from_utf8_lossy(&comp.stderr),
        rs_code
    );
    let run = Command::new(&drv_bin).output().expect("run codex rust");
    assert!(
        run.status.success() && String::from_utf8_lossy(&run.stdout).contains("CODEX_RUST_OK"),
        "codex rust driver failed!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );

    // 5. End-to-End TypeScript Agent Harness executes cleanly on Node
    let (_, ts_code) = emit_from_source(CODEX_HARNESS_SRC, Target::TypeScript).expect("emit codex ts");
    let ts_file = dir.join("codex_agent.ts");
    fs::write(&ts_file, &ts_code).unwrap();
    let node_run = Command::new("node")
        .args([
            "-e",
            &format!(
                "import {{ pathToFileURL }} from 'node:url';\n\
                 const mod = await import(pathToFileURL({:?}).href);\n\
                 if (mod.is_tool_allowed('ReadOnly', 'RunTests') !== false) process.exit(1);\n\
                 let m = {{ state: mod.initialState(), activeFrame: null }};\n\
                 let r = mod.step(m, {{ kind: 'StartRunTurn', req_mode: 'WorkspaceWrite' }});\n\
                 r = mod.step(r.machine, {{ kind: 'Resume', outcome: {{ kind: 'AuthSessionOk' }} }});\n\
                 if (r.effects.length !== 2 || r.machine.state.phase !== 'RunningTools') process.exit(2);\n\
                 r = mod.step(r.machine, {{ kind: 'InterruptUserStop' }});\n\
                 if (r.machine.state.phase !== 'Cancelled' || mod.checkInvariants(r.machine.state) !== null) process.exit(3);\n\
                 console.log('CODEX_TS_OK');",
                ts_file.to_string_lossy()
            ),
        ])
        .output()
        .expect("run codex ts");
    assert!(
        node_run.status.success() && String::from_utf8_lossy(&node_run.stdout).contains("CODEX_TS_OK"),
        "codex TS failed!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&node_run.stdout),
        String::from_utf8_lossy(&node_run.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_v03_idempotent_requires_cap_truetime_lease_and_interrupts() {
    // 1. `mutating idempotent(op_id)` prevents double-charge on Ambiguous(applied=true) + retry;
    //    without `idempotent(op_id)`, BFS catches double-charge (`INV_AT_MOST_ONCE`)!
    let payment_idempotent = r#"
module payment version 1
type OpId = enum { Op1 }
type PayPhase = enum { Pending, RetryNeeded, Paid }
state Payment {
  phase: PayPhase = Pending,
  monotonic charged_count: u64 = 0,
}
effects {
  mutating idempotent(op_id) charge_card(op_id: OpId) -> ()
    apply { charged_count = charged_count + 1; };
}
invariant INV_AT_MOST_ONCE "a payment op_id must never be charged more than once" {
  charged_count <= 1
}
flow pay() requires phase == Pending || phase == RetryNeeded {
  @charge perform charge_card(Op1) on {
    Rejected  => { phase = Pending; return Err("declined"); }
    Ambiguous => { phase = RetryNeeded; return Err("retry"); }
  };
  phase = Paid;
}
"#;
    let (_, ok_pay) = check_source(payment_idempotent, &CheckConfig::default()).expect("check idempotent");
    assert!(ok_pay.is_ok(), "idempotent payment retry must pass: {ok_pay:?}");

    let payment_non_idempotent = payment_idempotent.replace("mutating idempotent(op_id) ", "mutating ");
    let (_, bad_pay) = check_source(&payment_non_idempotent, &CheckConfig::default()).expect("check non-idempotent");
    let pay_cex = bad_pay
        .violation
        .expect("non-idempotent retry after Ambiguous(applied=true) MUST catch double charge");
    assert_eq!(pay_cex.invariant_id, "INV_AT_MOST_ONCE");

    // 2. `requires_cap(...)` Fail-Closed static capability propagation
    let missing_cap = r#"
module cap_check version 1
state S { ok: bool = false }
effects { mutating wipe_db() -> () requires_cap(SuperAdmin); }
flow sneaky() {
  @w perform wipe_db() on { Rejected | Ambiguous => { return Err("e"); } };
}
"#;
    let cap_diags = compile_source(missing_cap).expect_err("must reject missing requires_cap");
    assert!(
        cap_diags.iter().any(|d| d.code == "E_MISSING_CAPABILITY"),
        "expected E_MISSING_CAPABILITY, got {cap_diags:?}"
    );

    // 3. TrueTime 3-state `lease` adversarial clock drift catches split-brain writes when lease drifts to Uncertain!
    let buggy_lease = r#"
module truetime_leader version 1
type LeaseStatus = enum { Valid, Expired, Uncertain }
state Leader {
  lease lease_state: LeaseStatus = Valid,
  stale_write: bool = false,
}
effects {
  mutating write_primary() -> () apply {
    if lease_state != Valid {
      stale_write = true;
    }
  };
}
invariant INV_NO_STALE_LEADER_WRITE "writes must never land after TrueTime lease becomes Uncertain or Expired" {
  stale_write == false
}
flow write_unprotected() requires lease_state == Valid {
  @w perform write_primary() on {
    Rejected | Ambiguous => { return Err("w_err"); }
  };
}
"#;
    let (_, lease_rep) = check_source(buggy_lease, &CheckConfig::default()).expect("check buggy lease");
    let lease_cex = lease_rep
        .violation
        .expect("TrueTime lease drift Valid -> Uncertain during @w MUST catch INV_NO_STALE_LEADER_WRITE");
    assert_eq!(lease_cex.invariant_id, "INV_NO_STALE_LEADER_WRITE");
    assert!(
        lease_cex.trace.iter().any(|s| s.event.contains("@clock lease_state:")),
        "counterexample must include adversarial @clock drift step: {:?}",
        lease_cex.trace
    );

    // Negative: `lease` on an enum missing `Uncertain` is statically rejected (`E_LEASE_TYPE`)
    let bad_lease_enum = r#"
module bad_lease version 1
type TwoState = enum { Valid, Expired }
state S { lease l: TwoState = Valid }
effects { readonly noop() -> (); }
flow f() { @a perform noop() on { Rejected | Ambiguous => { return Err("e"); } }; }
"#;
    let lease_diags = compile_source(bad_lease_enum).expect_err("must reject 2-state lease enum");
    assert!(lease_diags.iter().any(|d| d.code == "E_LEASE_TYPE"));

    // 4. Negative: `on <signal> while @<label>` interrupt forgetting cleanup violates INV_CANCELLED_CLEAN!
    let buggy_interrupt = CODEX_HARNESS_SRC.replace("  tool_results = {};\n  phase = Cancelled;", "  phase = Cancelled;");
    let (_, intr_rep) = check_source(&buggy_interrupt, &CheckConfig::default()).expect("check buggy interrupt");
    let intr_cex = intr_rep
        .violation
        .expect("buggy interrupt forgetting tool_results cleanup must violate INV_CANCELLED_CLEAN");
    assert_eq!(intr_cex.invariant_id, "INV_CANCELLED_CLEAN");
    assert!(
        intr_cex.trace.iter().any(|s| s.event.contains("interrupt user_stop")),
        "counterexample must show @run_tools interrupt user_stop: {:?}",
        intr_cex.trace
    );
}

#[test]
fn test_v03_four_way_translation_validation_and_online_rv_monitor() {
    let dir = fresh_tmp("four_way_drt");

    // 1. Reference interpreter traces
    let (_, suite, _) =
        traces_from_source(SANDBOX_V1_SRC, &CheckConfig::default()).expect("generate traces");
    assert!(suite.cases.len() >= 4);

    // 2. Emit single-file Rust (bitmask u64 + step_into + observe + Port)
    let (_, single_rs) =
        emit_rust_from_source(SANDBOX_V1_SRC, RustEmitOptions::default()).expect("emit single rs");
    assert!(single_rs.contains("pub struct NodeIdSet(u64);"));
    assert!(single_rs.contains("pub fn step_into<"));
    assert!(single_rs.contains("pub fn observe<"));
    assert!(single_rs.contains("pub trait SandboxPort"));

    // 3. Emit `--layout fvdd` 5-file Rust module (`mod`, `state`, `input`, `invariants`, `transition`, `effect`)
    let (_, fvdd_files) =
        emit_rust_fvdd_from_source(SANDBOX_V1_SRC, RustEmitOptions::default()).expect("emit fvdd");
    assert_eq!(fvdd_files.len(), 6);
    let fvdd_dir = dir.join("fvdd_core");
    fs::create_dir_all(&fvdd_dir).unwrap();
    for (name, content) in &fvdd_files {
        fs::write(fvdd_dir.join(name), content).unwrap();
    }

    // 4. Emit TypeScript
    let (_, ts_code) = emit_from_source(SANDBOX_V1_SRC, Target::TypeScript).expect("emit ts");

    // Build a Rust harness that replays ALL trace cases identically on BOTH:
    //   (a) single-file Rust (`step_into` + `observe`)
    //   (b) `--layout fvdd` 5-file Rust (`mod/state/input/invariants/transition/effect`)
    // AND verifies Online RV Monitor `OnViolation::{Log, FailFast}` anti-vacuity!
    let single_file = dir.join("single_core.rs");
    fs::write(&single_file, &single_rs).unwrap();

    let mut replay_body = String::new();
    for tc in &suite.cases {
        replay_body.push_str("    {\n        let mut m1 = single::Machine::new();\n        let mut m2 = fvdd_core::Machine::new();\n");
        for step in &tc.steps {
            let (in1, in2) = match &step.input {
                ilvm_core::traces::TraceInput::StartFlow { args, .. } => {
                    let target = args.get("target").unwrap();
                    (
                        format!("single::Input::StartMigrate {{ target: single::NodeId::{target} }}"),
                        format!("fvdd_core::Input::StartMigrate {{ target: fvdd_core::NodeId::{target} }}"),
                    )
                }
                ilvm_core::traces::TraceInput::ResumeOk { effect, value } => {
                    let vname = format!("{}Ok", ilvm_core::ir::to_pascal_case(effect));
                    match value {
                        Some(ilvm_core::checker::Value::U64(n)) => (
                            format!("single::Input::Resume(single::EffectOutcome::{vname}({n}))"),
                            format!("fvdd_core::Input::Resume(fvdd_core::EffectOutcome::{vname}({n}))"),
                        ),
                        Some(ilvm_core::checker::Value::Str(s)) => (
                            format!("single::Input::Resume(single::EffectOutcome::{vname}(String::from({s:?})))"),
                            format!("fvdd_core::Input::Resume(fvdd_core::EffectOutcome::{vname}(String::from({s:?})))"),
                        ),
                        _ => (
                            format!("single::Input::Resume(single::EffectOutcome::{vname})"),
                            format!("fvdd_core::Input::Resume(fvdd_core::EffectOutcome::{vname})"),
                        ),
                    }
                }
                ilvm_core::traces::TraceInput::ResumeRejected => (
                    "single::Input::Resume(single::EffectOutcome::Rejected)".to_string(),
                    "fvdd_core::Input::Resume(fvdd_core::EffectOutcome::Rejected)".to_string(),
                ),
                ilvm_core::traces::TraceInput::ResumeAmbiguous => (
                    "single::Input::Resume(single::EffectOutcome::Ambiguous)".to_string(),
                    "fvdd_core::Input::Resume(fvdd_core::EffectOutcome::Ambiguous)".to_string(),
                ),
            };
            let phase = step.expected_state.get("phase").unwrap();
            let owner = step.expected_state.get("owner").unwrap();
            let fence = step.expected_state.get("fence").unwrap();
            let eff_len = step.expected_effects.len();
            replay_body.push_str(&format!(
                "        let mut e1 = 0usize;\n\
                 \x20       let f1 = m1.step_into({in1}, |_| e1 += 1).unwrap();\n\
                 \x20       let mut e2 = 0usize;\n\
                 \x20       let f2 = m2.step_into({in2}, |_| e2 += 1).unwrap();\n\
                 \x20       assert_eq!(e1, {eff_len});\n\
                 \x20       assert_eq!(e2, {eff_len});\n\
                 \x20       assert_eq!(f1, f2);\n\
                 \x20       assert_eq!(m1.state.phase, single::Phase::{phase});\n\
                 \x20       assert_eq!(m2.state.phase, fvdd_core::Phase::{phase});\n\
                 \x20       assert_eq!(m1.state.owner, single::NodeId::{owner});\n\
                 \x20       assert_eq!(m2.state.owner, fvdd_core::NodeId::{owner});\n\
                 \x20       assert_eq!(m1.state.fence, {fence});\n\
                 \x20       assert_eq!(m2.state.fence, {fence});\n\
                 \x20       assert_eq!(m1.state.live_nodes.bits(), m2.state.live_nodes.bits());\n\
                 \x20       total += 1;\n"
            ));
        }
        replay_body.push_str("    }\n");
    }

    let harness_file = dir.join("four_way_harness.rs");
    let harness_bin = dir.join("four_way_bin");
    let harness_src = format!(
        r#"
#[path = "single_core.rs"]
mod single;

#[path = "fvdd_core/mod.rs"]
mod fvdd_core;

fn main() {{
    let mut total = 0usize;
{replay_body}
    // Verify Online RV Monitor (`observe`) anti-vacuity (Log vs FailFast)
    let mut rv = fvdd_core::Machine::new();
    rv.state.live_nodes.insert(fvdd_core::NodeId::NodeB); // inject dual-active INV_S1 violation!
    let mut logged = 0usize;
    let ok_log = rv.observe(
        fvdd_core::Input::StartMigrate {{ target: fvdd_core::NodeId::NodeB }},
        fvdd_core::OnViolation::Log,
        |_| {{}},
        |ev| {{ assert_eq!(ev.invariant_id, "INV_S1"); logged += 1; }},
    );
    assert!(ok_log.is_ok(), "OnViolation::Log must record without aborting");
    assert_eq!(logged, 1);

    let mut rv2 = fvdd_core::Machine::new();
    rv2.state.live_nodes.insert(fvdd_core::NodeId::NodeB);
    let mut failed = 0usize;
    let err_ff = rv2.observe(
        fvdd_core::Input::StartMigrate {{ target: fvdd_core::NodeId::NodeB }},
        fvdd_core::OnViolation::FailFast,
        |_| {{}},
        |ev| {{ assert_eq!(ev.invariant_id, "INV_S1"); failed += 1; }},
    );
    assert_eq!(err_ff, Err("INV_S1"));
    assert_eq!(failed, 1);

    // Verify InMemoryPort TCK happy + scripted fault execution on FVDD 5-file core
    let mut pm = fvdd_core::Machine::new();
    let mut port = fvdd_core::InMemoryPort::new();
    let fin = fvdd_core::drive_with_port(
        &mut pm,
        fvdd_core::Input::StartMigrate {{ target: fvdd_core::NodeId::NodeB }},
        &mut port,
        16,
    ).unwrap();
    assert_eq!(fin, Some(Ok(())));
    assert_eq!(pm.state.owner, fvdd_core::NodeId::NodeB);
    assert_eq!(port.executed.len(), 4);

    let mut pm_fault = fvdd_core::Machine::new();
    let mut fault_port = fvdd_core::InMemoryPort::with_outcomes(vec![
        fvdd_core::EffectOutcome::Ambiguous,
    ]);
    let fin_fault = fvdd_core::drive_with_port(
        &mut pm_fault,
        fvdd_core::Input::StartMigrate {{ target: fvdd_core::NodeId::NodeB }},
        &mut fault_port,
        16,
    ).unwrap();
    assert_eq!(fin_fault, Some(Err("reconcile_fence")));
    assert_eq!(pm_fault.state.phase, fvdd_core::Phase::NeedsReconcile);

    println!("FOUR_WAY_RUST_OK steps={{total}}");
}}
"#
    );
    fs::write(&harness_file, harness_src).unwrap();

    let comp = Command::new("rustc")
        .args([
            "--edition",
            "2021",
            harness_file.to_str().unwrap(),
            "-o",
            harness_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile 4-way rust harness");
    assert!(
        comp.status.success(),
        "4-way single + FVDD 5-file Rust harness must compile!\nstderr:\n{}",
        String::from_utf8_lossy(&comp.stderr)
    );
    let run = Command::new(&harness_bin).output().expect("run 4-way rust harness");
    let rust_out = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && rust_out.contains("FOUR_WAY_RUST_OK"),
        "4-way Rust execution failed!\nstdout:\n{rust_out}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );

    // 4th way: verify TypeScript matches on Node as well
    let ts_file = dir.join("sandbox_v1.ts");
    fs::write(&ts_file, &ts_code).unwrap();
    let node_check = Command::new("node")
        .args([
            "-e",
            &format!(
                "import {{ pathToFileURL }} from 'node:url';\n\
                 const mod = await import(pathToFileURL({:?}).href);\n\
                 const m = {{ state: mod.initialState(), activeFrame: null }};\n\
                 const out = mod.step(m, {{ kind: 'StartMigrate', target: 'NodeB' }});\n\
                 if (out.machine.state.phase !== 'Migrating' || out.effects.length !== 1) process.exit(1);\n\
                 console.log('FOUR_WAY_TS_OK');",
                ts_file.to_string_lossy()
            ),
        ])
        .output()
        .expect("run 4th-way node check");
    let ts_out = String::from_utf8_lossy(&node_check.stdout);
    assert!(
        node_check.status.success() && ts_out.contains("FOUR_WAY_TS_OK"),
        "4th-way TypeScript check failed!\nstdout:\n{ts_out}\nstderr:\n{}",
        String::from_utf8_lossy(&node_check.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}
