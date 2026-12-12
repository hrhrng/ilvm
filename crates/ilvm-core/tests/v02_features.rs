use std::fs;
use std::path::PathBuf;

use ilvm_core::checker::{CheckConfig, counterexample_to_jsonl, format_check_report_json};
use ilvm_core::mutate::MutantStatus;
use ilvm_core::{
    check_source, compact_grammar_card, mutate_source, trace_mine_from_traces,
    validate_trace_from_source,
};

fn example_src(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(name);
    fs::read_to_string(&path).expect("example file should exist")
}

#[test]
fn test_spec_mutation_kills_real_mutants_and_catches_vacuous_spec() {
    // 1. Safe canonical spec: skipping `@fence_old` and optimistic Ambiguous MUST be killed!
    let safe_src = example_src("sandbox_migrate_v1.ilvm");
    let (_, rep) = mutate_source(&safe_src, &CheckConfig::default()).expect("mutate succeeds");
    assert!(rep.total_mutants >= 4);
    assert!(
        rep.results
            .iter()
            .any(|r| r.id == "M_SKIP_CP_fence_old" && matches!(r.status, MutantStatus::Killed { .. })),
        "skipping @fence_old MUST be killed by INV_S1: {:?}",
        rep.results
    );
    assert!(
        rep.results
            .iter()
            .any(|r| r.id == "M_AMB_AS_OK_start_target" && matches!(r.status, MutantStatus::Killed { .. })),
        "optimistic Ambiguous on @start_target MUST be killed by INV_S2: {:?}",
        rep.results
    );

    // 2. Anti-vacuity: a trivially-true vacuous invariant kills 0% of mutants!
    let vacuous_src = r#"
module vacuous_test version 1
type Phase = enum { Idle, Done, Failed }
state S { phase: Phase = Idle }
effects {
  mutating work() -> ();
}
invariant INV_VACUOUS "Always true placeholder" {
  phase == phase
}
flow run() requires phase == Idle {
  @step1
  perform work() on {
    Rejected | Ambiguous => { phase = Failed; return Err("fail"); }
  };
  phase = Done;
}
"#;
    let (_, vrep) = mutate_source(vacuous_src, &CheckConfig::default()).expect("vacuous mutates");
    assert!(vrep.total_mutants >= 2);
    assert_eq!(
        vrep.killed, 0,
        "vacuous invariant must kill 0 mutants, exposing weak spec: {:?}",
        vrep.results
    );
    assert_eq!(vrep.mutation_score_pct(), 0);
    assert_eq!(vrep.equivalent, 0, "real non-equivalent mutants must not be marked equivalent");
}

#[test]
fn test_spec_mutation_detects_bisimilar_equivalent_mutants_fail_closed() {
    // 1. Redundant `requires armed == true` (armed is invariant true) is strongly bisimilar
    //    to baseline, while `@step1` mutants remain killed by `INV_ACTIVE_DONE` -> 100% score!
    let src = r#"
module equiv_mutant_test version 1
type Phase = enum { Idle, Active }
state S { phase: Phase = Idle, armed: bool = true, done: bool = false }
effects {
  mutating work() -> () apply { done = true; };
}
invariant INV_ACTIVE_DONE "Active implies work applied" {
  !(phase == Active) || done
}
flow trigger() requires armed == true {
  @step1
  perform work() on {
    Rejected | Ambiguous => { phase = Idle; return Err("fail"); }
  };
  phase = Active;
}
"#;
    let (_, rep) = mutate_source(src, &CheckConfig::default()).expect("mutate succeeds");
    assert!(
        rep.results.iter().any(|r| r.id == "M_DROP_REQ_trigger"
            && matches!(r.status, MutantStatus::Equivalent { pairs_explored } if pairs_explored > 0)),
        "redundant requires guard must be classified Equivalent via strong bisimulation: {:?}",
        rep.results
    );
    assert!(
        rep.results
            .iter()
            .any(|r| r.id == "M_SKIP_CP_step1" && matches!(r.status, MutantStatus::Killed { .. })),
        "skipping mutating checkpoint @step1 must still be killed by INV_ACTIVE_DONE: {:?}",
        rep.results
    );
    assert!(
        rep.results
            .iter()
            .any(|r| r.id == "M_AMB_AS_OK_step1" && matches!(r.status, MutantStatus::Killed { .. })),
        "optimistic Ambiguous on @step1 must still be killed by INV_ACTIVE_DONE: {:?}",
        rep.results
    );
    assert_eq!(rep.equivalent, 1);
    assert_eq!(rep.killed, 2);
    assert_eq!(rep.survived, 0);
    assert_eq!(rep.effective_mutants(), 2);
    assert_eq!(
        rep.mutation_score_pct(),
        100,
        "score must exclude proven equivalent mutants from denominator: {:?}",
        rep
    );

    // 2. Syntactically distinct but semantically identical `Ambiguous` branch (`armed = true`
    //    is a no-op because `armed` is always true) is also proven Equivalent via bisimulation.
    let amb_equiv_src = r#"
module amb_equiv_test version 1
type Phase = enum { Idle, Active }
state S { phase: Phase = Idle, armed: bool = true }
effects {
  mutating ping() -> ();
}
invariant INV_ARMED "armed stays true" { armed == true }
flow reset() {
  @ping_cp
  perform ping() on {
    Rejected => { phase = Idle; return Err("rej"); }
    Ambiguous => { armed = true; phase = Idle; }
  };
  phase = Idle;
}
"#;
    let (_, arep) = mutate_source(amb_equiv_src, &CheckConfig::default()).expect("amb mutate");
    assert!(
        arep.results.iter().any(|r| r.id == "M_AMB_AS_OK_ping_cp"
            && matches!(r.status, MutantStatus::Equivalent { pairs_explored } if pairs_explored > 0)),
        "semantically identical Ambiguous branch must be classified Equivalent: {:?}",
        arep.results
    );
    // Skipping `@ping_cp` removes the suspension step/event, so strong bisimulation conservatively
    // refuses to classify it Equivalent (stays Survived).
    assert!(
        arep.results
            .iter()
            .any(|r| r.id == "M_SKIP_CP_ping_cp" && r.status == MutantStatus::Survived),
        "step-dropping SkipCheckpoint must remain Survived under strong bisimulation: {:?}",
        arep.results
    );

    // 3. Fail-closed under truncation: with max_states = 1, bisimulation truncates and MUST NOT
    //    falsely mark any mutant as Equivalent.
    let trunc_cfg = CheckConfig {
        max_states: 1,
        ..CheckConfig::default()
    };
    let (_, trunc_rep) = mutate_source(src, &trunc_cfg).expect("truncated mutate succeeds");
    assert_eq!(
        trunc_rep.equivalent, 0,
        "truncated BFS/bisimulation must fail closed and never emit Equivalent: {:?}",
        trunc_rep.results
    );
}

#[test]
fn test_dynamic_trace_mine_clusters_edges_and_infers_monotonic() {
    let spec = example_src("sandbox_migrate_v1.ilvm");
    let valid = example_src("runtime_trace_valid.jsonl");
    let fault = example_src("runtime_trace_ambiguous_abort.jsonl");
    let bad = example_src("runtime_trace_skipped_fence.jsonl");

    // 1. Conforming traces mine cleanly, infer `fence` as monotonic, and have 0 divergences
    let rep = trace_mine_from_traces(
        &[("valid.jsonl", &valid), ("fault.jsonl", &fault)],
        Some(&spec),
    )
    .expect("trace mine succeeds");
    assert_eq!(rep.total_traces, 2);
    assert_eq!(rep.total_events, 11);
    assert!(rep.observed_flows.contains("migrate"));
    assert!(rep.observed_effects.contains("fence_node"));
    assert!(rep.observed_effects.contains("start_on"));
    assert!(rep.monotonic_candidates.contains("fence"));
    assert!(rep.undocumented_divergences.is_empty());
    assert!(rep.mermaid_graph.contains("flowchart TD"));
    assert!(rep.scaffold_ilvm.contains("monotonic fence: u64"));

    // 2. Divergent trace surfaces undocumented divergence against spec
    let div_rep = trace_mine_from_traces(&[("bad.jsonl", &bad)], Some(&spec))
        .expect("trace mine reports divergence");
    assert_eq!(div_rep.undocumented_divergences.len(), 1);
    assert_eq!(
        div_rep.undocumented_divergences[0].1.code,
        "E_TRACE_EFFECT_MISMATCH"
    );
}

#[test]
fn test_cegis_counterexample_jsonl_roundtrip_and_dead_checkpoint_detection() {
    // 1. Counterexample exported by BFS replays directly into `validate_trace_from_source`
    // and reproduces the EXACT invariant failure on buggy spec!
    let buggy = example_src("sandbox_migrate_v1_buggy.ilvm");
    let (ir, rep) = check_source(&buggy, &CheckConfig::default()).expect("buggy checks");
    let cex = rep.violation.as_ref().expect("buggy violates INV_S1");
    let json_report = format_check_report_json(&ir, &rep);
    assert!(json_report.contains("\"status\": \"FAIL\""));
    assert!(json_report.contains("\"invariant_id\": \"INV_S1\""));
    assert!(json_report.contains("\"fix_hint\":"));

    let jsonl = counterexample_to_jsonl(cex, &ir);
    let (_, replay_rep) = validate_trace_from_source(&buggy, &jsonl).expect("cegis replay runs");
    let fail = replay_rep
        .failure
        .expect("CEGIS counterexample JSONL MUST reproduce invariant failure on buggy spec");
    assert_eq!(fail.code, "E_TRACE_INVARIANT");

    // 2. Anti-vacuity dead-checkpoint warning catches unreachable flow
    let dead_src = r#"
module dead_flow_test version 1
type Phase = enum { A, B }
state S { phase: Phase = A }
effects { mutating act() -> (); }
invariant INV_1 "trivial" { phase == A || phase == B }
flow unreachable() requires phase == B {
  @never_reached
  perform act() on {
    Rejected | Ambiguous => { return Err("e"); }
  };
}
"#;
    let (dead_ir, dead_rep) = check_source(dead_src, &CheckConfig::default()).expect("dead checks");
    assert!(dead_rep.is_ok());
    assert_eq!(
        dead_rep.unreachable_checkpoints(&dead_ir),
        vec!["never_reached".to_string()]
    );

    // 3. Compact grammar card stays concise (< 2000 bytes / ~400 tokens)
    let card = compact_grammar_card();
    assert!(card.len() < 2000);
    assert!(card.contains("monotonic"));
    assert!(card.contains("Ambiguous"));
}

#[test]
fn test_graph_lint_implicit_state_discovery_mutex_groups_deadlock_and_complexity() {
    use ilvm_core::graph_lint::{GraphLintConfig, GraphLintKind, TraceConfidence};
    use ilvm_core::{lint_graph_source, sync_contract_sources};

    // 4 booleans = 16 Cartesian states, where {connecting, open, closing} are mutually exclusive
    // and reaching `open=true, has_timer=true` with no further transition out creates a deadlock!
    let src = r#"
module conn_fsm version 1

state Conn {
  connecting: bool = false,
  open: bool = false,
  closing: bool = false,
  has_timer: bool = false,
}

effects {
}

flow start() requires !connecting && !open && !closing {
  connecting = true;
  has_timer = true;
}

flow on_open() requires connecting {
  connecting = false;
  open = true;
}

flow close() requires connecting {
  connecting = false;
  closing = true;
  has_timer = false;
}
"#;

    let cfg = GraphLintConfig {
        max_states: 1024,
        max_u64_bound: 4,
        max_reachable_states: 2, // intentionally tight to verify STATE_SPACE_EXPLOSION
        max_ghost_ratio: 0.70,   // 16 cartesian vs 4 reachable = 75% ghost -> fires GHOST_STATE_RATIO
        ..GraphLintConfig::default()
    };

    let (_, analysis) = lint_graph_source(src, &cfg).expect("graph lint succeeds");
    assert_eq!(analysis.cartesian_states, 16);
    assert_eq!(analysis.reachable_idle_states, 4);
    assert!(analysis.ghost_state_ratio >= 0.74);

    // Must discover {closing, connecting, open} as a mutually exclusive flag clique -> enum folding!
    assert!(
        analysis
            .mutually_exclusive_groups
            .iter()
            .any(|g| g.contains(&"closing".to_string())
                && g.contains(&"connecting".to_string())
                && g.contains(&"open".to_string())),
        "expected mutex flag clique {{closing, connecting, open}}, got: {:?}",
        analysis.mutually_exclusive_groups
    );

    // Must emit STATE_SPACE_EXPLOSION, GHOST_STATE_RATIO, and EXACT DEADLOCK on open=true,has_timer=true
    assert!(
        analysis
            .violations
            .iter()
            .any(|v| v.kind == GraphLintKind::StateSpaceExplosion)
    );
    assert!(
        analysis
            .violations
            .iter()
            .any(|v| v.kind == GraphLintKind::GhostStateRatio)
    );
    let dl = analysis
        .violations
        .iter()
        .find(|v| v.kind == GraphLintKind::Deadlock)
        .expect("expected deadlock on wedged active state");
    assert_eq!(dl.confidence, TraceConfidence::Exact);
    assert!(dl.trace.len() >= 3);

    // Contract sync: identical passes with 0 drifts; adding a field triggers drift!
    let no_drift = sync_contract_sources(src, src).expect("sync same");
    assert!(no_drift.is_empty());

    let drifted_src = src.replace(
        "  has_timer: bool = false,",
        "  has_timer: bool = false,\n  extra_flag: bool = false,",
    );
    let drifts = sync_contract_sources(src, &drifted_src).expect("sync drifted");
    assert!(
        drifts.iter().any(|d| d.contains("extra_flag")),
        "expected drift mentioning extra_flag, got: {drifts:?}"
    );
}

#[test]
fn test_concurrency_multiframe_interleaving_catches_async_close_race() {
    let buggy = r#"
module async_close_race version 1

state Conn {
  closed: bool = false,
  has_conn: bool = false,
}

effects {
  mutating dial() -> ();
}

invariant INV_NO_ZOMBIE_CONN "A closed connection must never hold an open handle" {
  closed => !has_conn
}

flow connect() {
  if closed {
    return Err("closed");
  }
  @await_dial
  perform dial() on {
    Rejected  => { return Err("dial_failed"); }
    Ambiguous => { return Err("dial_cancelled"); }
  };
  // Bug: does not re-check `closed` after `.await`!
  has_conn = true;
}

flow close() {
  closed = true;
  has_conn = false;
}
"#;

    // Sequential check (max_concurrent_frames = 1): misses the concurrent async close race
    let (_, seq_rep) = check_source(buggy, &CheckConfig::default()).expect("seq check");
    assert!(seq_rep.is_ok(), "sequential BFS should pass");

    // Concurrent interleaving (max_concurrent_frames = 2): catches exact race!
    let conc_cfg = CheckConfig {
        max_concurrent_frames: 2,
        ..CheckConfig::default()
    };
    let (_, conc_rep) = check_source(buggy, &conc_cfg).expect("concurrent check");
    let cex = conc_rep
        .violation
        .expect("concurrent BFS must catch async close TOCTOU race!");
    assert_eq!(cex.invariant_id, "INV_NO_ZOMBIE_CONN");
    assert!(
        cex.trace
            .iter()
            .any(|s| s.event.contains("concurrent call close()")),
        "trace must show concurrent close() interleaving: {:?}",
        cex.trace
    );

    // Fixed version: re-check `closed` after `.await` -> passes even at concurrency=2!
    let fixed = buggy.replace(
        "  has_conn = true;",
        "  if !closed {\n    has_conn = true;\n  }",
    );
    let (_, fixed_rep) = check_source(&fixed, &conc_cfg).expect("fixed concurrent check");
    assert!(
        fixed_rep.is_ok(),
        "fixed async spec must pass at concurrency=2, got: {:?}",
        fixed_rep.violation
    );
}

#[test]
fn test_tarjan_scc_liveness_eventually_leads_to_and_livelock_trap() {
    // 1. Safe retry protocol: Rejected/Ambiguous retries, Ok reaches Done -> SF-Liveness PASSES!
    let safe_retry = r#"
module retry_ok version 1

type Phase = enum { Idle, Working, Done }

state Job {
  phase: Phase = Idle,
}

effects {
  mutating step_io() -> ();
}

eventually LIVE_FINISH "Once Working, job eventually reaches Done under fair progress" {
  phase == Working ~> phase == Done
}

flow run() requires phase == Idle || phase == Working {
  phase = Working;
  @do_io
  perform step_io() on {
    Rejected  => { return Err("retryable"); }
    Ambiguous => { return Err("ambiguous"); }
  };
  phase = Done;
}
"#;
    let (_, ok_rep) = check_source(safe_retry, &CheckConfig::default()).expect("safe liveness");
    assert!(
        ok_rep.is_ok(),
        "safe retry protocol must satisfy SF-liveness, got: {:?}",
        ok_rep.liveness_violation
    );

    // 2. Buggy livelock cycle (ErrA <-> ErrB with zero path to Done) -> LIVENESS_LIVELOCK!
    let buggy_livelock = r#"
module livelock_cycle version 1

type Phase = enum { Init, ErrA, ErrB, Done }

state Machine {
  phase: Phase = Init,
}

effects {
  readonly noop() -> ();
}

eventually LIVE_CONVERGE "Machine eventually reaches Done" {
  phase == Done
}

flow enter_err() requires phase == Init {
  phase = ErrA;
}

flow bounce_a() requires phase == ErrA {
  phase = ErrB;
}

flow bounce_b() requires phase == ErrB {
  phase = ErrA;
}

flow finish() requires phase == Init {
  phase = Done;
}
"#;
    let (_, lv_rep) = check_source(buggy_livelock, &CheckConfig::default()).expect("livelock check");
    let lv = lv_rep
        .liveness_violation
        .expect("Tarjan SCC must detect livelock cycle ErrA <-> ErrB!");
    assert_eq!(lv.property_id, "LIVE_CONVERGE");
    assert_eq!(lv.kind, "LIVENESS_LIVELOCK");
    assert!(!lv.stem.is_empty());
    assert!(
        lv.cycle.len() >= 2,
        "expected >=2 step cycle witness, got: {:?}",
        lv.cycle
    );

    // 3. Automatic `LIVELOCK_TRAP` SCC detection in `lint_graph_source` (no hand-written `eventually`!)
    use ilvm_core::graph_lint::{GraphLintConfig, GraphLintKind};
    use ilvm_core::lint_graph_source;
    let no_prop = buggy_livelock.replace(
        "eventually LIVE_CONVERGE \"Machine eventually reaches Done\" {\n  phase == Done\n}\n",
        "",
    );
    let (_, analysis) =
        lint_graph_source(&no_prop, &GraphLintConfig::default()).expect("graph lint livelock");
    assert!(
        analysis
            .violations
            .iter()
            .any(|v| v.kind == GraphLintKind::LivelockTrap),
        "expected automatic LIVELOCK_TRAP SCC violation, got: {:?}",
        analysis.violations
    );

    // 4. Buggy deadlock sink (Stuck with 0 outgoing edges, !Done) -> LIVENESS_DEADLOCK!
    let buggy_stall = r#"
module stall_deadlock version 1

type Phase = enum { Init, Stuck, Done }

state Machine {
  phase: Phase = Init,
}

effects {
  readonly noop() -> ();
}

eventually LIVE_NO_STALL "Machine never stalls before Done" {
  phase == Done
}

flow wedge() requires phase == Init {
  phase = Stuck;
}

flow ok() requires phase == Init {
  phase = Done;
}
"#;
    let (_, dl_rep) = check_source(buggy_stall, &CheckConfig::default()).expect("stall liveness");
    let lv_dl = dl_rep
        .liveness_violation
        .expect("Tarjan SCC must detect deadlock sink Stuck!");
    assert_eq!(lv_dl.kind, "LIVENESS_DEADLOCK");
    assert!(lv_dl.cycle.is_empty());
}

#[test]
fn test_native_seeded_dst_reproducibility_and_deep_bug_discovery() {
    let deep_bug = r#"
module deep_counter version 1

state Counter {
  monotonic n: u64 = 0,
  boom: bool = false,
}

effects {
  readonly noop() -> ();
}

invariant INV_NO_BOOM "Must never trigger boom" {
  !boom
}

flow step() {
  if n == 4 {
    boom = true;
  } else {
    n = n + 1;
  }
}
"#;

    // Truncate BFS early at max_states=3 so BFS cannot reach n=4 -> boom=true;
    // seeded native DST must catch it deterministically!
    let cfg = CheckConfig {
        max_states: 3,
        max_u64_bound: 8,
        dst_seed: Some(0xdead_beef_cafe_1234),
        dst_trials: 32,
        dst_max_steps: 16,
        ..CheckConfig::default()
    };
    let (_, r1) = check_source(deep_bug, &cfg).expect("dst run 1");
    let (_, r2) = check_source(deep_bug, &cfg).expect("dst run 2");
    assert!(r1.truncated, "BFS should have truncated at max_states=3");
    assert!(r1.dst_runs >= 1 && r1.dst_steps >= 5);
    let c1 = r1.violation.expect("seeded DST must find deep bug at n==4");
    let c2 = r2.violation.expect("seeded DST run 2 must also find bug");
    assert_eq!(c1.invariant_id, "INV_NO_BOOM");
    assert_eq!(c1.trace, c2.trace, "identical seed must yield byte-identical DST trace");
}
