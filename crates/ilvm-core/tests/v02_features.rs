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
