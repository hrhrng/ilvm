//! Phase 5 — v1.0 Core Formal Verification Test Suite (`INV-ILVM-39` .. `INV-ILVM-42`):
//! 1. De Bruijn Certifying Model Checker (`cert.rs`): Safety Inductive Closure, Deductive Liveness
//!    (`None` DAG rank / `Weak` continuous strata / `Strong` Streett Deduction Tree), Bisimulation /
//!    Abadi-Lamport Refinement certificates, JSON round-trip, and 6 anti-vacuity red-team tamper tests.
//! 2. True CEGAR Trace-Abstraction Refinement (`M × A_{¬Π}`): unmasking deeper real bugs behind
//!    shorter spurious `SYMBOLIC` paths (even across merged abstract intermediate states).
//! 3. Axiomatic Consistency Checker (`consistency.rs`: Adya `G0`/`G1a`/`G1b`/`G1c`/`G-SI`/`G2-item` + Viotti-Vukolić `RYW`/`MR`/`MW`/`WFR`/`Causal`/`Sequential`/`Linearizable`) & Abstract Middleware Presets (`middleware.rs` + live `rustc` execution of Consistency-Typed Ports TCK).
//! 4. Direct `FlowIR -> SMT-LIB 2.6` Backend (`emit/smt.rs`) + Emerson-Kahlon Cutoff Certifier (`cutoff.rs`).

use std::collections::BTreeMap;
use std::process::Command;

use ilvm_core::ast::FairnessMode;
use ilvm_core::cert::{
    LivenessWitness, compute_bisim_cert_digest, compute_model_cert_digest,
    format_bisim_certificate_json, format_model_certificate_json, generate_bisim_certificate,
    generate_model_check_certificate, parse_bisim_certificate_json, parse_model_certificate_json,
    verify_bisim_certificate, verify_model_check_certificate,
};
use ilvm_core::checker::{CheckConfig, check_module};
use ilvm_core::compile_source;
use ilvm_core::consistency::{
    ConsistencyModel, check_consistency, parse_history_jsonl,
};
use ilvm_core::cutoff::{CutoffClass, analyze_cluster_cutoff};
use ilvm_core::emit::smt::{
    SmtEmitOptions, SmtQueryMode, emit_smt_with_options, validate_smtlib2_syntax,
};
use ilvm_core::emit::{Target, emit_target};
use ilvm_core::graph_lint::{
    GraphLintConfig, TraceConfidence, analyze_state_graph, lift_cegar_refinement_rule,
};
use ilvm_core::hyper::{EquivLens, EquivalenceMode, HyperConfig};
use ilvm_core::middleware::{
    MiddlewarePreset, emit_middleware_port_rust, emit_middleware_preset_ilvm,
};

const SANDBOX_V1: &str = include_str!("../../../examples/sandbox_migrate_v1.ilvm");
const SANDBOX_V1_BUGGY: &str = include_str!("../../../examples/sandbox_migrate_v1_buggy.ilvm");
const QUORUM_EC: &str = include_str!("../../../examples/quorum_ec_write.ilvm");
const CODEX_AGENT: &str = include_str!("../../../examples/codex_agent_harness.ilvm");
const LIVENESS_RETRY_OK: &str = include_str!("../../../examples/liveness_retry_ok.ilvm");
const LIVENESS_LIVELOCK: &str = include_str!("../../../examples/liveness_livelock_buggy.ilvm");
const MINIO_EC: &str = include_str!("../../../examples/minio_ec_quorum_heal.ilvm");
const RAY_PLASMA: &str = include_str!("../../../examples/ray_plasma_lifecycle.ilvm");
const RAFT_CLUSTER: &str = include_str!("../../../examples/distributed_leader_lease.ilvm");
const CEGAR_SPEC: &str = include_str!("../../../spec/cegar_verifier.ilvm");

// ===========================================================================
// INV-ILVM-39: De Bruijn Certifying Model Checker (Safety + Liveness + Bisim)
// ===========================================================================

#[test]
fn test_v10_debruijn_certifying_model_checker_safety_liveness_bisim_and_tamper_rejection() {
    // 1. Positive round-trip across diverse non-clipped specs (Safety + SF Streett Liveness + Quorum + Self-Hosted CEGAR)
    let bounded_quorum_spec = r#"
module bounded_quorum_cert version 1
type Disk = enum { DiskA, DiskB, DiskC }
type WritePhase = enum { Idle, Writing, Committed, NeedsHeal }
state EcObj {
  phase: WritePhase = Idle,
  written: set<Disk> = {},
}
effects {
  mutating write_shard(d: Disk) -> () apply { written.insert(d); };
  mutating heal_shards() -> () apply { written = {}; };
}
invariant INV_QUORUM "committed has >= 2 shards" { phase == Committed => written.len() >= 2 }
invariant INV_CLEAN_IDLE "idle has 0 shards" { phase == Idle => written.len() == 0 }
eventually LIVE_HEAL "NeedsHeal returns to Idle" { phase == NeedsHeal ~> phase == Idle }
flow put() requires phase == Idle {
  phase = Writing;
  @ec_put
  quorum(2 of 3) {
    perform write_shard(DiskA);
    perform write_shard(DiskB);
    perform write_shard(DiskC);
  } on {
    QuorumMet => { phase = Committed; return Ok(); }
    QuorumFailed | Ambiguous => { phase = NeedsHeal; return Err("heal"); }
  };
}
flow heal() requires phase == NeedsHeal {
  @ec_heal
  perform heal_shards() on {
    Rejected | Ambiguous => { return Err("retry"); }
  };
  phase = Idle;
}
"#;
    for (name, src, fairness) in [
        ("sandbox_migrate_v1", SANDBOX_V1, FairnessMode::Strong),
        ("bounded_quorum_cert", bounded_quorum_spec, FairnessMode::Strong),
        ("liveness_retry_ok", LIVENESS_RETRY_OK, FairnessMode::Strong),
        ("cegar_verifier", CEGAR_SPEC, FairnessMode::Strong),
    ] {
        let ir = compile_source(src).expect(name);
        let cfg = CheckConfig {
            fairness,
            ..CheckConfig::default()
        };
        let cert = generate_model_check_certificate(&ir, &cfg)
            .unwrap_or_else(|e| panic!("failed to generate cert for {name}: {e}"));
        let json = format_model_certificate_json(&cert);
        let parsed = parse_model_certificate_json(&json)
            .unwrap_or_else(|e| panic!("JSON round-trip parse failed for {name}: {e}"));
        assert_eq!(cert, parsed, "lossless JSON round-trip for {name}");

        let rep = verify_model_check_certificate(&ir, &parsed)
            .unwrap_or_else(|e| panic!("kernel errored on {name}: {e}"));
        assert!(
            rep.is_ok(),
            "De Bruijn kernel must accept valid cert for {name}, errors={:?}",
            rep.errors
        );
        assert!(rep.digest_matches);
        assert_eq!(rep.states_checked, cert.states.len());
        assert_eq!(rep.liveness_checked, ir.liveness.len());
    }

    // 2. Unfair (`FairnessMode::None` DAG Rank) & Weak Fairness (`FairnessMode::Weak`) certs
    let dag_spec = r#"
module countdown_unfair version 1
state S { n: u64 = 2, done: bool = false }
effects {}
invariant INV_LE2 "n <= 2" { n <= 2 }
eventually unfair LIVE_DONE "reaches done without fairness" { !done ~> done }
flow dec() requires !done {
  if n > 0 { n = n - 1; return Ok(); }
  else { done = true; return Ok(); }
}
"#;
    let dag_ir = compile_source(dag_spec).expect("compile dag");
    let dag_cert = generate_model_check_certificate(&dag_ir, &CheckConfig::default())
        .expect("cert dag");
    assert!(matches!(
        dag_cert.liveness[0].witness,
        LivenessWitness::UnfairDagRank(_)
    ));
    let dag_rep = verify_model_check_certificate(&dag_ir, &dag_cert).expect("verify dag");
    assert!(dag_rep.is_ok(), "DAG rank cert must pass: {:?}", dag_rep.errors);

    // 3. Anti-Vacuity Red-Team Tampering Attacks (EVEN WHEN ATTACKER RECOMPUTES DIGEST!)
    let retry_ir = compile_source(LIVENESS_RETRY_OK).expect("retry");
    let valid_retry =
        generate_model_check_certificate(&retry_ir, &CheckConfig::default()).expect("cert retry");

    // Attack 3a: Corrupt JSON digest without recomputing -> E_CERT_DIGEST_MISMATCH
    let mut bad_digest = valid_retry.clone();
    bad_digest.digest = "fnv1a64:0000000000000000".to_string();
    let r = verify_model_check_certificate(&retry_ir, &bad_digest).unwrap();
    assert!(!r.is_ok() && r.errors.iter().any(|e| e.contains("E_CERT_DIGEST_MISMATCH")));

    // Attack 3b: Drop 1 reachable state + recompute digest -> E_CERT_CLOSURE_BROKEN
    let mut dropped_state = valid_retry.clone();
    dropped_state.states.pop();
    dropped_state.digest = compute_model_cert_digest(&dropped_state);
    let r = verify_model_check_certificate(&retry_ir, &dropped_state).unwrap();
    assert!(
        !r.is_ok() && r.errors.iter().any(|e| e.contains("E_CERT_CLOSURE_BROKEN")),
        "dropping a reachable state must break inductive closure: {:?}",
        r.errors
    );

    // Attack 3c: Drop initial state s0 + recompute digest -> E_CERT_MISSING_INIT
    let mut dropped_init = valid_retry.clone();
    dropped_init.states.remove(0);
    dropped_init.digest = compute_model_cert_digest(&dropped_init);
    let r = verify_model_check_certificate(&retry_ir, &dropped_init).unwrap();
    assert!(
        !r.is_ok() && r.errors.iter().any(|e| e.contains("E_CERT_MISSING_INIT")),
        "dropping s0 must fail kernel: {:?}",
        r.errors
    );

    // Attack 3d: Downgrade SF-only Streett certificate to Weak Fairness + recompute digest
    let mut forged_wf = valid_retry.clone();
    forged_wf.default_fairness = FairnessMode::Weak;
    forged_wf.liveness[0].fairness = FairnessMode::Weak;
    forged_wf.digest = compute_model_cert_digest(&forged_wf);
    let r = verify_model_check_certificate(&retry_ir, &forged_wf).unwrap();
    assert!(
        !r.is_ok() && r.errors.iter().any(|e| e.contains("E_CERT_WF_NOT_CONTINUOUS")),
        "SF-only proof must NEVER pass Weak Fairness kernel check: {:?}",
        r.errors
    );

    // Attack 3e: Forge an adversarial fault (`-> Rejected`) as helpful_action + recompute digest
    let mut forged_adv = valid_retry.clone();
    if let LivenessWitness::StreettForest(ref mut nodes) = forged_adv.liveness[0].witness {
        nodes[0].helpful_action = "@write_item -> Rejected".to_string();
    }
    forged_adv.digest = compute_model_cert_digest(&forged_adv);
    let r = verify_model_check_certificate(&retry_ir, &forged_adv).unwrap();
    assert!(
        !r.is_ok() && r.errors.iter().any(|e| e.contains("E_CERT_STREETT_NON_FAIR_ACTION")),
        "adversarial fault must NEVER be accepted as fair helpful_action: {:?}",
        r.errors
    );

    // Attack 3f: Fail-Closed refusal on unsafe, livelock, truncated, or u64_bound_clipped specs
    let buggy_ir = compile_source(SANDBOX_V1_BUGGY).unwrap();
    assert!(generate_model_check_certificate(&buggy_ir, &CheckConfig::default()).is_err());

    let livelock_ir = compile_source(LIVENESS_LIVELOCK).unwrap();
    assert!(generate_model_check_certificate(&livelock_ir, &CheckConfig::default()).is_err());

    let trunc_cfg = CheckConfig {
        max_states: 2,
        ..CheckConfig::default()
    };
    let sb_ir = compile_source(SANDBOX_V1).unwrap();
    assert!(generate_model_check_certificate(&sb_ir, &trunc_cfg).is_err());

    let wild_clipped_spec = r#"
module wild_clip version 1
state S { cnt: u64 = 0 }
effects {}
invariant INV_LE2 "cnt <= 2" { cnt <= 2 }
flow inc() { cnt = cnt + 1; return Ok(); }
"#;
    // Also verify `quorum_ec_write` (unbounded `write_epoch = write_epoch + 1`) cleanly FAILS CLOSED
    // with `E_CERT_U64_CLIPPED` rather than issuing a false bounded finite-closure certificate!
    let q_ir = compile_source(QUORUM_EC).unwrap();
    let q_err = generate_model_check_certificate(&q_ir, &CheckConfig::default())
        .expect_err("quorum_ec_write has unbounded growing write_epoch and must refuse bounded cert");
    assert_eq!(q_err.code, "E_CERT_U64_CLIPPED");

    let wild_ir = compile_source(wild_clipped_spec).unwrap();
    let clip_cfg = CheckConfig {
        max_u64_bound: 2,
        ..CheckConfig::default()
    };
    assert!(
        generate_model_check_certificate(&wild_ir, &clip_cfg).is_err(),
        "must fail closed on u64_bound_clipped (WILD-0005 defense)"
    );

    // 4. Stutter-Invariant Bisimulation Certificate (`BisimCertificate`) + Tamper Rejection
    let left_src = r#"
module ref_left version 1
state S { open: bool = false, closed: bool = false }
effects { mutating io_open() -> (); }
flow start() requires !open && !closed {
  @open_io perform io_open() on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  open = true;
  return Ok();
}
flow close() requires !closed {
  open = false;
  closed = true;
  return Ok();
}
"#;
    let right_src = r#"
module opt_right version 1
type Mode = enum { Idle, Open, Closed }
state S { mode: Mode = Idle }
effects { mutating io_open() -> (); }
flow start() requires mode == Idle {
  @open_io perform io_open() on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  mode = Open;
  return Ok();
}
flow close() requires mode != Closed {
  mode = Closed;
  return Ok();
}
"#;
    let left_ir = compile_source(left_src).unwrap();
    let right_ir = compile_source(right_src).unwrap();
    let mut right_projs = BTreeMap::new();
    right_projs.insert("open".to_string(), "mode == Open".to_string());
    right_projs.insert("closed".to_string(), "mode == Closed".to_string());
    let lens = EquivLens {
        right_projections: right_projs,
        mode: EquivalenceMode::Bisim,
        stutter_invariant: true,
        ..EquivLens::default()
    };
    let bcert = generate_bisim_certificate(&left_ir, &right_ir, &lens, &HyperConfig::default())
        .expect("generate bisim cert");
    let bjson = format_bisim_certificate_json(&bcert);
    let bparsed = parse_bisim_certificate_json(&bjson).expect("parse bisim cert");
    assert_eq!(bcert, bparsed);
    let brep = verify_bisim_certificate(&left_ir, &right_ir, &bparsed).expect("verify bisim");
    assert!(brep.is_ok(), "valid bisim cert must pass: {:?}", brep.errors);

    // Tamper bisim cert: drop a pair + recompute digest -> kernel MUST reject!
    let mut tampered_b = bparsed.clone();
    tampered_b.pairs.pop();
    tampered_b.digest = compute_bisim_cert_digest(&tampered_b);
    let bad_brep = verify_bisim_certificate(&left_ir, &right_ir, &tampered_b).unwrap();
    assert!(
        !bad_brep.is_ok(),
        "dropping a pair from bisim relation R must be rejected by De Bruijn kernel"
    );
}

// ===========================================================================
// INV-ILVM-40: True CEGAR Trace-Abstraction Refinement (`M × A_{¬Π}`)
// ===========================================================================

#[test]
fn test_v10_cegar_trace_abstraction_refinement_unmasks_deeper_real_bug() {
    // Models a class where BOTH a depth-2 SYMBOLIC path AND a depth-3 EXACT path violate
    // `INV_TEARDOWN_CLEAN` AND even share the same intermediate abstract state (`armed=true`)!
    let spec = r#"
module dual_path_cegar version 1
state S {
  has_handle: bool = false,
  armed: bool = false,
  closed: bool = false,
}
effects {}
invariant INV_TEARDOWN_CLEAN "closed requires !has_handle" {
  closed => !has_handle
}
flow open() requires !closed {
  has_handle = true;
  return Ok();
}
flow spurious_fast_close(cond_0: bool) requires !closed {
  if cond_0 {
    closed = true;
  }
  return Ok();
}
flow arm_shutdown() requires !closed && has_handle {
  armed = true;
  return Ok();
}
flow real_slow_close() requires armed && !closed {
  closed = true;
  return Ok();
}
"#;
    let ir = compile_source(spec).expect("compile dual_path_cegar");

    // Loop Trace-Abstraction CEGAR (`M × A_{¬Π}`) refuting every spurious SYMBOLIC trace
    // until the genuine EXACT deeper bug `real_slow_close` is unmasked!
    let mut cfg = GraphLintConfig::default();
    let mut iters = 0usize;
    let unmasked = loop {
        iters += 1;
        assert!(iters <= 4, "CEGAR must converge within 4 iterations");
        let rep = analyze_state_graph(&ir, &cfg).expect("cegar bfs");
        let v = rep
            .violations
            .iter()
            .find(|v| v.id == "INV_TEARDOWN_CLEAN")
            .expect("must keep finding INV_TEARDOWN_CLEAN until real bug is unmasked")
            .clone();
        if v.confidence == TraceConfidence::Exact {
            break v;
        }
        assert!(
            v.trace
                .iter()
                .any(|s| s.event.contains("spurious_fast_close(true)")),
            "every refuted symbolic trace must be spurious_fast_close: {:?}",
            v.trace
        );
        let rule = lift_cegar_refinement_rule(&v).expect("lift symbolic rule");
        cfg.cegar_refinements.push(rule);
    };
    assert!(iters >= 2, "must have refined at least 1 spurious trace first");
    assert!(
        unmasked
            .trace
            .iter()
            .any(|s| s.event.contains("real_slow_close")),
        "CEGAR must unmask real_slow_close: {:?}",
        unmasked.trace
    );

    // Anti-Vacuity: `lift_cegar_refinement_rule` MUST refuse to refute an EXACT violation!
    assert!(
        lift_cegar_refinement_rule(&unmasked).is_none(),
        "INV_CEGAR_EXACT_NEVER_REFUTED: EXACT traces must never be lifted/pruned"
    );
}

// ===========================================================================
// INV-ILVM-41: Axiomatic Consistency Checker + Middleware Presets + Live Rust Port TCK
// ===========================================================================

#[test]
fn test_v10_axiomatic_consistency_adya_dsg_viotti_vukolic_and_middleware_presets() {
    // 1. Adya G2-item Write Skew: ALLOWED under SI, FORBIDDEN under SER!
    let write_skew_jsonl = r#"
{"init": {"x": "1", "y": "1"}}
{"tx": "T1", "status": "committed", "ops": [{"kind": "read", "key": "x", "value": "1"}, {"kind": "read", "key": "y", "value": "1"}, {"kind": "write", "key": "x", "value": "0"}]}
{"tx": "T2", "status": "committed", "ops": [{"kind": "read", "key": "x", "value": "1"}, {"kind": "read", "key": "y", "value": "1"}, {"kind": "write", "key": "y", "value": "0"}]}
"#;
    let ws_hist = parse_history_jsonl(write_skew_jsonl).expect("parse write skew");
    assert!(
        check_consistency(&ws_hist, ConsistencyModel::SnapshotIsolation).ok,
        "Write Skew (2 rw edges) is permitted under Snapshot Isolation"
    );
    let ser_rep = check_consistency(&ws_hist, ConsistencyModel::Serializable);
    assert!(!ser_rep.ok);
    assert_eq!(ser_rep.violations[0].anomaly, "G2-item");
    assert_eq!(ser_rep.violations[0].cycle.len(), 2);

    // 2. Adya G-SI Lost Update (`T1 -rw(x)-> T2 -ww(x)-> T1` / 1 rw edge): ALLOWED under RC, FORBIDDEN under SI & SER!
    let lost_update_jsonl = r#"
{"init": {"x": "0"}}
{"version_order": {"x": ["1", "2"]}}
{"tx": "T1", "status": "committed", "ops": [{"kind": "read", "key": "x", "value": "0"}, {"kind": "write", "key": "x", "value": "2"}]}
{"tx": "T2", "status": "committed", "ops": [{"kind": "read", "key": "x", "value": "0"}, {"kind": "write", "key": "x", "value": "1"}]}
"#;
    let lu_hist = parse_history_jsonl(lost_update_jsonl).expect("parse lost update");
    assert!(check_consistency(&lu_hist, ConsistencyModel::ReadCommitted).ok);
    let si_lu = check_consistency(&lu_hist, ConsistencyModel::SnapshotIsolation);
    assert!(!si_lu.ok, "Lost Update must fail Snapshot Isolation");
    assert_eq!(si_lu.violations[0].anomaly, "G-SI");

    // 3. Adya G1a (Aborted Read) & G1b (Intermediate Read) & G1c (Circular Info Flow) & G0 (Dirty Write)
    let g1a_hist = parse_history_jsonl(
        r#"
{"tx": "T1", "status": "aborted", "ops": [{"kind": "write", "key": "x", "value": "99"}]}
{"tx": "T2", "status": "committed", "ops": [{"kind": "read", "key": "x", "value": "99"}]}
"#,
    )
    .unwrap();
    let g1a_rep = check_consistency(&g1a_hist, ConsistencyModel::ReadCommitted);
    assert!(!g1a_rep.ok && g1a_rep.violations[0].anomaly == "G1a");

    let g1b_hist = parse_history_jsonl(
        r#"
{"tx": "T1", "status": "committed", "ops": [{"kind": "write", "key": "x", "value": "1"}, {"kind": "write", "key": "x", "value": "2"}]}
{"tx": "T2", "status": "committed", "ops": [{"kind": "read", "key": "x", "value": "1"}]}
"#,
    )
    .unwrap();
    let g1b_rep = check_consistency(&g1b_hist, ConsistencyModel::ReadCommitted);
    assert!(!g1b_rep.ok && g1b_rep.violations[0].anomaly == "G1b");

    let g0_hist = parse_history_jsonl(
        r#"
{"version_order": {"x": ["1", "2"], "y": ["2", "1"]}}
{"tx": "T1", "status": "committed", "ops": [{"kind": "write", "key": "x", "value": "1"}, {"kind": "write", "key": "y", "value": "1"}]}
{"tx": "T2", "status": "committed", "ops": [{"kind": "write", "key": "x", "value": "2"}, {"kind": "write", "key": "y", "value": "2"}]}
"#,
    )
    .unwrap();
    let g0_rep = check_consistency(&g0_hist, ConsistencyModel::ReadUncommitted);
    assert!(!g0_rep.ok && g0_rep.violations[0].anomaly == "G0");

    // 4. Viotti-Vukolić Session Guarantees (RYW, MR, Causal) & Linearizability vs Sequential
    let ryw_bad = parse_history_jsonl(
        r#"
{"init": {"x": "0"}}
{"id": "w1", "session": "s1", "kind": "write", "key": "x", "value": "1", "start": 0, "end": 1}
{"id": "r1", "session": "s1", "kind": "read",  "key": "x", "value": "0", "start": 2, "end": 3}
"#,
    )
    .unwrap();
    assert!(!check_consistency(&ryw_bad, ConsistencyModel::ReadYourWrites).ok);

    let mr_bad = parse_history_jsonl(
        r#"
{"init": {"x": "0"}}
{"version_order": {"x": ["1", "2"]}}
{"id": "w1", "session": "s0", "kind": "write", "key": "x", "value": "1", "start": 0, "end": 1}
{"id": "w2", "session": "s0", "kind": "write", "key": "x", "value": "2", "start": 2, "end": 3}
{"id": "r1", "session": "s1", "kind": "read",  "key": "x", "value": "2", "start": 4, "end": 5}
{"id": "r2", "session": "s1", "kind": "read",  "key": "x", "value": "1", "start": 6, "end": 7}
"#,
    )
    .unwrap();
    assert!(!check_consistency(&mr_bad, ConsistencyModel::MonotonicReads).ok);

    // Real-time stale read across sessions: Sequential OK, Linearizable FAIL!
    let seq_not_lin = parse_history_jsonl(
        r#"
{"init": {"x": "0"}}
{"id": "w1", "session": "s1", "kind": "write", "key": "x", "value": "1", "start": 0, "end": 2}
{"id": "r1", "session": "s2", "kind": "read",  "key": "x", "value": "0", "start": 5, "end": 7}
"#,
    )
    .unwrap();
    let seq_res = check_consistency(&seq_not_lin, ConsistencyModel::Sequential);
    assert!(seq_res.ok && seq_res.witness_order.is_some());
    let lin_res = check_consistency(&seq_not_lin, ConsistencyModel::Linearizable);
    assert!(!lin_res.ok && lin_res.violations[0].anomaly == "NON_LINEARIZABLE");

    // Overlapping concurrent read/write IS Linearizable!
    let lin_ok = parse_history_jsonl(
        r#"
{"init": {"x": "0"}}
{"id": "w1", "session": "s1", "kind": "write", "key": "x", "value": "1", "start": 0, "end": 5}
{"id": "r1", "session": "s2", "kind": "read",  "key": "x", "value": "0", "start": 2, "end": 7}
"#,
    )
    .unwrap();
    let lin_ok_res = check_consistency(&lin_ok, ConsistencyModel::Linearizable);
    assert!(lin_ok_res.ok);
    assert_eq!(
        lin_ok_res.witness_order,
        Some(vec!["r1".to_string(), "w1".to_string()])
    );

    // 5. All 11 Abstract Middleware Environment Presets (Paired Buggy Weak vs Safe Strong/Fenced)
    let expected: &[(MiddlewarePreset, bool, Option<&str>)] = &[
        (MiddlewarePreset::StorageRcLostUpdate, false, Some("INV_NO_LOST_UPDATE")),
        (MiddlewarePreset::StorageSiLostUpdateSafe, true, None),
        (MiddlewarePreset::StorageSiWriteSkew, false, Some("INV_AT_LEAST_ONE_ON_CALL")),
        (MiddlewarePreset::StorageSerWriteSkewSafe, true, None),
        (MiddlewarePreset::StorageEventualStaleRead, false, Some("INV_READ_YOUR_WRITES")),
        (MiddlewarePreset::StorageLinearizableReadSafe, true, None),
        (MiddlewarePreset::CacheLookAsideUnfenced, false, Some("INV_CACHE_COHERENT")),
        (MiddlewarePreset::CacheLookAsideFenced, true, None),
        (MiddlewarePreset::QueueAtLeastOnceRaw, false, Some("INV_NO_DOUBLE_CHARGE")),
        (MiddlewarePreset::QueueAtLeastOnceIdempotent, true, None),
        (MiddlewarePreset::QueuePartitionFifo, true, None),
    ];
    for &(preset, expect_ok, expect_inv) in expected {
        let src = emit_middleware_preset_ilvm(preset);
        let ir = compile_source(src)
            .unwrap_or_else(|e| panic!("preset {} failed compile: {:?}", preset.as_str(), e));
        let rep = check_module(&ir, &CheckConfig::default())
            .unwrap_or_else(|e| panic!("preset {} check failed: {e}", preset.as_str()));
        assert_eq!(
            rep.is_ok(),
            expect_ok,
            "preset {} expected ok={expect_ok}, got {:?}",
            preset.as_str(),
            rep.violation
        );
        if let Some(inv_id) = expect_inv {
            assert_eq!(
                rep.violation.as_ref().map(|v| v.invariant_id.as_str()),
                Some(inv_id)
            );
        }
    }

    // 6. Live `rustc` Execution of Emitted Consistency-Typed Ports + GuardedPort + Conformance TCK
    let tmp = std::env::temp_dir().join(format!("ilvm_v10_mw_port_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let driver = format!(
        "{}\n\nfn main() {{\n\
         \x20 let mut weak = GuardedPort::new(AdversarialSiStorageStub::new(&[(\"doc_a\", 1), (\"doc_b\", 1)]));\n\
         \x20 let weak_res = verify_serializable_port_conformance(&mut weak);\n\
         \x20 assert!(weak_res.is_err(), \"SI stub must FAIL SER Write Skew TCK\");\n\
         \x20 assert!(weak_res.unwrap_err().contains(\"CONFORMANCE_FAIL_G2_ITEM_WRITE_SKEW\"));\n\
         \x20 let mut strong = GuardedPort::new(SerializableInMemoryStore::new(&[(\"doc_a\", 1), (\"doc_b\", 1)]));\n\
         \x20 verify_serializable_port_conformance(&mut strong).expect(\"SER store must PASS TCK\");\n\
         \x20 assert!(strong.aborts >= 1, \"GuardedPort must record SSI conflict abort\");\n\
         \x20 println!(\"LIVE_MW_PORT_TCK_PASS\");\n\
         }}\n",
        emit_middleware_port_rust()
    );
    let rs_path = tmp.join("mw_port_tck.rs");
    let bin_path = tmp.join("mw_port_tck");
    std::fs::write(&rs_path, driver).unwrap();
    let comp = Command::new("rustc")
        .args([
            "--edition=2024",
            rs_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("invoke rustc");
    assert!(
        comp.status.success(),
        "rustc failed on emitted middleware port:\n{}",
        String::from_utf8_lossy(&comp.stderr)
    );
    let run = Command::new(&bin_path).output().expect("run mw_port_tck");
    assert!(
        run.status.success()
            && String::from_utf8_lossy(&run.stdout).contains("LIVE_MW_PORT_TCK_PASS"),
        "live middleware port TCK failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

// ===========================================================================
// INV-ILVM-42: Direct FlowIR -> SMT-LIB 2.6 + Emerson-Kahlon Cutoff Certifier
// ===========================================================================

#[test]
fn test_v10_smtlib2_emitter_unbounded_kinduction_and_emerson_kahlon_cutoff() {
    // 1. SMT-LIB 2.6 emission across 6 authoritative specs + deterministic & syntax-valid
    assert_eq!(Target::parse("smt"), Some(Target::Smt));
    assert_eq!(Target::parse("smt2"), Some(Target::Smt));
    assert_eq!(Target::Smt.extension(), "smt2");

    for (name, src) in [
        ("sandbox_migrate_v1", SANDBOX_V1),
        ("quorum_ec_write", QUORUM_EC),
        ("codex_agent_harness", CODEX_AGENT),
        ("minio_ec_quorum_heal", MINIO_EC),
        ("ray_plasma_lifecycle", RAY_PLASMA),
        ("cegar_verifier", CEGAR_SPEC),
    ] {
        let ir = compile_source(src).expect(name);
        let smt1 = emit_target(&ir, Target::Smt);
        let smt2 = emit_target(&ir, Target::Smt);
        assert_eq!(smt1, smt2, "SMT-LIB 2.6 emission must be 100% deterministic");
        let forms = validate_smtlib2_syntax(&smt1)
            .unwrap_or_else(|e| panic!("SMT syntax error on {name}: {e}"));
        assert!(forms >= 10, "expected >=10 SMT forms for {name}, got {forms}");
        assert!(smt1.contains("(set-logic ALL)"));
        assert!(smt1.contains("(define-fun init_machine"));
        assert!(smt1.contains("(define-fun step_machine"));
        assert!(smt1.contains("(define-fun safety_inv"));
        assert!(smt1.contains("(define-fun calm_monotonic"));

        // Also validate BMC and CALM inductive query modes
        let bmc = emit_smt_with_options(
            &ir,
            &SmtEmitOptions {
                query: SmtQueryMode::Bmc { depth: 3 },
            },
        );
        validate_smtlib2_syntax(&bmc).expect("valid BMC SMT-LIB");
        assert!(bmc.contains("(declare-const m_3 Machine)"));

        let calm = emit_smt_with_options(
            &ir,
            &SmtEmitOptions {
                query: SmtQueryMode::CalmInductive,
            },
        );
        validate_smtlib2_syntax(&calm).expect("valid CALM SMT-LIB");
        assert!(calm.contains("(not (calm_monotonic c_0 c_1))"));
    }

    // 2. Emerson-Kahlon Parameterized Cutoff Static Certifier
    // 2a. Broadcast local-only `AllNodes` cluster -> certified cutoff c = 2
    let broadcast_local = r#"
module bcast_local version 1
state Node { ready: bool = false, notified: bool = false }
effects { mutating send_ready() -> (); }
flow announce() requires !ready {
  ready = true;
  @tx perform send_ready() on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  return Ok();
}
flow on_ready() {
  notified = true;
  return Ok();
}
cluster 2 {
  route broadcast send_ready -> on_ready;
  durable ready;
  all_nodes INV_LOCAL "trivial local check" { ready || !ready }
}
"#;
    let bl_ir = compile_source(broadcast_local).unwrap();
    let bl_cut = analyze_cluster_cutoff(&bl_ir).expect("cutoff cert");
    assert_eq!(bl_cut.class, CutoffClass::BroadcastLocal);
    assert_eq!(bl_cut.certified_cutoff_n, Some(2));
    assert!(bl_cut.certified_for_all_n);

    // 2b. Pairwise `Agreement` without vote-counting -> certified cutoff c = 3
    let pairwise_agree = r#"
module pair_agree version 1
type Val = enum { NoneVal, V1 }
state Node { decided: bool = false, val: Val = NoneVal }
effects { mutating send_val() -> (); }
flow decide() requires !decided {
  val = V1;
  decided = true;
  @tx perform send_val() on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  return Ok();
}
flow on_val() {
  if !decided { val = V1; decided = true; }
  return Ok();
}
cluster 3 {
  route broadcast send_val -> on_val;
  durable decided, val;
  agreement INV_AGREE "all decided nodes agree" { decided => val }
}
"#;
    let pa_ir = compile_source(pairwise_agree).unwrap();
    let pa_cut = analyze_cluster_cutoff(&pa_ir).expect("pairwise cutoff");
    assert_eq!(pa_cut.class, CutoffClass::PairwiseDisjunctive);
    assert_eq!(pa_cut.certified_cutoff_n, Some(3));
    assert!(pa_cut.certified_for_all_n);

    // 2c. 3-Node Raft Election (`distributed_leader_lease.ilvm`): vote-counting majority quorum
    //     MUST honestly fail closed with `QuorumParametricNoConstantCutoff`!
    let raft_ir = compile_source(RAFT_CLUSTER).unwrap();
    let raft_cut = analyze_cluster_cutoff(&raft_ir).expect("raft cutoff");
    assert_eq!(
        raft_cut.class,
        CutoffClass::QuorumParametricNoConstantCutoff
    );
    assert_eq!(raft_cut.certified_cutoff_n, None);
    assert!(!raft_cut.certified_for_all_n);
    assert!(raft_cut.recommendation.contains("--emit-lean-param"));
}
