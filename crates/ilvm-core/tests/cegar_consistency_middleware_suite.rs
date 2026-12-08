//! Core Engineering Test Suite (Iterative CEGAR, Consistency Checker & Middleware Presets):
//! 1. Iterative CEGAR Trace-Abstraction Refinement (`M × A_{¬Π}`): unmasking deeper real bugs behind
//!    shorter spurious `SYMBOLIC` paths (even across merged abstract intermediate states).
//! 2. Axiomatic Consistency Checker (`consistency.rs`: Adya `G0`/`G1a`/`G1b`/`G1c`/`G-SI`/`G2-item` + Viotti-Vukolić `RYW`/`MR`/`MW`/`WFR`/`Causal`/`Sequential`/`Linearizable`) & Abstract Middleware Presets (`middleware.rs` + live `rustc` execution of Consistency-Typed Ports TCK).

use std::process::Command;

use ilvm_core::checker::{CheckConfig, check_module};
use ilvm_core::compile_source;
use ilvm_core::consistency::{
    ConsistencyModel, check_consistency, parse_history_jsonl,
};
use ilvm_core::graph_lint::{
    GraphLintConfig, TraceConfidence, analyze_state_graph, lift_cegar_refinement_rule,
};
use ilvm_core::middleware::{
    MiddlewarePreset, emit_middleware_port_rust, emit_middleware_preset_ilvm,
};

// ===========================================================================
// INV-ILVM-40: Iterative CEGAR Trace-Abstraction Refinement (`M × A_{¬Π}`)
// ===========================================================================

#[test]
fn test_cegar_trace_abstraction_refinement_unmasks_deeper_real_bug() {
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
fn test_axiomatic_consistency_adya_dsg_viotti_vukolic_and_middleware_presets() {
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

    // 3. Adya G1a (Aborted Read) & G1b (Intermediate Read) & G0 (Dirty Write)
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
    let tmp = std::env::temp_dir().join(format!("ilvm_mw_port_{}", std::process::id()));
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
