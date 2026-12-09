//! Core Issue #6 Test Suite: True Predicate-Lifting CEGAR Refinement (`M ∧ ¬Π`)
//!
//! Proves:
//! 1. True Predicate-Lifting (`lift_cegar_predicate_rule`) prunes an infeasible symbolic branch
//!    across 16+ distinct prefixes in **1 single refinement step**, unmasking a deeper `EXACT` bug
//!    where legacy prefix-only CEGAR (`lift_cegar_refinement_rule`) exhausts `max_iters = 5`.
//! 2. Concrete `refuted_step=<k> flow=<name>` telemetry pinpoints the exact blocking symbolic step
//!    on multi-symbolic traces without over-pruning feasible earlier symbolic steps.
//! 3. `INV_CEGAR_EXACT_NEVER_REFUTED`: `lift_cegar_predicate_rule` never refutes an `EXACT` trace.

use ilvm_core::compile_source;
use ilvm_core::graph_lint::{
    GraphLintConfig, TraceConfidence, analyze_state_graph, lift_cegar_predicate_rule,
    lift_cegar_refinement_rule,
};

#[test]
fn test_predicate_lifting_prunes_exponential_prefixes_in_one_step() {
    // 4 orthogonal toggle flags produce 16 prefixes reaching `teardown_close(true)` (spurious),
    // while the real EXACT bug sits at depth 5 behind `open -> toggle_1 -> toggle_2 -> arm -> teardown_close(false)`.
    let spec = r#"
module pred_lift_exp version 1
state S {
  has_handle: bool = false,
  m1: bool = false,
  m2: bool = false,
  m3: bool = false,
  m4: bool = false,
  armed: bool = false,
  closed: bool = false,
}
effects {}
invariant INV_TEARDOWN_CLEAN "closed requires !has_handle" {
  closed => !has_handle
}
flow open() requires !closed && !has_handle {
  has_handle = true;
  return Ok();
}
flow toggle_1() requires !closed && has_handle && !m1 {
  m1 = true;
  return Ok();
}
flow toggle_2() requires !closed && has_handle && !m2 {
  m2 = true;
  return Ok();
}
flow toggle_3() requires !closed && has_handle && !m3 {
  m3 = true;
  return Ok();
}
flow toggle_4() requires !closed && has_handle && !m4 {
  m4 = true;
  return Ok();
}
flow arm() requires !closed && has_handle && m1 && m2 && !armed {
  armed = true;
  return Ok();
}
flow teardown_close(cond_0: bool) requires !closed {
  if cond_0 {
    closed = true;
    return Ok();
  }
  if armed {
    closed = true;
    return Ok();
  }
  closed = true;
  has_handle = false;
  return Ok();
}
"#;
    let ir = compile_source(spec).expect("compile pred_lift_exp");

    // 1. Legacy prefix-only CEGAR (`OFF`): exhausts max_iters = 5 blocking individual prefixes,
    //    NEVER unmasking the deeper EXACT bug!
    let mut prefix_cfg = GraphLintConfig::default();
    let mut prefix_found_exact = false;
    for _ in 0..5 {
        let rep = analyze_state_graph(&ir, &prefix_cfg).expect("prefix bfs");
        let v = rep
            .violations
            .iter()
            .find(|v| v.id == "INV_TEARDOWN_CLEAN")
            .expect("violation present");
        if v.confidence == TraceConfidence::Exact {
            prefix_found_exact = true;
            break;
        }
        let rule = lift_cegar_refinement_rule(v).expect("prefix rule");
        assert!(rule.predicate_guards.is_empty());
        prefix_cfg.cegar_refinements.push(rule);
    }
    assert!(
        !prefix_found_exact,
        "Legacy prefix-only CEGAR must fail to unmask the depth-5 real bug within 5 iterations"
    );

    // 2. True Predicate-Lifting CEGAR (`ON`): converges in **1 single refinement step**!
    let mut pred_cfg = GraphLintConfig::default();
    let rep1 = analyze_state_graph(&ir, &pred_cfg).expect("iter 1 bfs");
    let v1 = rep1
        .violations
        .iter()
        .find(|v| v.id == "INV_TEARDOWN_CLEAN")
        .expect("iter 1 violation");
    assert_eq!(v1.confidence, TraceConfidence::Symbolic);

    let rule = lift_cegar_predicate_rule(
        &ir,
        v1,
        Some("All concrete variants satisfied invariants (refuted_step=2 flow=teardown_close)"),
    )
    .expect("lifted predicate guard");
    assert_eq!(rule.predicate_guards.len(), 1);
    assert_eq!(rule.predicate_guards[0].flow_name, "teardown_close");
    assert_eq!(
        rule.predicate_guards[0].refuted_cond_bindings,
        vec![(0, true)]
    );
    pred_cfg.cegar_refinements.push(rule);

    let rep2 = analyze_state_graph(&ir, &pred_cfg).expect("iter 2 bfs");
    let v2 = rep2
        .violations
        .iter()
        .find(|v| v.id == "INV_TEARDOWN_CLEAN")
        .expect("iter 2 must unmask deeper real bug");
    // NOTE: `teardown_close` still declares `cond_0: bool`, so its trace contains
    // `teardown_close(false)` via `arm()` (the genuine deeper path that concrete execution confirms!).
    assert!(
        v2.trace.iter().any(|s| s.event.contains("call arm()")),
        "iter 2 must immediately jump across all 16 prefixes to the real `arm()` path: {:?}",
        v2.trace
    );
    assert!(
        v2.trace
            .iter()
            .any(|s| s.event.contains("call teardown_close(false)")),
        "iter 2 must take the non-refuted `cond_0 = false` branch: {:?}",
        v2.trace
    );
    assert!(
        !v2.trace
            .iter()
            .any(|s| s.event.contains("teardown_close(true)")),
        "refuted `teardown_close(true)` must be pruned across ALL prefixes: {:?}",
        v2.trace
    );
}

#[test]
fn test_predicate_lifting_respects_refuted_step_hint_and_never_refutes_exact() {
    let spec = r#"
module multi_sym_cegar version 1
state S {
  staged: bool = false,
  has_handle: bool = false,
  closed: bool = false,
}
effects {}
invariant INV_CLEAN "closed => !has_handle" {
  closed => !has_handle
}
flow step_a(cond_0: bool) requires !closed && !staged {
  if cond_0 {
    staged = true;
    has_handle = true;
  }
  return Ok();
}
flow step_b(cond_0: bool) requires !closed && staged {
  if cond_0 {
    closed = true;
    return Ok();
  }
  closed = true;
  has_handle = false;
  return Ok();
}
flow exact_leak() requires !closed && staged {
  closed = true;
  return Ok();
}
"#;
    let ir = compile_source(spec).expect("compile multi_sym_cegar");
    let mut cfg = GraphLintConfig::default();

    let rep1 = analyze_state_graph(&ir, &cfg).expect("iter 1");
    let v1 = rep1
        .violations
        .iter()
        .find(|v| v.id == "INV_CLEAN")
        .expect("iter 1 violation");
    assert_eq!(v1.confidence, TraceConfidence::Symbolic);

    // Concrete execution reports step 2 (`step_b`) diverged — step 1 (`step_a(true)`) succeeded!
    let rule = lift_cegar_predicate_rule(
        &ir,
        v1,
        Some("All concrete variants satisfied invariants (refuted_step=2 flow=step_b)"),
    )
    .expect("lift step_b guard");
    assert_eq!(rule.predicate_guards[0].flow_name, "step_b");
    assert_eq!(
        rule.predicate_guards[0].refuted_cond_bindings,
        vec![(0, true)]
    );
    cfg.cegar_refinements.push(rule);

    // Iter 2 must preserve `step_a(true)` and unmask `exact_leak()`!
    let rep2 = analyze_state_graph(&ir, &cfg).expect("iter 2");
    let v2 = rep2
        .violations
        .iter()
        .find(|v| v.id == "INV_CLEAN")
        .expect("iter 2 must unmask exact_leak via step_a(true)");
    assert!(
        v2.trace.iter().any(|s| s.event.contains("call step_a(true)")),
        "feasible step_a(true) must NOT be pruned: {:?}",
        v2.trace
    );
    assert!(
        v2.trace.iter().any(|s| s.event.contains("call exact_leak()")),
        "must unmask exact_leak(): {:?}",
        v2.trace
    );

    // Anti-Vacuity: construct a pure EXACT violation and verify `lift_cegar_predicate_rule` returns None.
    let exact_spec = r#"
module exact_only version 1
state S { has_h: bool = false, closed: bool = false }
effects {}
invariant INV_X "closed => !has_h" { closed => !has_h }
flow open() requires !closed { has_h = true; return Ok(); }
flow close() requires !closed { closed = true; return Ok(); }
"#;
    let exact_ir = compile_source(exact_spec).expect("compile exact_only");
    let exact_rep = analyze_state_graph(&exact_ir, &GraphLintConfig::default()).expect("exact bfs");
    let exact_v = exact_rep
        .violations
        .iter()
        .find(|v| v.id == "INV_X")
        .expect("INV_X violation");
    assert_eq!(exact_v.confidence, TraceConfidence::Exact);
    assert!(
        lift_cegar_predicate_rule(&exact_ir, exact_v, None).is_none(),
        "INV_CEGAR_EXACT_NEVER_REFUTED: EXACT violation must never be lifted"
    );
}
