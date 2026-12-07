//! Pure, zero-I/O Intent-Level Virtual Machine (ILVM) compiler core.
//!
//! Pipeline:
//!   source `.ilvm` -> `parse_module` -> `validate_module` -> `lower_module` (FlowIR)
//!   -> `check_module` (Multi-shot BFS) / `verify_upgrade` (v1->v2 lens) / `emit_target`

pub mod ast;
pub mod checker;
pub mod emit;
pub mod fsm_scan;
pub mod graph_lint;
pub mod ir;
pub mod ledger;
pub mod lexer;
pub mod lower;
pub mod mutate;
pub mod parser;
pub mod trace_check;
pub mod trace_mine;
pub mod traces;
pub mod upgrade;
pub mod validate;

use crate::ast::Diagnostic;
use crate::checker::{CheckConfig, CheckReport, check_module};
use crate::emit::{Target, emit_target};
use crate::graph_lint::{GraphLintConfig, StateGraphAnalysis, analyze_state_graph, compare_contract_sync};
use crate::ir::IrModule;
use crate::lower::lower_module;
use crate::mutate::{MutationReport, mutate_module};
use crate::parser::parse_module;
use crate::trace_check::{
    TraceCheckReport, TraceCoverageReport, compute_trace_coverage, validate_jsonl_trace,
};
use crate::trace_mine::{TraceMineReport, mine_jsonl_traces};
use crate::traces::{TraceSuite, format_trace_suite_json, generate_trace_suite};
use crate::upgrade::{UpgradeReport, verify_upgrade};
use crate::validate::validate_module;

/// Parse, statically validate (Fail-Closed + CALM monotonicity + Effect whitelist),
/// and CPS-lower a `.ilvm` source file into deterministic `IrModule`.
pub fn compile_source(src: &str) -> Result<IrModule, Vec<Diagnostic>> {
    let ast = parse_module(src).map_err(|d| vec![d])?;
    let env = validate_module(&ast)?;
    lower_module(&ast, &env).map_err(|d| vec![d])
}

/// Compile and run bounded Multi-shot BFS model checking (including `Ok`, `Rejected`,
/// `Ambiguous(applied=false|true)`, and `Cancel` fault injection at every `@label`).
pub fn check_source(src: &str, cfg: &CheckConfig) -> Result<(IrModule, CheckReport), Vec<Diagnostic>> {
    let ir = compile_source(src)?;
    let report = check_module(&ir, cfg).map_err(|d| vec![d])?;
    Ok((ir, report))
}

/// Compile and run full state-graph semantic lint + implicit-state discovery + complexity gates
/// (`STATE_SPACE_EXPLOSION`, `GHOST_STATE_RATIO`, `DEADLOCK`, `TERMINAL_RESURRECTION`).
pub fn lint_graph_source(
    src: &str,
    cfg: &GraphLintConfig,
) -> Result<(IrModule, StateGraphAnalysis), Vec<Diagnostic>> {
    let ir = compile_source(src)?;
    let report = analyze_state_graph(&ir, cfg).map_err(|d| vec![d])?;
    Ok((ir, report))
}

/// Compare an expected checked-in `.ilvm` contract against a freshly extracted `.ilvm` source.
pub fn sync_contract_sources(expected_src: &str, actual_src: &str) -> Result<Vec<String>, Vec<Diagnostic>> {
    let expected = compile_source(expected_src)?;
    let actual = compile_source(actual_src)?;
    Ok(compare_contract_sync(&expected, &actual))
}

/// Compile two versions and verify rolling-upgrade checkpoint compatibility & invariant preservation.
pub fn diff_sources(
    v1_src: &str,
    v2_src: &str,
    cfg: &CheckConfig,
) -> Result<UpgradeReport, Vec<Diagnostic>> {
    let v1 = compile_source(v1_src)?;
    let v2 = compile_source(v2_src)?;
    verify_upgrade(&v1, &v2, cfg).map_err(|d| vec![d])
}

/// Compile a `.ilvm` source and emit code for a target backend.
pub fn emit_from_source(src: &str, target: Target) -> Result<(IrModule, String), Vec<Diagnostic>> {
    let ir = compile_source(src)?;
    let code = emit_target(&ir, target);
    Ok((ir, code))
}

/// Compile a `.ilvm` source and generate language-agnostic JSON differential replay trace vectors.
pub fn traces_from_source(
    src: &str,
    cfg: &CheckConfig,
) -> Result<(IrModule, TraceSuite, String), Vec<Diagnostic>> {
    let ir = compile_source(src)?;
    let suite = generate_trace_suite(&ir, cfg).map_err(|d| vec![d])?;
    let json = format_trace_suite_json(&suite);
    Ok((ir, suite, json))
}

/// Zero-intrusion CI trace validator: verify an actual runtime JSONL log against a `.ilvm` spec.
pub fn validate_trace_from_source(
    spec_src: &str,
    jsonl_log: &str,
) -> Result<(IrModule, TraceCheckReport), Vec<Diagnostic>> {
    let ir = compile_source(spec_src)?;
    let report = validate_jsonl_trace(&ir, jsonl_log).map_err(|d| vec![d])?;
    Ok((ir, report))
}

/// Zero-intrusion CI trace-coverage gate: validate 1..N runtime JSONL logs against a `.ilvm` spec
/// and report checkpoint + `(checkpoint, outcome)` fault-branch coverage against the BFS universe.
pub fn trace_coverage_from_source(
    spec_src: &str,
    traces: &[(&str, &str)],
    cfg: &CheckConfig,
) -> Result<(IrModule, TraceCoverageReport), Vec<Diagnostic>> {
    let ir = compile_source(spec_src)?;
    let report = compute_trace_coverage(&ir, traces, cfg).map_err(|d| vec![d])?;
    Ok((ir, report))
}

/// L5 dynamic trace mining: cluster 1..N runtime JSONL logs (any language) into an observed
/// Mermaid graph, candidate monotonic invariants, optional spec diff, and `.ilvm` starter skeleton.
pub fn trace_mine_from_traces(
    traces: &[(&str, &str)],
    spec_src: Option<&str>,
) -> Result<TraceMineReport, Vec<Diagnostic>> {
    let spec_ir = match spec_src {
        Some(s) => Some(compile_source(s)?),
        None => None,
    };
    mine_jsonl_traces(traces, spec_ir.as_ref()).map_err(|d| vec![d])
}

/// Anti-vacuity spec mutation testing: mutate `FlowIR` checkpoints, `requires`, and `Ambiguous` arms
/// to verify declared invariants actually catch injected faults.
pub fn mutate_source(
    src: &str,
    cfg: &CheckConfig,
) -> Result<(IrModule, MutationReport), Vec<Diagnostic>> {
    let ir = compile_source(src)?;
    let report = mutate_module(&ir, cfg).map_err(|d| vec![d])?;
    Ok((ir, report))
}

/// Compact (< 400-token) `.ilvm` syntax & 6-primitive reference card for AI coding agents (`ilvm grammar`).
pub fn compact_grammar_card() -> &'static str {
    r#"# ILVM Compact Grammar Card (v0.2 — 6 Irreducible Core Primitives)

module <name> version <u64>

type <EnumName> = enum { VariantA, VariantB }

state <StateName> {
  <field>: <Type> = <init_expr>,
  monotonic <fence>: u64 = 1,          // CALM: statically & BFS non-decreasing
  <set_field>: set<EnumName> = {VariantA},
}

effects {
  readonly  <read_op>(arg: Type) -> RetType;
  mutating  <write_op>(arg: Type) -> RetType
    apply { <state_field>.insert(arg); }; // remote side-effect model for BFS
}

invariant <INV_ID> "<plain-language business rule>" {
  <bool_expr>   // supports: == != < <= > >= && || ! => .len() .contains(x)
}

flow <flow_name>(param: Type) requires <bool_expr> {
  let local_var = <expr>;
  <state_field> = <expr>;
  @<checkpoint_label>
  let res = perform <effect_name>(args...) on {
    Rejected  => { <stmts>; return Err("reason"); }
    Ambiguous => { <stmts>; return Err("reconcile"); } // REQUIRED on mutating!
  };
}

// Rolling-upgrade lens in v2:
migrate v1 -> v2 {
  checkpoint @old_label => @new_label;
}

// Rules:
// 1. Every `mutating` perform MUST handle `Ambiguous` (or `_`) — Fail-Closed.
// 2. `monotonic` fields can never decrease.
// 3. BFS forks Ok, Rejected, Ambiguous(applied=false|true), Cancel(applied=true) at every @label.
// 4. Higher-level patterns: parallel=quorum(N/N), race=quorum(1/N), query=readonly fn, heartbeat=monotonic progress.
"#
}
