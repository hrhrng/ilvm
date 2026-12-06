//! Pure, zero-I/O Intent-Level Virtual Machine (ILVM) compiler core.
//!
//! Pipeline:
//!   source `.ilvm` -> `parse_module` -> `validate_module` -> `lower_module` (FlowIR)
//!   -> `check_module` (Multi-shot BFS) / `verify_upgrade` (v1->v2 lens) / `emit_target`

pub mod ast;
pub mod checker;
pub mod emit;
pub mod fsm_scan;
pub mod ir;
pub mod ledger;
pub mod lexer;
pub mod lower;
pub mod parser;
pub mod trace_check;
pub mod traces;
pub mod upgrade;
pub mod validate;

use crate::ast::Diagnostic;
use crate::checker::{CheckConfig, CheckReport, check_module};
use crate::emit::{Target, emit_target};
use crate::ir::IrModule;
use crate::lower::lower_module;
use crate::parser::parse_module;
use crate::trace_check::{
    TraceCheckReport, TraceCoverageReport, compute_trace_coverage, validate_jsonl_trace,
};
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
