//! Pure, zero-I/O Intent-Level Virtual Machine (ILVM) compiler core.
//!
//! Pipeline:
//!   source `.ilvm` -> `parse_module` -> `validate_module` -> `lower_module` (FlowIR)
//!   -> `check_module` (Multi-shot BFS) / `verify_upgrade` (v1->v2 lens) / `emit_target`

pub mod assumption_grounding_v1;
pub mod ast;
pub mod checker;
pub mod compose;
pub mod consistency;
pub mod contract_diff;
pub mod diagnostics;
pub mod distributed;
pub mod emit;
mod fast_bfs;
pub mod fmt;
pub mod fsm_scan;
pub mod graph_lint;
pub mod hyper;
pub mod imports;
pub mod invariant_gap;
pub mod ir;
pub mod ledger;
pub mod ledger_ilvm;
pub mod lexer;
pub mod liveness;
pub mod lower;
pub mod middleware;
pub mod middleware_ports;
pub mod mutate;
pub mod parser;
pub mod trace_check;
pub mod trace_diff;
pub mod trace_ingest;
pub mod trace_mine;
pub mod traces;
pub mod transition_kernel;
pub mod tv;
pub mod upgrade;
pub mod validate;

use crate::ast::Diagnostic;
use crate::checker::{CheckConfig, CheckReport, check_module};
use crate::compose::{CompositionConfig, CompositionReport, check_composition};
use crate::distributed::{ClusterCheckConfig, ClusterCheckReport, check_cluster};
use crate::emit::{Target, emit_target};
use crate::graph_lint::{GraphLintConfig, StateGraphAnalysis, analyze_state_graph, compare_contract_sync};
use crate::invariant_gap::{InvariantGapConfig, InvariantGapReport, analyze_invariant_gaps};
use crate::ir::IrModule;
use crate::lower::lower_module;
use crate::mutate::{MutationReport, mutate_module};
use crate::parser::parse_module;
use crate::trace_check::{
    TraceCheckReport, TraceCoverageReport, compute_trace_coverage, validate_jsonl_trace,
};
use crate::trace_mine::{TraceMineReport, mine_jsonl_traces};
use crate::traces::{TraceSuite, format_trace_suite_json, generate_trace_suite};
use crate::upgrade::{
    BidirectionalUpgradeReport, UpgradeReport, verify_bidirectional_upgrade, verify_upgrade,
};
use crate::validate::validate_module;

/// Parse, statically validate (Fail-Closed + CALM monotonicity + Effect whitelist),
/// and CPS-lower a `.ilvm` source file into deterministic `IrModule`.
pub fn compile_source(src: &str) -> Result<IrModule, Vec<Diagnostic>> {
    let ast = parse_module(src).map_err(|d| vec![d])?;
    let env = validate_module(&ast)?;
    lower_module(&ast, &env).map_err(|d| vec![d])
}

/// Parse, resolve multi-file `.ilvm` imports via an injected pure `SourceResolver`,
/// statically validate, and CPS-lower into deterministic `IrModule`.
/// Also returns the loaded source map (`canonical_path -> source`) for rich multi-file diagnostics.
pub fn compile_source_with_resolver(
    entry_path: &str,
    src: &str,
    resolver: &dyn crate::imports::SourceResolver,
) -> Result<(IrModule, std::collections::BTreeMap<String, String>), Vec<Diagnostic>> {
    let resolved = crate::imports::resolve_and_merge_module(entry_path, src, resolver)?;
    let env = validate_module(&resolved.module)?;
    let ir = lower_module(&resolved.module, &env).map_err(|d| vec![d])?;
    Ok((ir, resolved.file_sources))
}

/// Compile and run bounded Multi-shot BFS model checking with multi-file `.ilvm` import resolution.
pub fn check_source_with_resolver(
    entry_path: &str,
    src: &str,
    resolver: &dyn crate::imports::SourceResolver,
    cfg: &CheckConfig,
) -> Result<(IrModule, CheckReport, std::collections::BTreeMap<String, String>), Vec<Diagnostic>> {
    let (ir, sources) = compile_source_with_resolver(entry_path, src, resolver)?;
    let report = check_module(&ir, cfg).map_err(|d| vec![d])?;
    Ok((ir, report, sources))
}

/// Compile and run bounded Multi-shot BFS model checking (including `Ok`, `Rejected`,
/// `Ambiguous(applied=false|true)`, and `Cancel` fault injection at every `@label`).
pub fn check_source(src: &str, cfg: &CheckConfig) -> Result<(IrModule, CheckReport), Vec<Diagnostic>> {
    let ir = compile_source(src)?;
    let report = check_module(&ir, cfg).map_err(|d| vec![d])?;
    Ok((ir, report))
}

/// Compile and run multi-node distributed cluster model checking with adversarial network faults,
/// exact $S_N$ symmetry reduction, fairness liveness, and Swarm DST.
pub fn check_cluster_source(
    src: &str,
    cfg: &ClusterCheckConfig,
) -> Result<(IrModule, ClusterCheckReport), Vec<Diagnostic>> {
    let ir = compile_source(src)?;
    let report = check_cluster(&ir, cfg).map_err(|d| vec![d])?;
    Ok((ir, report))
}

/// Compile and run cross-service Assume-Guarantee compositional verification ($M_A + M_B$).
pub fn compose_sources(
    src_a: &str,
    src_b: &str,
    cfg: &CompositionConfig,
) -> Result<(IrModule, IrModule, CompositionReport), Vec<Diagnostic>> {
    let ir_a = compile_source(src_a)?;
    let ir_b = compile_source(src_b)?;
    let report = check_composition(&ir_a, &ir_b, cfg).map_err(|d| vec![d])?;
    Ok((ir_a, ir_b, report))
}

/// Compile and run Invariant Gap Radar & Daikon-on-BFS implicit contract mining (`--suggest-invariants`).
pub fn suggest_invariants_source(
    src: &str,
    cfg: &InvariantGapConfig,
) -> Result<(IrModule, InvariantGapReport), Vec<Diagnostic>> {
    let ir = compile_source(src)?;
    let report = analyze_invariant_gaps(&ir, cfg).map_err(|d| vec![d])?;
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

/// Compile two versions and verify bidirectional canary upgrade AND rollback safety (`v1 ↔ v2`).
pub fn diff_bidirectional_sources(
    v1_src: &str,
    v2_src: &str,
    cfg: &CheckConfig,
) -> Result<BidirectionalUpgradeReport, Vec<Diagnostic>> {
    let v1 = compile_source(v1_src)?;
    let v2 = compile_source(v2_src)?;
    verify_bidirectional_upgrade(&v1, &v2, cfg).map_err(|d| vec![d])
}

/// Compile a `.ilvm` source and emit code for a target backend.
pub fn emit_from_source(src: &str, target: Target) -> Result<(IrModule, String), Vec<Diagnostic>> {
    let ir = compile_source(src)?;
    let code = emit_target(&ir, target);
    Ok((ir, code))
}

/// Compile a `.ilvm` source and emit Rust with explicit options (`no_std`, bitmasks, `step_into`, `observe`, `Port`).
pub fn emit_rust_from_source(
    src: &str,
    opts: crate::emit::rust::RustEmitOptions,
) -> Result<(IrModule, String), Vec<Diagnostic>> {
    let ir = compile_source(src)?;
    let code = crate::emit::rust::emit_rust_with_options(&ir, opts);
    Ok((ir, code))
}

pub type EmittedFiles = Vec<(String, String)>;

/// Compile a `.ilvm` source and emit the canonical 5-file FVDD Rust pure-core layout
/// (`mod.rs`, `state.rs`, `input.rs`, `invariants.rs`, `transition.rs`, `effect.rs`).
pub fn emit_rust_fvdd_from_source(
    src: &str,
    opts: crate::emit::rust::RustEmitOptions,
) -> Result<(IrModule, EmittedFiles), Vec<Diagnostic>> {
    let ir = compile_source(src)?;
    let files = crate::emit::rust::emit_rust_fvdd_layout(&ir, opts);
    Ok((ir, files))
}

/// Compile a `.ilvm` source and generate runnable Differential TCK + Outbox Crash-Point Simulator
/// + Counterexample regression harness files for Rust or TypeScript (`ilvm test-harness`).
pub fn test_harness_from_source(
    src: &str,
    lang: crate::emit::test_harness::HarnessLang,
    cfg: &CheckConfig,
) -> Result<(IrModule, EmittedFiles, Option<crate::checker::Counterexample>), Vec<Diagnostic>> {
    let ir = compile_source(src)?;
    let report = check_module(&ir, cfg).map_err(|d| vec![d])?;
    let suite = generate_trace_suite(&ir, cfg).map_err(|d| vec![d])?;
    let files = crate::emit::test_harness::emit_test_harness_files(
        &ir,
        &suite,
        report.violation.as_ref(),
        lang,
    );
    Ok((ir, files, report.violation))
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
    r#"# ILVM Compact Grammar Card (v0.4 — 6 Irreducible Core Primitives)

module <name> version <u64>
type <Enum> = enum { VariantA, VariantB }
type <Payload> = opaque                // Data-independent payload (erased in BFS; generic in TS)

state <StateName> {
  <field>: <Type> = <init_expr>,
  monotonic <fence>: u64 = 1,          // CALM: statically & BFS non-decreasing
  <set_field>: set<Enum> = {VariantA},
}

effects {
  readonly <read_op>(arg: Type) -> RetType;
  readonly stale_allowed <cache_read>(auth: Type) -> Type; // injects StaleRead
  mutating <write_op>(arg: Type) -> RetType apply { <state>.insert(arg); };
}

invariant <INV_ID> "<rule>" { <bool_expr> }                       // == != < <= > >= && || ! => .len() .contains(x)
eventually [weak_fair|strong_fair|unfair] <ID> "<rule>" { P ~> Q } // Tarjan SCC + Emerson-Lei WF/SF Liveness

flow <name>(param: Type) requires <bool_expr> {
  let v = <expr>;
  <field> = <expr>;
  @<cp> let r = perform <eff>(args...) on {
    Rejected  => { return Err("rej"); }
    Ambiguous => { return Err("amb"); } // REQUIRED on mutating
  };
  @<qcp> quorum(2 of 3) {               // 1/N=race, N/N=parallel, k/N=quorum
    perform <write_op>(A); perform <write_op>(B); perform <write_op>(C);
  } on {
    QuorumMet    => { return Ok(); }
    QuorumFailed => { return Err("qfail"); }
    Ambiguous    => { return Err("qamb"); } // REQUIRED if any mutating
  };
}

cluster 3 {                             // optional multi-node adversarial network topology
  route [broadcast|unicast|reply] <send_eff> -> <recv_flow>;
  durable <field1>, <field2>;
  at_most_one <ID> "<rule>" { <pred> }
  agreement   <ID> "<rule>" { <guard> => <value> }
  eventually  <ID> "<rule>" { any(<pred>) }
}

migrate v1 -> v2 { @old => @new }
migrate v2 -> v1 { @new => @old }       // canary rollback lens

// Rules: Fail-Closed Ambiguous on mutating; monotonic never decreases;
// BFS forks Ok, StaleRead, Rejected, Ambiguous(applied=false|true), Cancel(applied=true).
"#
}
