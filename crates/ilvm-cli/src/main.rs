mod attestation_gate_v1;
mod cegar_verifier_v1;
mod cmd;
mod diff_gate_v1;
mod lsp;
mod lsp_lifecycle_v1;
mod pillar9_cli;
mod repro_runner;
mod v05_cli;

use std::env;
use std::process::ExitCode;

pub(crate) use cmd::build_inspect::{cmd_build, cmd_fmt, cmd_graph, cmd_inspect, cmd_test_harness};
pub(crate) use cmd::cegar::{
    CegarRunResult, discover_python_env, extract_concise_error, find_ancestor_file,
    parse_cegar_verdicts,
};
pub(crate) use cmd::distributed::{cmd_cluster_check, cmd_compose, cmd_hyper_check};
pub(crate) use cmd::fsm_check::cmd_fsm_check;
pub(crate) use cmd::fsm_scan::{cmd_fsm_extract, cmd_fsm_scan};
pub(crate) use cmd::smt::cmd_smt;
pub(crate) use cmd::spec_check::{
    cmd_check, cmd_diff, cmd_ledger_check, cmd_mutate, cmd_validate,
};
pub(crate) use cmd::traces::{
    cmd_trace_check, cmd_trace_coverage, cmd_trace_ingest, cmd_trace_mine, cmd_traces,
};
pub(crate) use cmd::{cmd_grammar, load_workspace_sources, read_src};

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return ExitCode::SUCCESS;
    }
    if matches!(args[0].as_str(), "-V" | "--version" | "version") {
        println!("ilvm {}", env!("CARGO_PKG_VERSION"));
        return ExitCode::SUCCESS;
    }

    match args[0].as_str() {
        // Canonical Occam's Razor 6-Verb CLI (`INV-ILVM-38`)
        "check" => v05_cli::cmd_unified_check(&args[1..]),
        "diff" => v05_cli::cmd_unified_diff(&args[1..]),
        "trace" => v05_cli::cmd_unified_trace(&args[1..]),
        "extract" => v05_cli::cmd_unified_extract(&args[1..]),
        "build" => v05_cli::cmd_unified_build(&args[1..]),
        "inspect" => v05_cli::cmd_unified_inspect(&args[1..]),
        "tv-check" => pillar9_cli::cmd_tv_check(&args[1..]),
        "attest-lean" => pillar9_cli::cmd_attest_lean(&args[1..]),
        "smt" => cmd_smt(&args[1..]),
        "fmt" => cmd_fmt(&args[1..]),
        "lsp" => lsp::cmd_lsp(&args[1..]),
        // 100% Backward-Compatible Legacy Subcommand Aliases
        "validate" => cmd_validate(&args[1..]),
        "cluster-check" => cmd_cluster_check(&args[1..]),
        "compose" => cmd_compose(&args[1..]),
        "hyper-check" => cmd_hyper_check(&args[1..]),
        "graph" => cmd_graph(&args[1..]),
        "traces" => cmd_traces(&args[1..]),
        "test-harness" => cmd_test_harness(&args[1..]),
        "trace-check" => cmd_trace_check(&args[1..]),
        "trace-coverage" => cmd_trace_coverage(&args[1..]),
        "trace-mine" => cmd_trace_mine(&args[1..]),
        "ledger-check" => cmd_ledger_check(&args[1..]),
        "fsm-scan" => cmd_fsm_scan(&args[1..]),
        "fsm-extract" => cmd_fsm_extract(&args[1..]),
        "fsm-check" => cmd_fsm_check(&args[1..]),
        "mutate" => cmd_mutate(&args[1..]),
        "grammar" => cmd_grammar(),
        other => {
            eprintln!("error: unknown command '{other}'\n");
            print_usage();
            ExitCode::FAILURE
        }
    }
}

fn print_usage() {
    let ver = env!("CARGO_PKG_VERSION");
    eprintln!(
        "ILVM — Intent-Level Virtual Machine (v{ver})\n\
         \n\
         6 ORTHOGONAL CORE COMMANDS (zero-TLA+, zero-JVM; Rust/TS/Python/Go/Java + .ilvm):\n\
           ilvm check   <target>   Single-target verification (auto-dispatches .ilvm, cluster, compiled ledger.ilvm, invariants.md, or source code)\n\
                                   [--static | --smt [--mode bmc|kinduction --depth K --solver z3|cvc5] | --mutate | --shadow-safe | --check-hidden | --hyper <mode> | --compose <b.ilvm> | --fast | --purity-check | --concurrency K | --fairness none|weak|strong | --swarm | --suggest-invariants | --verify-repro | --root <dir> | --format text|json|sarif]\n\
           ilvm diff    <a> [b]    Relational comparison: rolling upgrade (v1.ilvm v2.ilvm [--bidirectional]), tamper-resistant PR gate (--base <ref> [--ledger <l.ilvm>] [--format text|json|seam|sarif]), same/cross-language parity (<left> <right> --mode bisim|refine [--map l=r] [--proj f=expr] [--emit-parity-replay <dir>]), or --parity-manifest / --sync\n\
           ilvm trace   <subcmd>   Formal Runtime Verification lifecycle:\n\
                                     ingest <input.json|jsonl> [--format auto|otel|log] [--target auto|trace|shadow|consistency] [--spec <s.ilvm>] [--out <o.jsonl>]\n\
                                     check  <spec.ilvm> <actual.jsonl>\n\
                                     cov    <spec.ilvm> <t1.jsonl> [...] [--min-checkpoint-pct N] [--min-outcome-pct N]\n\
                                     mine   <t1.jsonl> [...] [--spec <s.ilvm>] [--out-graph <g.mmd>] [--emit-ilvm <f.ilvm>]\n\
                                     diff   <old.jsonl> <new.jsonl> [--spec <s.ilvm>] [--ledger <l.ilvm>] [--baseline-old <bo> --baseline-new <bn>] [--export-cex <dir>] [--format text|json]\n\
                                     consistency <history.jsonl> --model ryw|mr|mw|wfr|causal|sequential|linearizable|rc|si|serializable\n\
                                     export <spec.ilvm> [--out <file.json>]\n\
           ilvm extract <target>   Reverse projection from source code or JSONL logs into valid .ilvm [--type <T>] [--scaffold <T>] [--out <f.ilvm>]\n\
           ilvm build   <target>   Forward verified codegen, TCK harnesses, diagrams & rendered ledger views:\n\
                                   --emit rust,ts,python,go,java,quint,tla,lean,smt,mermaid,traces,harness,markdown [--adapter react,effect,effect-v4,tokio] [--adapter-only] [--core-import <path>] [--layout single|fvdd] [--no-std] [--shadow-probe] [--run] [--out <dir>]\n\
           ilvm inspect <target>   Read-only FlowIR / compiled ledger inspection, or `ilvm inspect --grammar` (<400-token LLM card)\n\
           ilvm fmt     <paths>    Canonical AST-based formatter for `.ilvm` specs, libraries, and `ledger.ilvm` [--check] [--stdout]\n\
           ilvm lsp                Zero-dependency project-wide stdio LSP (diagnostics, hover, quick-fixes, `textDocument/formatting`)\n\
         \n\
         LEGACY ALIASES (100% preserved for existing CI scripts):\n\
           validate, cluster-check, compose, hyper-check, mutate, graph, traces, test-harness,\n\
           trace-check, trace-coverage, trace-mine, ledger-check, fsm-scan, fsm-extract, fsm-check, grammar"
    );
}

