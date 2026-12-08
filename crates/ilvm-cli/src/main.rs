mod cegar_verifier_v1;
mod lsp;
mod pillar9_cli;
mod repro_runner;
mod v05_cli;

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use ilvm_core::ast::FairnessMode;
use ilvm_core::cert::{
    format_cert_verification_json, format_model_certificate_json, generate_model_check_certificate,
    parse_model_certificate_json, verify_model_check_certificate,
};
use ilvm_core::checker::{
    CheckConfig, counterexample_to_jsonl, format_check_report_json,
};
use ilvm_core::compose::{
    CallerSide, CompositionConfig, EffectLink, JointInvariantSpec, auto_discover_pair_links,
    check_composition, format_composition_report_json,
};
use ilvm_core::contract_diff::{
    ContractDiffConfig, ContractDiffReport, analyze_contract_diff, canonical_fingerprint,
    format_contract_diff_json, format_seam_review_card,
};
use ilvm_core::cutoff::{analyze_cluster_cutoff, format_cutoff_json};
use ilvm_core::distributed::{ClusterCheckConfig, format_cluster_report_json};
use ilvm_core::emit::lean::{emit_lean_concurrent_with_hints, emit_lean_with_config, emit_lean_with_hints};
use ilvm_core::emit::lean_cluster::emit_lean_cluster;
use ilvm_core::emit::lean_cluster_param::{
    emit_lean_cluster_parameterized, emit_lean_param_raft_quorum, is_raft_majority_quorum_eligible,
};
use ilvm_core::emit::lean_liveness::emit_lean_liveness;
use ilvm_core::emit::lean_lowering::emit_lean_certified_lowering;
use ilvm_core::emit::lean_refinement::emit_lean_refinement;
use ilvm_core::parser::parse_module;
use ilvm_core::emit::mermaid::emit_mermaid;
use ilvm_core::emit::rust::{RustEmitOptions, emit_rust_fvdd_layout, emit_rust_with_options};
use ilvm_core::emit::smt::{SmtEmitOptions, SmtQueryMode, emit_smt_with_options};
use ilvm_core::emit::test_harness::HarnessLang;
use ilvm_core::emit::tla::{emit_tla_cfg, emit_tla_cfg_with_config, emit_tla_with_config};
use ilvm_core::emit::tla_cluster::emit_tla_cluster;
use ilvm_core::emit::typescript::{TsAdapter, emit_ts_adapter};
use ilvm_core::emit::{Target, emit_target};
use ilvm_core::fsm_scan::{format_fsm_scan_json, scan_rust_files};
use ilvm_core::graph_lint::{GraphLintConfig, format_graph_analysis_json};
use ilvm_core::hyper::{
    HyperConfig, check_crash_transparency, check_non_interference, check_refinement_equivalence,
    format_hyper_report_json,
};
use ilvm_core::invariant_gap::{
    InvariantGapConfig, SuggestionKind, analyze_invariant_gaps, format_adt_skeleton_for_ext,
    format_invariant_gap_json,
};
use ilvm_core::ledger::{LedgerCheckConfig, check_ledger_markdown, verify_ledger_paths};
use ilvm_core::ledger_ilvm::parse_and_validate_ledger;
use ilvm_core::mutate::MutantStatus;
use ilvm_core::{
    check_cluster_source, check_source, compact_grammar_card, compile_source, compose_sources,
    diff_bidirectional_sources, diff_sources, lint_graph_source, mutate_source,
    suggest_invariants_source, sync_contract_sources, test_harness_from_source,
    trace_coverage_from_source, trace_mine_from_traces, traces_from_source,
    validate_trace_from_source,
};
use ilvm_scan::extract::{
    ExtractedFsm, extract_all_stateful_fsms_with_options, extract_fsm_from_sources_with_options,
    inject_cli_invariants,
};
use ilvm_scan::model::ScanOptions;
use ilvm_scan::repro::{
    ReproEmitOptions, ReproRunnerKind, ReproTraceInputStep, ReproViolationPlan,
    emit_replay_harness, emit_repro_harness,
};
use ilvm_scan::scaffold::scaffold_ilvm_from_matrix;
use ilvm_scan::{detect_language, scan_sources_with_options};

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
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
        "lsp" => lsp::cmd_lsp(),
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
                                   [--static | --mutate | --shadow-safe | --hyper <mode> | --compose <b.ilvm> | --fast | --purity-check | --concurrency K | --fairness none|weak|strong | --swarm | --suggest-invariants | --verify-repro | --root <dir> | --format text|json]\n\
           ilvm diff    <a> [b]    Relational comparison: rolling upgrade (v1.ilvm v2.ilvm [--bidirectional]), tamper-resistant PR gate (--base <ref> [--ledger <l.ilvm>] [--format text|json|seam]), same/cross-language parity (<left> <right> --mode bisim|refine [--map l=r] [--proj f=expr] [--emit-parity-replay <dir>]), or --parity-manifest / --sync\n\
           ilvm trace   <subcmd>   Formal Runtime Verification lifecycle:\n\
                                     check <spec.ilvm> <actual.jsonl>\n\
                                     cov   <spec.ilvm> <t1.jsonl> [...] [--min-checkpoint-pct N] [--min-outcome-pct N]\n\
                                     mine  <t1.jsonl> [...] [--spec <s.ilvm>] [--out-graph <g.mmd>] [--emit-ilvm <f.ilvm>]\n\
                                     diff  <old.jsonl> <new.jsonl> [--spec <s.ilvm>] [--ledger <l.ilvm>] [--baseline-old <bo> --baseline-new <bn>] [--export-cex <dir>] [--format text|json]\n\
                                     export <spec.ilvm> [--out <file.json>]\n\
           ilvm extract <target>   Reverse projection from source code or JSONL logs into valid .ilvm [--type <T>] [--scaffold <T>] [--out <f.ilvm>]\n\
           ilvm build   <target>   Forward verified codegen, TCK harnesses, diagrams & rendered ledger views:\n\
                                   --emit rust,ts,go,java,quint,tla,lean,mermaid,traces,harness,markdown [--adapter react,effect] [--layout single|fvdd] [--no-std] [--shadow-probe] [--run] [--out <dir>]\n\
           ilvm inspect <target>   Read-only FlowIR / compiled ledger inspection, or `ilvm inspect --grammar` (<400-token LLM card)\n\
         \n\
         LEGACY ALIASES (100% preserved for existing CI scripts):\n\
           validate, cluster-check, compose, hyper-check, mutate, graph, traces, test-harness,\n\
           trace-check, trace-coverage, trace-mine, ledger-check, fsm-scan, fsm-extract, fsm-check, grammar"
    );
}

fn read_src(path: &str) -> Result<String, ExitCode> {
    fs::read_to_string(path).map_err(|e| {
        eprintln!("error: failed to read '{path}': {e}");
        ExitCode::FAILURE
    })
}

fn cmd_validate(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!("usage: ilvm validate <file.ilvm>");
        return ExitCode::FAILURE;
    };
    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    match compile_source(&src) {
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            ExitCode::FAILURE
        }
        Ok(ir) => {
            println!(
                "OK validate `{}` v{}: {} state field(s), {} pure fn(s), {} effect(s), {} invariant(s), {} liveness, {} flow(s), {} checkpoint(s).",
                ir.name,
                ir.version,
                ir.fields.len(),
                ir.functions.len(),
                ir.effects.len(),
                ir.invariants.len(),
                ir.liveness.len(),
                ir.flows.len(),
                ir.all_checkpoints().len()
            );
            ExitCode::SUCCESS
        }
    }
}

fn cmd_test_harness(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!("usage: ilvm test-harness <file.ilvm> [--lang rust|ts|go|java] [--out <dir>] [--run]");
        return ExitCode::FAILURE;
    };
    let mut lang = HarnessLang::Rust;
    let mut out_dir = PathBuf::from("out_harness");
    let mut run_now = false;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--lang" => {
                if let Some(v) = args.get(i + 1)
                    && let Some(l) = HarnessLang::parse(v)
                {
                    lang = l;
                    i += 2;
                    continue;
                }
                eprintln!("error: --lang requires 'rust', 'ts', 'go', or 'java'");
                return ExitCode::FAILURE;
            }
            "--out" => {
                if let Some(v) = args.get(i + 1) {
                    out_dir = PathBuf::from(v);
                    i += 2;
                    continue;
                }
                eprintln!("error: --out requires a directory path");
                return ExitCode::FAILURE;
            }
            "--run" => {
                run_now = true;
                i += 1;
            }
            other => {
                eprintln!("error: unknown option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }
    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    let (ir, files, cex) = match test_harness_from_source(&src, lang, &CheckConfig::default()) {
        Ok(r) => r,
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            return ExitCode::FAILURE;
        }
    };
    if let Err(e) = fs::create_dir_all(&out_dir) {
        eprintln!("error: cannot create '{}': {e}", out_dir.display());
        return ExitCode::FAILURE;
    }
    let mut harness_entry = None;
    for (fname, content) in &files {
        let dest = out_dir.join(fname);
        if let Err(e) = fs::write(&dest, content) {
            eprintln!("error: failed to write '{}': {e}", dest.display());
            return ExitCode::FAILURE;
        }
        println!("emitted {}", dest.display());
        if fname.contains("_harness.")
            || fname.ends_with("_harness_test.go")
            || fname.ends_with("Harness.java")
        {
            harness_entry = Some(dest);
        }
    }
    if let Some(c) = cex {
        println!(
            "  note: exported BFS counterexample regression test for [{}] ({} steps)",
            c.invariant_id,
            c.trace.len()
        );
    }
    if run_now && let Some(entry) = harness_entry {
        match lang {
            HarnessLang::Rust => {
                let bin = out_dir.join(format!("{}_v{}_harness_bin", ir.name, ir.version));
                let comp = Command::new("rustc")
                    .args([
                        "--edition",
                        "2021",
                        entry.to_str().unwrap_or_default(),
                        "-o",
                        bin.to_str().unwrap_or_default(),
                    ])
                    .output();
                let Ok(comp) = comp else {
                    eprintln!("error: failed to invoke rustc");
                    return ExitCode::FAILURE;
                };
                if !comp.status.success() {
                    eprintln!(
                        "error: generated Rust harness failed to compile:\n{}",
                        String::from_utf8_lossy(&comp.stderr)
                    );
                    return ExitCode::FAILURE;
                }
                let run = Command::new(&bin).output();
                let _ = fs::remove_file(&bin);
                match run {
                    Ok(out) if out.status.success() => {
                        print!("{}", String::from_utf8_lossy(&out.stdout));
                    }
                    Ok(out) => {
                        eprintln!(
                            "FAIL generated Rust harness failed:\nstdout:\n{}\nstderr:\n{}",
                            String::from_utf8_lossy(&out.stdout),
                            String::from_utf8_lossy(&out.stderr)
                        );
                        return ExitCode::FAILURE;
                    }
                    Err(e) => {
                        eprintln!("error: failed to run harness: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            HarnessLang::TypeScript => {
                let run = Command::new("node").arg(&entry).output();
                match run {
                    Ok(out) if out.status.success() => {
                        print!("{}", String::from_utf8_lossy(&out.stdout));
                    }
                    Ok(out) => {
                        eprintln!(
                            "FAIL generated TS harness failed:\nstdout:\n{}\nstderr:\n{}",
                            String::from_utf8_lossy(&out.stdout),
                            String::from_utf8_lossy(&out.stderr)
                        );
                        return ExitCode::FAILURE;
                    }
                    Err(e) => {
                        eprintln!("error: failed to invoke node: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            HarnessLang::Go => {
                let go_bin = env::var("ILVM_CEGAR_GO").unwrap_or_else(|_| "go".to_string());
                let run = Command::new(&go_bin)
                    .args(["test", "-vet=off", "-v", "./..."])
                    .current_dir(&out_dir)
                    .output();
                match run {
                    Ok(out) if out.status.success() => {
                        print!("{}", String::from_utf8_lossy(&out.stdout));
                    }
                    Ok(out) => {
                        eprintln!(
                            "FAIL generated Go harness failed:\nstdout:\n{}\nstderr:\n{}",
                            String::from_utf8_lossy(&out.stdout),
                            String::from_utf8_lossy(&out.stderr)
                        );
                        return ExitCode::FAILURE;
                    }
                    Err(e) => {
                        eprintln!("error: failed to invoke `{go_bin}`: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            HarnessLang::Java => {
                let javac_bin = env::var("ILVM_CEGAR_JAVAC").unwrap_or_else(|_| "javac".to_string());
                let java_bin = env::var("ILVM_CEGAR_JAVA").unwrap_or_else(|_| "java".to_string());
                let java_files: Vec<String> = files
                    .iter()
                    .filter(|(n, _)| n.ends_with(".java"))
                    .map(|(n, _)| out_dir.join(n).to_string_lossy().into_owned())
                    .collect();
                let comp = Command::new(&javac_bin).args(&java_files).output();
                let Ok(comp) = comp else {
                    eprintln!("error: failed to invoke `{javac_bin}`");
                    return ExitCode::FAILURE;
                };
                if !comp.status.success() {
                    eprintln!(
                        "error: generated Java harness failed to compile:\n{}",
                        String::from_utf8_lossy(&comp.stderr)
                    );
                    return ExitCode::FAILURE;
                }
                let main_cls = entry
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or_default();
                let run = Command::new(&java_bin)
                    .args(["-cp", out_dir.to_str().unwrap_or("."), main_cls])
                    .output();
                match run {
                    Ok(out) if out.status.success() => {
                        print!("{}", String::from_utf8_lossy(&out.stdout));
                    }
                    Ok(out) => {
                        eprintln!(
                            "FAIL generated Java harness failed:\nstdout:\n{}\nstderr:\n{}",
                            String::from_utf8_lossy(&out.stdout),
                            String::from_utf8_lossy(&out.stderr)
                        );
                        return ExitCode::FAILURE;
                    }
                    Err(e) => {
                        eprintln!("error: failed to invoke `{java_bin}`: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
        }
    }
    ExitCode::SUCCESS
}

fn cmd_check(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!(
            "usage: ilvm check <file.ilvm> [--max-states N] [--concurrency K] [--seed N] [--dst-trials N] [--format text|json] [--counterexamples-dir <dir>]"
        );
        return ExitCode::FAILURE;
    };
    let mut cfg = CheckConfig::default();
    let mut json_output = false;
    let mut suggest_invariants = false;
    let mut cex_dir: Option<PathBuf> = None;
    let mut emit_tla_dir: Option<PathBuf> = None;
    let mut emit_lean_dir: Option<PathBuf> = None;
    let mut emit_lean_liveness_dir: Option<PathBuf> = None;
    let mut emit_lean_refinement_dir: Option<PathBuf> = None;
    let mut emit_lean_lowering_dir: Option<PathBuf> = None;
    let mut emit_smt_path: Option<PathBuf> = None;
    let mut smt_mode = SmtQueryMode::default();
    let mut smt_k: usize = 2;
    let mut emit_cert_path: Option<PathBuf> = None;
    let mut verify_cert_path: Option<PathBuf> = None;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--max-states" => {
                if let Some(val) = args.get(i + 1)
                    && let Ok(n) = val.parse::<usize>()
                {
                    cfg.max_states = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --max-states requires an integer");
                return ExitCode::FAILURE;
            }
            "--max-u64" => {
                if let Some(val) = args.get(i + 1)
                    && let Ok(n) = val.parse::<u64>()
                {
                    cfg.max_u64_bound = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --max-u64 requires an unsigned integer");
                return ExitCode::FAILURE;
            }
            "--concurrency" => {
                if let Some(val) = args.get(i + 1)
                    && let Ok(k) = val.parse::<usize>()
                    && k >= 1
                {
                    cfg.max_concurrent_frames = k;
                    i += 2;
                    continue;
                }
                eprintln!("error: --concurrency requires an integer >= 1");
                return ExitCode::FAILURE;
            }
            "--seed" => {
                if let Some(val) = args.get(i + 1)
                    && let Ok(seed) = val.parse::<u64>()
                {
                    cfg.dst_seed = Some(seed);
                    i += 2;
                    continue;
                }
                eprintln!("error: --seed requires an unsigned 64-bit integer");
                return ExitCode::FAILURE;
            }
            "--dst-trials" => {
                if let Some(val) = args.get(i + 1)
                    && let Ok(n) = val.parse::<usize>()
                    && n >= 1
                {
                    cfg.dst_trials = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --dst-trials requires an integer >= 1");
                return ExitCode::FAILURE;
            }
            "--dst-steps" => {
                if let Some(val) = args.get(i + 1)
                    && let Ok(n) = val.parse::<usize>()
                    && n >= 1
                {
                    cfg.dst_max_steps = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --dst-steps requires an integer >= 1");
                return ExitCode::FAILURE;
            }
            "--swarm" => {
                cfg.dst_swarm = true;
                i += 1;
            }
            "--por" => {
                cfg.concurrent_por = true;
                i += 1;
            }
            "--suggest-invariants" => {
                suggest_invariants = true;
                i += 1;
            }
            "--fairness" => {
                if let Some(val) = args.get(i + 1)
                    && let Some(fm) = FairnessMode::parse(val)
                {
                    cfg.fairness = fm;
                    i += 2;
                    continue;
                }
                eprintln!("error: --fairness requires 'none', 'weak', or 'strong'");
                return ExitCode::FAILURE;
            }
            "--format" => {
                if let Some(fmt) = args.get(i + 1) {
                    match fmt.as_str() {
                        "json" => json_output = true,
                        "text" => json_output = false,
                        other => {
                            eprintln!("error: unknown --format '{other}' (expected text or json)");
                            return ExitCode::FAILURE;
                        }
                    }
                    i += 2;
                    continue;
                }
                eprintln!("error: --format requires 'text' or 'json'");
                return ExitCode::FAILURE;
            }
            "--counterexamples-dir" => {
                if let Some(p) = args.get(i + 1) {
                    cex_dir = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --counterexamples-dir requires a directory path");
                return ExitCode::FAILURE;
            }
            "--emit-tla" => {
                if let Some(p) = args.get(i + 1) {
                    emit_tla_dir = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --emit-tla requires an output directory path");
                return ExitCode::FAILURE;
            }
            "--emit-lean" => {
                if let Some(p) = args.get(i + 1) {
                    emit_lean_dir = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --emit-lean requires an output directory path");
                return ExitCode::FAILURE;
            }
            "--emit-lean-liveness" => {
                if let Some(p) = args.get(i + 1) {
                    emit_lean_liveness_dir = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --emit-lean-liveness requires an output directory path");
                return ExitCode::FAILURE;
            }
            "--emit-lean-refinement" => {
                if let Some(p) = args.get(i + 1) {
                    emit_lean_refinement_dir = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --emit-lean-refinement requires an output directory path");
                return ExitCode::FAILURE;
            }
            "--emit-lean-lowering" => {
                if let Some(p) = args.get(i + 1) {
                    emit_lean_lowering_dir = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --emit-lean-lowering requires an output directory path");
                return ExitCode::FAILURE;
            }
            "--emit-smt" => {
                if let Some(p) = args.get(i + 1) {
                    emit_smt_path = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --emit-smt requires an output .smt2 file path");
                return ExitCode::FAILURE;
            }
            "--smt-mode" => {
                if let Some(m) = args.get(i + 1) {
                    match m.as_str() {
                        "bmc" => smt_mode = SmtQueryMode::Bmc { depth: smt_k },
                        "k-induction" | "kind" => smt_mode = SmtQueryMode::KInduction { k: smt_k },
                        "calm" => smt_mode = SmtQueryMode::CalmInductive,
                        other => {
                            eprintln!(
                                "error: unknown --smt-mode '{other}' (expected bmc | k-induction | calm)"
                            );
                            return ExitCode::FAILURE;
                        }
                    }
                    i += 2;
                    continue;
                }
                eprintln!("error: --smt-mode requires bmc | k-induction | calm");
                return ExitCode::FAILURE;
            }
            "--smt-k" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(k) = v.parse::<usize>()
                    && k >= 1
                {
                    smt_k = k;
                    smt_mode = match smt_mode {
                        SmtQueryMode::Bmc { .. } => SmtQueryMode::Bmc { depth: k },
                        SmtQueryMode::KInduction { .. } => SmtQueryMode::KInduction { k },
                        SmtQueryMode::CalmInductive => SmtQueryMode::CalmInductive,
                    };
                    i += 2;
                    continue;
                }
                eprintln!("error: --smt-k requires an integer >= 1");
                return ExitCode::FAILURE;
            }
            "--emit-cert" => {
                if let Some(p) = args.get(i + 1) {
                    emit_cert_path = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --emit-cert requires an output certificate .json path");
                return ExitCode::FAILURE;
            }
            "--verify-cert" => {
                if let Some(p) = args.get(i + 1) {
                    verify_cert_path = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --verify-cert requires a certificate .json path");
                return ExitCode::FAILURE;
            }
            other => {
                eprintln!("error: unknown option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };

    // Standalone De Bruijn Trusted Kernel verification mode (`--verify-cert <cert.json>`):
    // Does NOT run untrusted BFS — directly checks the certificate against the compiled IR!
    if let Some(ref cert_path) = verify_cert_path {
        let cert_json = match fs::read_to_string(cert_path) {
            Ok(s) => s,
            Err(e) => {
                eprintln!(
                    "error: cannot read certificate '{}': {e}",
                    cert_path.display()
                );
                return ExitCode::FAILURE;
            }
        };
        let ir = match compile_source(&src) {
            Ok(m) => m,
            Err(diags) => {
                for d in diags {
                    eprintln!("{d}");
                }
                return ExitCode::FAILURE;
            }
        };
        let cert = match parse_model_certificate_json(&cert_json) {
            Ok(c) => c,
            Err(d) => {
                eprintln!("{d}");
                return ExitCode::FAILURE;
            }
        };
        return match verify_model_check_certificate(&ir, &cert) {
            Err(d) => {
                eprintln!("{d}");
                ExitCode::FAILURE
            }
            Ok(rep) => {
                if json_output {
                    print!("{}", format_cert_verification_json(&rep));
                } else if rep.is_ok() {
                    println!(
                        "CERTIFIED OK (De Bruijn Kernel): `{}` v{} — {} states, {} transitions, {} invariant checks, {} liveness witnesses verified (digest={}).",
                        ir.name,
                        ir.version,
                        rep.states_checked,
                        rep.transitions_checked,
                        rep.invariants_checked,
                        rep.liveness_checked,
                        cert.digest
                    );
                } else {
                    eprintln!(
                        "CERTIFIED FAIL (De Bruijn Kernel rejected certificate for `{}` v{}):",
                        ir.name, ir.version
                    );
                    for err in &rep.errors {
                        eprintln!("  - {err}");
                    }
                }
                if rep.is_ok() {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::FAILURE
                }
            }
        };
    }

    if suggest_invariants {
        let gap_cfg = InvariantGapConfig {
            max_states: cfg.max_states.min(8_000),
            max_u64_bound: cfg.max_u64_bound,
            max_concurrent_frames: cfg.max_concurrent_frames,
            ..InvariantGapConfig::default()
        };
        return match suggest_invariants_source(&src, &gap_cfg) {
            Err(diags) => {
                for d in diags {
                    eprintln!("{d}");
                }
                ExitCode::FAILURE
            }
            Ok((_, gap)) => {
                if json_output {
                    print!("{}", format_invariant_gap_json(&gap));
                } else {
                    print_invariant_gap_text(&gap, None);
                }
                ExitCode::SUCCESS
            }
        };
    }

    // CEGIS fast-path: replay any saved historical counterexamples in <1ms before full BFS
    if let Some(dir) = &cex_dir
        && dir.is_dir()
        && let Ok(entries) = fs::read_dir(dir)
    {
        let mut bank: Vec<PathBuf> = entries
            .filter_map(|e| e.ok().map(|de| de.path()))
            .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("jsonl"))
            .collect();
        bank.sort();
        for cex_file in bank {
            if let Ok(jsonl) = fs::read_to_string(&cex_file)
                && let Ok((_, rep)) = validate_trace_from_source(&src, &jsonl)
                && let Some(fail) = rep.failure
                && (fail.code == "E_TRACE_INVARIANT" || fail.code == "E_TRACE_MONOTONIC")
            {
                eprintln!(
                    "FAIL (CEGIS historical regression replayed from `{}`): {}",
                    cex_file.display(),
                    fail
                );
                return ExitCode::FAILURE;
            }
        }
    }

    match check_source(&src, &cfg) {
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            ExitCode::FAILURE
        }
        Ok((ir, report)) => {
            if let Some(dir) = &emit_tla_dir {
                if let Err(e) = fs::create_dir_all(dir) {
                    eprintln!("error: cannot create TLA+ output dir `{}`: {e}", dir.display());
                    return ExitCode::FAILURE;
                }
                let stem = format!("{}_v{}", ir.name, ir.version);
                let tla_path = dir.join(format!("{stem}.tla"));
                let cfg_path = dir.join(format!("{stem}.cfg"));
                if let Err(e) = fs::write(&tla_path, emit_tla_with_config(&ir, &cfg)) {
                    eprintln!("error: cannot write `{}`: {e}", tla_path.display());
                    return ExitCode::FAILURE;
                }
                if let Err(e) = fs::write(&cfg_path, emit_tla_cfg_with_config(&ir, &cfg)) {
                    eprintln!("error: cannot write `{}`: {e}", cfg_path.display());
                    return ExitCode::FAILURE;
                }
            }
            if let Some(dir) = &emit_lean_dir {
                if let Err(e) = fs::create_dir_all(dir) {
                    eprintln!("error: cannot create Lean output dir `{}`: {e}", dir.display());
                    return ExitCode::FAILURE;
                }
                let stem = format!("{}_v{}", ir.name, ir.version);
                let lean_path = dir.join(format!("{stem}.lean"));
                let lean_src = if !report.u64_bound_clipped && !report.truncated && report.is_ok() {
                    if cfg.max_concurrent_frames > 1 {
                        emit_lean_concurrent_with_hints(&ir, cfg.max_concurrent_frames, &report.reachable_states)
                    } else {
                        emit_lean_with_hints(&ir, &report.reachable_states)
                    }
                } else {
                    emit_lean_with_config(&ir, &cfg)
                };
                if let Err(e) = fs::write(&lean_path, lean_src) {
                    eprintln!("error: cannot write `{}`: {e}", lean_path.display());
                    return ExitCode::FAILURE;
                }
            }
            if let Some(smt_path) = &emit_smt_path {
                if let Some(parent) = smt_path.parent()
                    && !parent.as_os_str().is_empty()
                {
                    let _ = fs::create_dir_all(parent);
                }
                let smt_src = emit_smt_with_options(&ir, &SmtEmitOptions { query: smt_mode });
                if let Err(e) = fs::write(smt_path, smt_src) {
                    eprintln!("error: cannot write `{}`: {e}", smt_path.display());
                    return ExitCode::FAILURE;
                }
            }
            if let Some(cert_path) = &emit_cert_path {
                match generate_model_check_certificate(&ir, &cfg) {
                    Ok(cert) => {
                        if let Some(parent) = cert_path.parent()
                            && !parent.as_os_str().is_empty()
                        {
                            let _ = fs::create_dir_all(parent);
                        }
                        let cert_json = format_model_certificate_json(&cert);
                        if let Err(e) = fs::write(cert_path, cert_json) {
                            eprintln!("error: cannot write `{}`: {e}", cert_path.display());
                            return ExitCode::FAILURE;
                        }
                    }
                    Err(d) => {
                        eprintln!("FAIL cannot emit proof certificate: {d}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            if let Some(dir) = &emit_lean_liveness_dir {
                if let Err(e) = fs::create_dir_all(dir) {
                    eprintln!("error: cannot create Lean liveness output dir `{}`: {e}", dir.display());
                    return ExitCode::FAILURE;
                }
                let stem = format!("{}_v{}_liveness", ir.name, ir.version);
                let lean_path = dir.join(format!("{stem}.lean"));
                let lean_src = emit_lean_liveness(&ir, &cfg);
                if let Err(e) = fs::write(&lean_path, lean_src) {
                    eprintln!("error: cannot write `{}`: {e}", lean_path.display());
                    return ExitCode::FAILURE;
                }
            }
            if let Some(smt_path) = &emit_smt_path {
                if let Some(parent) = smt_path.parent()
                    && !parent.as_os_str().is_empty()
                {
                    let _ = fs::create_dir_all(parent);
                }
                let smt_src = emit_smt_with_options(&ir, &SmtEmitOptions { query: smt_mode });
                if let Err(e) = fs::write(smt_path, smt_src) {
                    eprintln!("error: cannot write `{}`: {e}", smt_path.display());
                    return ExitCode::FAILURE;
                }
            }
            if let Some(cert_path) = &emit_cert_path {
                match generate_model_check_certificate(&ir, &cfg) {
                    Ok(cert) => {
                        if let Some(parent) = cert_path.parent()
                            && !parent.as_os_str().is_empty()
                        {
                            let _ = fs::create_dir_all(parent);
                        }
                        let cert_json = format_model_certificate_json(&cert);
                        if let Err(e) = fs::write(cert_path, cert_json) {
                            eprintln!("error: cannot write `{}`: {e}", cert_path.display());
                            return ExitCode::FAILURE;
                        }
                    }
                    Err(d) => {
                        eprintln!("FAIL cannot emit proof certificate: {d}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            if let Some(dir) = &emit_lean_refinement_dir {
                if let Err(e) = fs::create_dir_all(dir) {
                    eprintln!("error: cannot create Lean refinement output dir `{}`: {e}", dir.display());
                    return ExitCode::FAILURE;
                }
                let stem = format!("{}_v{}_refinement", ir.name, ir.version);
                let lean_path = dir.join(format!("{stem}.lean"));
                let lean_src = emit_lean_refinement(&ir, &cfg);
                if let Err(e) = fs::write(&lean_path, lean_src) {
                    eprintln!("error: cannot write `{}`: {e}", lean_path.display());
                    return ExitCode::FAILURE;
                }
            }
            if let Some(dir) = &emit_lean_lowering_dir {
                if let Err(e) = fs::create_dir_all(dir) {
                    eprintln!("error: cannot create Lean lowering output dir `{}`: {e}", dir.display());
                    return ExitCode::FAILURE;
                }
                let raw_ast = match parse_module(&src) {
                    Ok(m) => m,
                    Err(e) => {
                        eprintln!("error: cannot parse raw AST for certified lowering: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let stem = format!("{}_v{}_lowering", ir.name, ir.version);
                let lean_path = dir.join(format!("{stem}.lean"));
                let lean_src = emit_lean_certified_lowering(&raw_ast, &ir, &cfg);
                if let Err(e) = fs::write(&lean_path, lean_src) {
                    eprintln!("error: cannot write `{}`: {e}", lean_path.display());
                    return ExitCode::FAILURE;
                }
            }
            if let Some(smt_path) = &emit_smt_path {
                if let Some(parent) = smt_path.parent()
                    && !parent.as_os_str().is_empty()
                {
                    let _ = fs::create_dir_all(parent);
                }
                let smt_src = emit_smt_with_options(&ir, &SmtEmitOptions { query: smt_mode });
                if let Err(e) = fs::write(smt_path, smt_src) {
                    eprintln!("error: cannot write `{}`: {e}", smt_path.display());
                    return ExitCode::FAILURE;
                }
            }
            if let Some(cert_path) = &emit_cert_path {
                match generate_model_check_certificate(&ir, &cfg) {
                    Ok(cert) => {
                        if let Some(parent) = cert_path.parent()
                            && !parent.as_os_str().is_empty()
                        {
                            let _ = fs::create_dir_all(parent);
                        }
                        let cert_json = format_model_certificate_json(&cert);
                        if let Err(e) = fs::write(cert_path, cert_json) {
                            eprintln!("error: cannot write `{}`: {e}", cert_path.display());
                            return ExitCode::FAILURE;
                        }
                    }
                    Err(d) => {
                        eprintln!("FAIL cannot emit proof certificate: {d}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            if let Some(cex) = &report.violation
                && let Some(dir) = &cex_dir
            {
                let _ = fs::create_dir_all(dir);
                let filename = format!("{}_{}.jsonl", ir.name, cex.invariant_id);
                let out_path = dir.join(filename);
                let _ = fs::write(&out_path, counterexample_to_jsonl(cex, &ir));
            }

            if json_output {
                print!("{}", format_check_report_json(&ir, &report));
                return if report.is_ok() {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::FAILURE
                };
            }

            if let Some(cex) = report.violation {
                eprintln!(
                    "FAIL [{}] — {}",
                    cex.invariant_id, cex.business_description
                );
                eprintln!(
                    "Explored {} states, {} edges{} before finding counterexample ({} steps):",
                    report.states_explored,
                    report.edges_explored,
                    if report.dst_runs > 0 {
                        format!(", +DST {} runs ({} steps)", report.dst_runs, report.dst_steps)
                    } else {
                        String::new()
                    },
                    cex.trace.len()
                );
                for (idx, step) in cex.trace.iter().enumerate() {
                    eprintln!("  {idx}. {}  ==>  {}", step.event, step.state_summary);
                }
                ExitCode::FAILURE
            } else if let Some(lv) = report.liveness_violation {
                eprintln!(
                    "FAIL LIVENESS [{} | {}] — {}",
                    lv.property_id, lv.kind, lv.business_description
                );
                eprintln!(
                    "Explored {} states, {} edges (Tarjan SCC liveness counterexample):",
                    report.states_explored, report.edges_explored
                );
                for (idx, step) in lv.stem.iter().enumerate() {
                    eprintln!("  {idx}. {}  ==>  {}", step.event, step.state_summary);
                }
                if !lv.cycle.is_empty() {
                    eprintln!("  --- inescapable livelock cycle ({} step(s)) ---", lv.cycle.len());
                    for (idx, step) in lv.cycle.iter().enumerate() {
                        eprintln!("  [C{idx}] {}  ==>  {}", step.event, step.state_summary);
                    }
                }
                ExitCode::FAILURE
            } else {
                let cps: Vec<&str> = report
                    .reachable_checkpoints
                    .iter()
                    .map(|s| s.as_str())
                    .collect();
                let dead = report.unreachable_checkpoints(&ir);
                println!(
                    "OK module `{}` v{}: {} states, {} edges, {} invariants, {} liveness properties verified.",
                    ir.name,
                    ir.version,
                    report.states_explored,
                    report.edges_explored,
                    ir.invariants.len(),
                    ir.liveness.len()
                );
                if cfg.max_concurrent_frames > 1 {
                    println!("   concurrency: max_concurrent_frames={}", cfg.max_concurrent_frames);
                }
                if report.dst_runs > 0 {
                    println!(
                        "   DST: {} seeded runs, {} steps (seed={})",
                        report.dst_runs,
                        report.dst_steps,
                        cfg.dst_seed.unwrap_or(0)
                    );
                }
                if !cps.is_empty() {
                    println!("   reachable checkpoints: @{}", cps.join(", @"));
                }
                if !dead.is_empty() {
                    println!(
                        "   warning (anti-vacuity): unreachable checkpoint(s): @{}",
                        dead.join(", @")
                    );
                }
                if report.truncated {
                    println!(
                        "   warning: state space truncated at max_states={}",
                        cfg.max_states
                    );
                }
                if report.u64_bound_clipped {
                    println!(
                        "   note: u64_bound_clipped=true (some u64 transitions exceeded max_u64_bound={}; verify unbounded safety with `--emit lean`)",
                        cfg.max_u64_bound
                    );
                }
                ExitCode::SUCCESS
            }
        }
    }
}

fn cmd_diff(args: &[String]) -> ExitCode {
    if args.len() < 2 {
        eprintln!("usage: ilvm diff <v1.ilvm> <v2.ilvm> [--bidirectional]");
        return ExitCode::FAILURE;
    }
    let mut bidirectional = false;
    for opt in &args[2..] {
        match opt.as_str() {
            "--bidirectional" => bidirectional = true,
            other => {
                eprintln!("error: unknown option '{other}' (expected --bidirectional)");
                return ExitCode::FAILURE;
            }
        }
    }
    let Ok(v1_src) = read_src(&args[0]) else {
        return ExitCode::FAILURE;
    };
    let Ok(v2_src) = read_src(&args[1]) else {
        return ExitCode::FAILURE;
    };

    if bidirectional {
        return match diff_bidirectional_sources(&v1_src, &v2_src, &CheckConfig::default()) {
            Err(diags) => {
                for d in diags {
                    eprintln!("{d}");
                }
                ExitCode::FAILURE
            }
            Ok(report) => {
                let fwd = &report.forward;
                let rev = &report.rollback;
                if report.is_compatible() {
                    println!(
                        "OK bidirectional canary upgrade & rollback v{} <-> v{}:",
                        fwd.from_version, fwd.to_version
                    );
                    println!(
                        "  forward  v{} -> v{}: {} checkpoints mapped, {} reachable states verified",
                        fwd.from_version,
                        fwd.to_version,
                        fwd.checkpoint_mappings.len(),
                        fwd.states_migrated_and_verified
                    );
                    for (from, to) in &fwd.checkpoint_mappings {
                        println!("    @{from} => @{to}");
                    }
                    println!(
                        "  rollback v{} -> v{}: {} checkpoints mapped, {} reachable states verified",
                        rev.from_version,
                        rev.to_version,
                        rev.checkpoint_mappings.len(),
                        rev.states_migrated_and_verified
                    );
                    for (from, to) in &rev.checkpoint_mappings {
                        println!("    @{from} => @{to}");
                    }
                    ExitCode::SUCCESS
                } else {
                    if !fwd.is_compatible() {
                        eprintln!(
                            "FAIL forward upgrade v{} -> v{} has {} issue(s):",
                            fwd.from_version,
                            fwd.to_version,
                            fwd.issues.len()
                        );
                        for d in &fwd.issues {
                            eprintln!("  - {d}");
                        }
                    }
                    if !rev.is_compatible() {
                        eprintln!(
                            "FAIL canary rollback v{} -> v{} has {} issue(s):",
                            rev.from_version,
                            rev.to_version,
                            rev.issues.len()
                        );
                        for d in &rev.issues {
                            eprintln!("  - {d}");
                        }
                    }
                    ExitCode::FAILURE
                }
            }
        };
    }

    match diff_sources(&v1_src, &v2_src, &CheckConfig::default()) {
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            ExitCode::FAILURE
        }
        Ok(report) => {
            if report.is_compatible() {
                println!(
                    "OK rolling upgrade v{} -> v{}: {} checkpoints mapped, {} reachable v{} states migrated & verified against all v{} invariants.",
                    report.from_version,
                    report.to_version,
                    report.checkpoint_mappings.len(),
                    report.states_migrated_and_verified,
                    report.from_version,
                    report.to_version
                );
                for (from, to) in &report.checkpoint_mappings {
                    println!("   @{from} => @{to}");
                }
                ExitCode::SUCCESS
            } else {
                eprintln!(
                    "FAIL rolling upgrade v{} -> v{} has {} issue(s):",
                    report.from_version,
                    report.to_version,
                    report.issues.len()
                );
                for d in &report.issues {
                    eprintln!("  - {d}");
                }
                ExitCode::FAILURE
            }
        }
    }
}

fn cmd_inspect(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!("usage: ilvm inspect <file.ilvm>");
        return ExitCode::FAILURE;
    };
    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    match compile_source(&src) {
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            ExitCode::FAILURE
        }
        Ok(ir) => {
            println!("module {} v{}", ir.name, ir.version);
            println!("state {} ({} fields):", ir.state_name, ir.fields.len());
            for f in &ir.fields {
                let mut flags = Vec::new();
                if f.monotonic {
                    flags.push("monotonic");
                }
                if f.ghost {
                    flags.push("ghost");
                }
                let flag_str = if flags.is_empty() {
                    String::new()
                } else {
                    format!(" [{}]", flags.join(", "))
                };
                println!("  - {}: {}{}", f.name, f.ty, flag_str);
            }
            println!("invariants ({}):", ir.invariants.len());
            for inv in &ir.invariants {
                println!("  - {}: {}", inv.id, inv.description);
            }
            println!("lowered checkpoints ({}):", ir.all_checkpoints().len());
            for (flow, cp) in ir.all_checkpoints() {
                let caps: Vec<String> = cp
                    .live_locals
                    .iter()
                    .map(|(n, t)| format!("{n}: {t}"))
                    .collect();
                if let Some(qspec) = &cp.quorum {
                    println!(
                        "  - flow `{}` @{} (v{}_{}) -> quorum({} of {}) | captured: [{}]",
                        flow.name,
                        cp.label,
                        ir.version,
                        cp.variant_name,
                        qspec.required,
                        qspec.branches.len(),
                        caps.join(", ")
                    );
                } else {
                    println!(
                        "  - flow `{}` @{} (v{}_{}) -> effect `{}` | captured: [{}]",
                        flow.name,
                        cp.label,
                        ir.version,
                        cp.variant_name,
                        cp.effect,
                        caps.join(", ")
                    );
                }
            }
            ExitCode::SUCCESS
        }
    }
}

fn cmd_build(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!(
            "usage: ilvm build <file.ilvm> --emit rust,ts,go,java,quint,tla,lean,mermaid [--adapter react,effect] [--layout single|fvdd] [--no-std] [--out <dir>]"
        );
        return ExitCode::FAILURE;
    };
    let mut targets = Vec::new();
    let mut ts_adapters = Vec::new();
    let mut out_dir = PathBuf::from("out");
    let mut fvdd_layout = false;
    let mut no_std = false;
    let mut shadow_probe = false;
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--emit"
            && let Some(list) = args.get(i + 1)
        {
            for item in list.split(',') {
                match Target::parse(item) {
                    Some(t) => targets.push(t),
                    None => {
                        eprintln!("error: unknown emit target '{item}' (expected rust, ts, go, java, quint, tla, lean, mermaid)");
                        return ExitCode::FAILURE;
                    }
                }
            }
            i += 2;
            continue;
        }
        if args[i] == "--adapter"
            && let Some(list) = args.get(i + 1)
        {
            for item in list.split(',') {
                match TsAdapter::parse(item) {
                    Some(a) => ts_adapters.push(a),
                    None => {
                        eprintln!("error: unknown --adapter '{item}' (expected react, effect)");
                        return ExitCode::FAILURE;
                    }
                }
            }
            i += 2;
            continue;
        }
        if args[i] == "--layout"
            && let Some(layout) = args.get(i + 1)
        {
            match layout.as_str() {
                "single" => fvdd_layout = false,
                "fvdd" => fvdd_layout = true,
                other => {
                    eprintln!("error: unknown --layout '{other}' (expected single or fvdd)");
                    return ExitCode::FAILURE;
                }
            }
            i += 2;
            continue;
        }
        if args[i] == "--no-std" {
            no_std = true;
            i += 1;
            continue;
        }
        if args[i] == "--shadow-probe" {
            shadow_probe = true;
            i += 1;
            continue;
        }
        if args[i] == "--out"
            && let Some(dir) = args.get(i + 1)
        {
            out_dir = PathBuf::from(dir);
            i += 2;
            continue;
        }
        i += 1;
    }
    if targets.is_empty() {
        targets.push(Target::Rust);
    }

    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    // Always verify safety invariants & liveness before emitting production artifacts (Fail-Closed)
    let (ir, report) = match check_source(&src, &CheckConfig::default()) {
        Ok(res) => res,
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            return ExitCode::FAILURE;
        }
    };
    if let Some(cex) = report.violation {
        eprintln!(
            "REFUSED TO BUILD: invariant [{}] violated — {}",
            cex.invariant_id, cex.business_description
        );
        return ExitCode::FAILURE;
    }
    if let Some(lv) = report.liveness_violation {
        eprintln!(
            "REFUSED TO BUILD: liveness [{} | {}] violated — {}",
            lv.property_id, lv.kind, lv.business_description
        );
        return ExitCode::FAILURE;
    }

    if let Err(e) = fs::create_dir_all(&out_dir) {
        eprintln!("error: cannot create output directory '{}': {e}", out_dir.display());
        return ExitCode::FAILURE;
    }

    let rust_opts = RustEmitOptions {
        no_std,
        shadow_probe,
    };
    for target in targets {
        if target == Target::Rust && fvdd_layout {
            let sub_dir = out_dir.join(format!("{}_v{}", ir.name, ir.version));
            if let Err(e) = fs::create_dir_all(&sub_dir) {
                eprintln!("error: cannot create FVDD output dir '{}': {e}", sub_dir.display());
                return ExitCode::FAILURE;
            }
            for (fname, code) in emit_rust_fvdd_layout(&ir, rust_opts) {
                let dest = sub_dir.join(&fname);
                if let Err(e) = fs::write(&dest, code) {
                    eprintln!("error: failed to write '{}': {e}", dest.display());
                    return ExitCode::FAILURE;
                }
                println!("emitted {}", dest.display());
            }
            continue;
        }
        let code = if target == Target::Rust {
            emit_rust_with_options(&ir, rust_opts)
        } else {
            emit_target(&ir, target)
        };
        let file_name = target.output_file_name(&ir);
        let dest = Path::new(&out_dir).join(&file_name);
        if let Err(e) = fs::write(&dest, code) {
            eprintln!("error: failed to write '{}': {e}", dest.display());
            return ExitCode::FAILURE;
        }
        println!("emitted {}", dest.display());
        if target == Target::TypeScript {
            for adapter in &ts_adapters {
                let ad_name = adapter.output_file_name(&ir);
                let ad_dest = Path::new(&out_dir).join(&ad_name);
                if let Err(e) = fs::write(&ad_dest, emit_ts_adapter(&ir, *adapter)) {
                    eprintln!("error: failed to write '{}': {e}", ad_dest.display());
                    return ExitCode::FAILURE;
                }
                println!("emitted {}", ad_dest.display());
            }
        }
        if target == Target::Tla {
            let cfg_name = format!("{}_v{}.cfg", ir.name, ir.version);
            let cfg_dest = Path::new(&out_dir).join(&cfg_name);
            if let Err(e) = fs::write(&cfg_dest, emit_tla_cfg(&ir)) {
                eprintln!("error: failed to write '{}': {e}", cfg_dest.display());
                return ExitCode::FAILURE;
            }
            println!("emitted {}", cfg_dest.display());
        }
    }

    ExitCode::SUCCESS
}

fn cmd_graph(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!("usage: ilvm graph <file.ilvm> [--out <file.mmd>]");
        return ExitCode::FAILURE;
    };
    let mut out_path: Option<String> = None;
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--out"
            && let Some(p) = args.get(i + 1)
        {
            out_path = Some(p.clone());
            i += 2;
            continue;
        }
        i += 1;
    }
    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    match check_source(&src, &CheckConfig::default()) {
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            ExitCode::FAILURE
        }
        Ok((ir, report)) => {
            let mmd = emit_mermaid(&ir, report.violation.as_ref());
            if let Some(dest) = out_path {
                if let Err(e) = fs::write(&dest, mmd) {
                    eprintln!("error: failed to write '{dest}': {e}");
                    return ExitCode::FAILURE;
                }
                println!("emitted Mermaid graph to {dest}");
            } else {
                print!("{mmd}");
            }
            ExitCode::SUCCESS
        }
    }
}

fn cmd_trace_check(args: &[String]) -> ExitCode {
    if args.len() < 2 {
        eprintln!("usage: ilvm trace-check <spec.ilvm> <actual.jsonl>");
        return ExitCode::FAILURE;
    }
    let Ok(spec_src) = read_src(&args[0]) else {
        return ExitCode::FAILURE;
    };
    let Ok(jsonl) = read_src(&args[1]) else {
        return ExitCode::FAILURE;
    };
    match validate_trace_from_source(&spec_src, &jsonl) {
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            ExitCode::FAILURE
        }
        Ok((ir, report)) => {
            if let Some(fail) = report.failure {
                eprintln!("FAIL trace-check against `{}` v{}:", ir.name, ir.version);
                eprintln!("  {fail}");
                eprintln!("  state at failure: {}", report.final_state_summary);
                ExitCode::FAILURE
            } else {
                println!(
                    "OK trace-check `{}` v{}: {} events verified, final state: {}",
                    ir.name, ir.version, report.lines_checked, report.final_state_summary
                );
                if !report.checkpoints_observed.is_empty() {
                    println!(
                        "   checkpoints traversed: @{}",
                        report.checkpoints_observed.join(" -> @")
                    );
                }
                ExitCode::SUCCESS
            }
        }
    }
}

fn cmd_traces(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!("usage: ilvm traces <file.ilvm> [--out <file.json>]");
        return ExitCode::FAILURE;
    };
    let mut out_path: Option<String> = None;
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--out"
            && let Some(p) = args.get(i + 1)
        {
            out_path = Some(p.clone());
            i += 2;
            continue;
        }
        i += 1;
    }
    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    match traces_from_source(&src, &CheckConfig::default()) {
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            ExitCode::FAILURE
        }
        Ok((ir, suite, json)) => {
            if let Some(dest) = out_path {
                if let Err(e) = fs::write(&dest, json) {
                    eprintln!("error: failed to write '{dest}': {e}");
                    return ExitCode::FAILURE;
                }
                println!(
                    "emitted {} language-agnostic trace cases for `{}` v{} to {dest}",
                    suite.cases.len(),
                    ir.name,
                    ir.version
                );
            } else {
                print!("{json}");
            }
            ExitCode::SUCCESS
        }
    }
}

fn cmd_trace_coverage(args: &[String]) -> ExitCode {
    if args.len() < 2 {
        eprintln!(
            "usage: ilvm trace-coverage <spec.ilvm> <trace1.jsonl> [trace2.jsonl ...] [--min-checkpoint-pct N] [--min-outcome-pct N]"
        );
        return ExitCode::FAILURE;
    }
    let spec_path = &args[0];
    let mut trace_paths: Vec<String> = Vec::new();
    let mut min_cp_pct: usize = 0;
    let mut min_out_pct: usize = 0;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--min-checkpoint-pct" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                {
                    min_cp_pct = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --min-checkpoint-pct requires an integer 0..=100");
                return ExitCode::FAILURE;
            }
            "--min-outcome-pct" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                {
                    min_out_pct = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --min-outcome-pct requires an integer 0..=100");
                return ExitCode::FAILURE;
            }
            other => {
                trace_paths.push(other.to_string());
                i += 1;
            }
        }
    }
    if trace_paths.is_empty() {
        eprintln!("error: provide at least one runtime JSONL trace file");
        return ExitCode::FAILURE;
    }

    let Ok(spec_src) = read_src(spec_path) else {
        return ExitCode::FAILURE;
    };
    let mut loaded: Vec<(String, String)> = Vec::new();
    for p in &trace_paths {
        let Ok(content) = read_src(p) else {
            return ExitCode::FAILURE;
        };
        loaded.push((p.clone(), content));
    }
    let refs: Vec<(&str, &str)> = loaded
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();

    match trace_coverage_from_source(&spec_src, &refs, &CheckConfig::default()) {
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            ExitCode::FAILURE
        }
        Ok((ir, rep)) => {
            if !rep.is_valid() {
                eprintln!(
                    "FAIL trace-coverage `{}` v{}: {} invalid trace(s):",
                    ir.name,
                    ir.version,
                    rep.invalid_traces.len()
                );
                for (label, err) in &rep.invalid_traces {
                    eprintln!("  [{label}] {err}");
                }
                return ExitCode::FAILURE;
            }

            let cp_pct = rep.checkpoint_coverage_pct();
            let out_pct = rep.outcome_coverage_pct();
            println!(
                "trace-coverage `{}` v{}: {} trace(s), {} events",
                ir.name, ir.version, rep.total_traces, rep.total_events
            );
            println!(
                "  checkpoints: {}/{} ({cp_pct}%)",
                rep.covered_checkpoints.len(),
                rep.reachable_checkpoints.len()
            );
            println!(
                "  outcomes:    {}/{} ({out_pct}%)",
                rep.covered_outcomes.len(),
                rep.reachable_outcomes.len()
            );
            if !rep.missing_checkpoints.is_empty() {
                println!(
                    "  uncovered checkpoints: @{}",
                    rep.missing_checkpoints.join(", @")
                );
            }
            if !rep.missing_outcomes.is_empty() {
                println!("  uncovered fault/outcome branches:");
                for (cp, out) in &rep.missing_outcomes {
                    println!("    - @{cp} -> {out}");
                }
            }

            if cp_pct < min_cp_pct {
                eprintln!(
                    "FAIL: checkpoint coverage {cp_pct}% is below --min-checkpoint-pct {min_cp_pct}%"
                );
                return ExitCode::FAILURE;
            }
            if out_pct < min_out_pct {
                eprintln!(
                    "FAIL: outcome coverage {out_pct}% is below --min-outcome-pct {min_out_pct}%"
                );
                return ExitCode::FAILURE;
            }
            println!("OK trace-coverage gate passed.");
            ExitCode::SUCCESS
        }
    }
}

fn cmd_ledger_check(args: &[String]) -> ExitCode {
    let Some(ledger_path) = args.first() else {
        eprintln!(
            "usage: ilvm ledger-check <invariants.md> [--root <dir>] [--require-prefix INV-S,INV-L,INV-SEC] [--no-path-check]"
        );
        return ExitCode::FAILURE;
    };
    let mut root_dir = PathBuf::from(".");
    let mut cfg = LedgerCheckConfig::default();
    let mut check_paths = true;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--root" => {
                if let Some(p) = args.get(i + 1) {
                    root_dir = PathBuf::from(p);
                    i += 2;
                    continue;
                }
                eprintln!("error: --root requires a directory path");
                return ExitCode::FAILURE;
            }
            "--require-prefix" => {
                if let Some(list) = args.get(i + 1) {
                    for item in list.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                        cfg.required_prefixes.push(item.to_string());
                    }
                    i += 2;
                    continue;
                }
                eprintln!("error: --require-prefix requires a comma-separated list");
                return ExitCode::FAILURE;
            }
            "--no-path-check" => {
                check_paths = false;
                i += 1;
            }
            other => {
                eprintln!("error: unknown option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    let Ok(markdown) = read_src(ledger_path) else {
        return ExitCode::FAILURE;
    };
    let report = check_ledger_markdown(&markdown, &cfg);
    let mut all_errors = report.errors.clone();
    if check_paths {
        let missing = verify_ledger_paths(&report, |rel| root_dir.join(rel).exists());
        all_errors.extend(missing);
    }

    if !all_errors.is_empty() {
        eprintln!(
            "FAIL ledger-check `{ledger_path}` ({} error(s)):",
            all_errors.len()
        );
        for err in &all_errors {
            eprintln!("  {err}");
        }
        return ExitCode::FAILURE;
    }

    let breakdown: Vec<String> = report
        .prefix_counts
        .iter()
        .map(|(k, v)| format!("{k}={v}"))
        .collect();
    println!(
        "OK ledger-check `{ledger_path}`: {} invariant(s) [{}], {} file path reference(s) verified{}.",
        report.entries.len(),
        breakdown.join(", "),
        report.path_refs.len(),
        if check_paths {
            format!(" under {}", root_dir.display())
        } else {
            " (path check skipped)".to_string()
        }
    );
    ExitCode::SUCCESS
}

fn cmd_fsm_scan(args: &[String]) -> ExitCode {
    let Some(target_path_str) = args.first() else {
        eprintln!(
            "usage: ilvm fsm-scan <file_or_dir> [--ast] [--core <pure_dir>] [--purity-check] [--scaffold <Type>] [--max-suspects N] [--format text|json]"
        );
        return ExitCode::FAILURE;
    };
    let target_path = PathBuf::from(target_path_str);
    let mut core_dir: Option<PathBuf> = None;
    let mut purity_check = false;
    let mut use_ast = false;
    let mut scaffold_type: Option<String> = None;
    let mut max_suspects: usize = 25;
    let mut min_score: u16 = 0;
    let mut json_output = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--ast" => {
                use_ast = true;
                i += 1;
            }
            "--scaffold" => {
                if let Some(name) = args.get(i + 1) {
                    scaffold_type = Some(name.clone());
                    use_ast = true;
                    i += 2;
                    continue;
                }
                eprintln!("error: --scaffold requires a struct/class name");
                return ExitCode::FAILURE;
            }
            "--core" => {
                if let Some(p) = args.get(i + 1) {
                    core_dir = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --core requires a directory path");
                return ExitCode::FAILURE;
            }
            "--purity-check" => {
                purity_check = true;
                i += 1;
            }
            "--max-suspects" | "--top" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                {
                    max_suspects = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: {} requires an integer", args[i]);
                return ExitCode::FAILURE;
            }
            "--min-score" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(s) = v.parse::<u16>()
                {
                    min_score = s;
                    i += 2;
                    continue;
                }
                eprintln!("error: --min-score requires an integer (0..=100)");
                return ExitCode::FAILURE;
            }
            "--format" => {
                if let Some(fmt) = args.get(i + 1) {
                    match fmt.as_str() {
                        "json" => json_output = true,
                        "text" => json_output = false,
                        other => {
                            eprintln!("error: unknown --format '{other}' (expected text or json)");
                            return ExitCode::FAILURE;
                        }
                    }
                    i += 2;
                    continue;
                }
                eprintln!("error: --format requires 'text' or 'json'");
                return ExitCode::FAILURE;
            }
            other => {
                eprintln!("error: unknown option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    // Automatically activate real AST+CFG mode when pointing directly at a TS/JS or Python file
    if target_path.is_file()
        && let Some(ext) = target_path.extension().and_then(|e| e.to_str())
        && matches!(ext, "ts" | "tsx" | "mts" | "cts" | "js" | "jsx" | "mjs" | "cjs" | "py")
    {
        use_ast = true;
    }

    let Ok(target_canon) = fs::canonicalize(&target_path) else {
        eprintln!("error: path '{}' does not exist", target_path.display());
        return ExitCode::FAILURE;
    };

    // Real AST + intra-procedural CFG mode (Rust `syn` + TypeScript `oxc_parser`)
    if use_ast {
        let core_canon = match &core_dir {
            Some(p) => match fs::canonicalize(p) {
                Ok(c) => Some(c),
                Err(e) => {
                    eprintln!("error: --core '{}' not accessible: {e}", p.display());
                    return ExitCode::FAILURE;
                }
            },
            None => None,
        };

        let mut source_files: Vec<PathBuf> = Vec::new();
        if target_canon.is_file() {
            source_files.push(target_canon.clone());
        } else {
            collect_rust_and_ts_prod_files(&target_canon, &mut source_files);
            source_files.sort();
        }

        let mut loaded: Vec<(String, String, bool)> = Vec::new();
        for path in &source_files {
            let Ok(content) = fs::read_to_string(path) else {
                continue;
            };
            let rel = if target_canon.is_file() {
                path.file_name()
                    .map(|n| n.to_string_lossy().to_string())
                    .unwrap_or_else(|| path.to_string_lossy().to_string())
            } else {
                path.strip_prefix(&target_canon)
                    .unwrap_or(path)
                    .to_string_lossy()
                    .replace('\\', "/")
            };
            let is_core = core_canon
                .as_ref()
                .is_some_and(|cc| path.starts_with(cc));
            loaded.push((rel, content, is_core));
        }

        let ast_input = loaded
            .iter()
            .filter(|(_, _, is_core)| !*is_core)
            .map(|(p, s, _)| (p.as_str(), s.as_str()));
        let mut ast_report = scan_sources_with_options(
            ast_input,
            ScanOptions {
                audit_outer_enums: core_canon.is_some(),
                heuristic_audit: false,
            },
        );
        if min_score > 0 {
            ast_report
                .findings
                .retain(|f| f.signal_score() >= min_score);
        }

        if let Some(target_type) = &scaffold_type {
            if let Some(matrix) = ast_report
                .matrices
                .iter()
                .find(|m| &m.type_name == target_type)
            {
                print!("{}", scaffold_ilvm_from_matrix(matrix));
                return ExitCode::SUCCESS;
            }
            eprintln!(
                "error: type '{target_type}' not found among discovered state matrices ({} matrices discovered)",
                ast_report.matrices.len()
            );
            return ExitCode::FAILURE;
        }

        // Optionally run pure-core Sans-I/O purity gate across Rust + TS/Python/Go/Java core files
        let mut purity_failed = false;
        if purity_check {
            let rust_core_input = loaded
                .iter()
                .filter(|(p, _, _)| p.ends_with(".rs"))
                .map(|(p, s, c)| (p.as_str(), s.as_str(), *c || core_canon.is_none()));
            let rust_purity_rep = scan_rust_files(rust_core_input, true);
            let multilang_core_input = loaded
                .iter()
                .filter(|(p, _, c)| !p.ends_with(".rs") && (*c || core_canon.is_none()))
                .map(|(p, s, _)| (p.as_str(), s.as_str()));
            let ml_purity_rep = ilvm_scan::purity::check_multilang_purity(multilang_core_input);
            let total_core_files =
                rust_purity_rep.core_files_scanned + ml_purity_rep.files_scanned;
            let total_violations =
                rust_purity_rep.purity_violations.len() + ml_purity_rep.violations.len();
            if total_core_files == 0 {
                purity_failed = true;
                if !json_output {
                    eprintln!(
                        "FAIL purity-check: 0 supported pure-core source files found under `{}` (fail-closed).",
                        target_path.display()
                    );
                }
            } else if total_violations > 0 {
                purity_failed = true;
                if !json_output {
                    eprintln!(
                        "FAIL purity-check: {} violation(s) found across {} pure-core file(s):",
                        total_violations, total_core_files
                    );
                    for v in &rust_purity_rep.purity_violations {
                        eprintln!("  {}:{}: forbidden {} (`{}`)", v.file, v.line, v.rule, v.token);
                    }
                    for v in &ml_purity_rep.violations {
                        eprintln!("  {}:{}: forbidden {} (`{}`)", v.file, v.line, v.rule, v.token);
                    }
                }
            } else if !json_output {
                println!(
                    "OK purity-check: 0 forbidden impure constructs across {} pure-core file(s).",
                    total_core_files
                );
            }
        }

        if json_output {
            print!("{}", ast_report.format_json());
            return if purity_failed {
                ExitCode::FAILURE
            } else {
                ExitCode::SUCCESS
            };
        }

        println!(
            "fsm-scan --ast `{}`: {} file(s) scanned (Rust={}, TypeScript={}, Python={}, Go={}, Java={})",
            target_path.display(),
            ast_report.files_scanned,
            ast_report.rust_files,
            ast_report.ts_files,
            ast_report.py_files,
            ast_report.go_files,
            ast_report.java_files
        );
        let bug_class_count = ast_report
            .findings
            .iter()
            .filter(|f| {
                !matches!(
                    f.kind,
                    ilvm_scan::model::FindingKind::ImplicitFsm
                        | ilvm_scan::model::FindingKind::OuterStatefulEnum
                )
            })
            .count();
        println!(
            "  AST+CFG findings: {} total ({} HIGH; {} bug-class alerts, {} structural), {} state matrices",
            ast_report.findings.len(),
            ast_report.high_count(),
            bug_class_count,
            ast_report.findings.len().saturating_sub(bug_class_count),
            ast_report.matrices.len()
        );
        let wl = &ast_report.workspace_links;
        if wl.total_links() > 0 {
            println!(
                "  workspace index links: {} total (rust_cross_impls={}, rust_wrapper_inners={}, cross_file_superclasses={}, cross_file_super_calls={})",
                wl.total_links(),
                wl.cross_file_impls,
                wl.wrapper_inner_links,
                wl.cross_file_superclasses,
                wl.cross_file_super_calls,
            );
        }
        let prioritized_findings = ast_report.prioritized_findings();
        for f in prioritized_findings.iter().take(max_suspects) {
            let meth = f
                .method_name
                .as_deref()
                .map(|m| format!("::{m}"))
                .unwrap_or_default();
            let scope = f
                .caller_scope
                .as_deref()
                .filter(|s| *s != "public")
                .map(|s| format!(" [{s}]"))
                .unwrap_or_default();
            let pat_tag = if !f.patterns.is_empty()
                && !matches!(f.kind, ilvm_scan::model::FindingKind::ImplicitFsm)
            {
                format!(" [{}]", f.patterns.join("+"))
            } else {
                String::new()
            };
            println!(
                "    - [score={}][{}][{}]{}{} {}:{} `{}{}` — {}",
                f.signal_score(),
                f.severity.as_str(),
                f.kind.as_str(),
                pat_tag,
                scope,
                f.file,
                f.line,
                f.type_name,
                meth,
                f.summary
            );
        }
        if ast_report.findings.len() > max_suspects {
            println!(
                "    ... ({} more; pass --max-suspects {} to see all)",
                ast_report.findings.len() - max_suspects,
                ast_report.findings.len()
            );
        }
        if !ast_report.parse_errors.is_empty() {
            println!("  parse warnings: {}", ast_report.parse_errors.len());
        }
        return if purity_failed {
            ExitCode::FAILURE
        } else {
            ExitCode::SUCCESS
        };
    }

    // Fast L1 lexer mode (zero-dep Rust scanner + multi-language pure-core gate)
    if purity_check && core_dir.is_none() {
        core_dir = Some(target_path.clone());
    }
    let core_canon = match &core_dir {
        Some(p) => match fs::canonicalize(p) {
            Ok(c) => Some(c),
            Err(e) => {
                eprintln!("error: --core '{}' not accessible: {e}", p.display());
                return ExitCode::FAILURE;
            }
        },
        None => None,
    };

    if purity_check {
        let mut all_source_files: Vec<PathBuf> = Vec::new();
        if target_canon.is_file() {
            all_source_files.push(target_canon.clone());
        } else {
            collect_rust_and_ts_prod_files(&target_canon, &mut all_source_files);
            all_source_files.sort();
        }
        let has_non_rust = all_source_files
            .iter()
            .any(|p| p.extension().and_then(|e| e.to_str()) != Some("rs"));
        if has_non_rust || all_source_files.is_empty() {
            let mut loaded_all: Vec<(String, String, bool)> = Vec::new();
            for path in &all_source_files {
                let Ok(content) = fs::read_to_string(path) else {
                    continue;
                };
                let rel = if target_canon.is_file() {
                    path.file_name()
                        .map(|n| n.to_string_lossy().to_string())
                        .unwrap_or_else(|| path.to_string_lossy().to_string())
                } else {
                    path.strip_prefix(&target_canon)
                        .unwrap_or(path)
                        .to_string_lossy()
                        .replace('\\', "/")
                };
                let is_core = core_canon
                    .as_ref()
                    .is_some_and(|cc| path.starts_with(cc));
                loaded_all.push((rel, content, is_core));
            }
            let rust_rep = scan_rust_files(
                loaded_all
                    .iter()
                    .filter(|(p, _, _)| p.ends_with(".rs"))
                    .map(|(p, s, c)| (p.as_str(), s.as_str(), *c)),
                true,
            );
            let ml_rep = ilvm_scan::purity::check_multilang_purity(
                loaded_all
                    .iter()
                    .filter(|(p, _, c)| !p.ends_with(".rs") && *c)
                    .map(|(p, s, _)| (p.as_str(), s.as_str())),
            );
            let total_core_files = rust_rep.core_files_scanned + ml_rep.files_scanned;
            let total_violations =
                rust_rep.purity_violations.len() + ml_rep.violations.len();
            if json_output {
                let mut viol_json = Vec::new();
                for v in &rust_rep.purity_violations {
                    viol_json.push(format!(
                        "{{\"file\":\"{}\",\"line\":{},\"language\":\"rust\",\"rule\":\"{}\",\"token\":\"{}\"}}",
                        v.file.replace('\\', "\\\\").replace('"', "\\\""),
                        v.line,
                        v.rule.replace('"', "\\\""),
                        v.token.replace('\\', "\\\\").replace('"', "\\\""),
                    ));
                }
                for v in &ml_rep.violations {
                    viol_json.push(format!(
                        "{{\"file\":\"{}\",\"line\":{},\"language\":\"{}\",\"rule\":\"{}\",\"token\":\"{}\"}}",
                        v.file.replace('\\', "\\\\").replace('"', "\\\""),
                        v.line,
                        v.language.as_str(),
                        v.rule.replace('"', "\\\""),
                        v.token.replace('\\', "\\\\").replace('"', "\\\""),
                    ));
                }
                println!(
                    "{{\"files_scanned\":{},\"core_files_scanned\":{},\"rust_files\":{},\"ts_files\":{},\"py_files\":{},\"go_files\":{},\"java_files\":{},\"purity_violations\":[{}]}}",
                    loaded_all.len(),
                    total_core_files,
                    rust_rep.core_files_scanned,
                    ml_rep.ts_files,
                    ml_rep.py_files,
                    ml_rep.go_files,
                    ml_rep.java_files,
                    viol_json.join(","),
                );
                return if total_core_files == 0 || total_violations > 0 {
                    ExitCode::FAILURE
                } else {
                    ExitCode::SUCCESS
                };
            }
            println!(
                "fsm-scan `{}`: {} pure-core file(s) scanned (Rust={}, TypeScript={}, Python={}, Go={}, Java={})",
                target_path.display(),
                total_core_files,
                rust_rep.core_files_scanned,
                ml_rep.ts_files,
                ml_rep.py_files,
                ml_rep.go_files,
                ml_rep.java_files
            );
            if total_core_files == 0 {
                eprintln!(
                    "FAIL purity-check: 0 supported pure-core source files found under `{}` (fail-closed).",
                    target_path.display()
                );
                return ExitCode::FAILURE;
            }
            if total_violations == 0 {
                println!(
                    "OK purity-check: 0 forbidden impure constructs across {} pure-core file(s).",
                    total_core_files
                );
                return ExitCode::SUCCESS;
            }
            eprintln!(
                "FAIL purity-check: {} violation(s) found inside pure core:",
                total_violations
            );
            for v in &rust_rep.purity_violations {
                eprintln!("  {}:{}: forbidden {} (`{}`)", v.file, v.line, v.rule, v.token);
            }
            for v in &ml_rep.violations {
                eprintln!("  {}:{}: forbidden {} (`{}`)", v.file, v.line, v.rule, v.token);
            }
            return ExitCode::FAILURE;
        }
    }

    let mut rust_files: Vec<PathBuf> = Vec::new();
    if target_canon.is_file() {
        rust_files.push(target_canon.clone());
    } else {
        collect_rust_prod_files(&target_canon, &mut rust_files);
        rust_files.sort();
    }

    let mut loaded: Vec<(String, String, bool)> = Vec::new();
    for path in &rust_files {
        let Ok(content) = fs::read_to_string(path) else {
            continue;
        };
        let rel = if target_canon.is_file() {
            path.file_name()
                .map(|n| n.to_string_lossy().to_string())
                .unwrap_or_else(|| path.to_string_lossy().to_string())
        } else {
            path.strip_prefix(&target_canon)
                .unwrap_or(path)
                .to_string_lossy()
                .replace('\\', "/")
        };
        let is_core = core_canon
            .as_ref()
            .is_some_and(|cc| path.starts_with(cc));
        loaded.push((rel, content, is_core));
    }

    let scan_input = loaded
        .iter()
        .map(|(p, s, c)| (p.as_str(), s.as_str(), *c));
    let report = scan_rust_files(scan_input, purity_check);

    if json_output {
        print!("{}", format_fsm_scan_json(&report));
        if purity_check && !report.purity_violations.is_empty() {
            return ExitCode::FAILURE;
        }
        return ExitCode::SUCCESS;
    }

    println!(
        "fsm-scan `{}`: {} Rust prod file(s) scanned ({} in pure core)",
        target_path.display(),
        report.files_scanned,
        report.core_files_scanned
    );
    println!(
        "  explicit state-machine enums: {} total ({} in pure core, {} in shell/outer)",
        report.explicit_enums.len(),
        report.core_enum_count(),
        report.shell_enum_count()
    );
    if !report.enums_by_group.is_empty() {
        let mut groups: Vec<(&String, &usize)> = report.enums_by_group.iter().collect();
        groups.sort_by(|a, b| b.1.cmp(a.1).then_with(|| a.0.cmp(b.0)));
        let summary: Vec<String> = groups
            .iter()
            .take(10)
            .map(|(g, c)| format!("{g}={c}"))
            .collect();
        println!("  by group: {}", summary.join(", "));
    }

    let shell_suspects: Vec<_> = report
        .implicit_suspects
        .iter()
        .filter(|s| !s.in_core)
        .collect();
    println!(
        "  implicit state-machine suspects outside pure core: {} ({} HIGH confirmed-mutated)",
        shell_suspects.len(),
        report.shell_high_suspect_count()
    );
    for s in shell_suspects.iter().take(max_suspects) {
        let clippy_tag = if s.suppressed_clippy_bools {
            " [allow(struct_excessive_bools)]"
        } else {
            ""
        };
        let field_details: Vec<String> = s
            .fields
            .iter()
            .map(|f| {
                if f.write_lines.is_empty() {
                    format!("{}: {}", f.name, f.ty)
                } else {
                    let preview: Vec<String> = f
                        .write_lines
                        .iter()
                        .take(3)
                        .map(|l| format!("L{l}"))
                        .collect();
                    let extra = if f.write_lines.len() > 3 { "+…" } else { "" };
                    format!("{}: {} (writes:{}{})", f.name, f.ty, preview.join(","), extra)
                }
            })
            .collect();
        println!(
            "    - [{}] {}:{} struct `{}` (~{} states, {} mutated){} -> [{}]",
            s.severity.as_str(),
            s.file,
            s.line,
            s.struct_name,
            s.combo_states,
            s.mutated_flag_count,
            clippy_tag,
            field_details.join("; ")
        );
    }
    if shell_suspects.len() > max_suspects {
        println!(
            "    ... ({} more; pass --max-suspects {} to see all)",
            shell_suspects.len() - max_suspects,
            shell_suspects.len()
        );
    }

    if purity_check {
        if report.purity_violations.is_empty() {
            println!(
                "OK purity-check: 0 forbidden impure constructs across {} pure-core file(s).",
                report.core_files_scanned
            );
        } else {
            eprintln!(
                "FAIL purity-check: {} violation(s) found inside pure core:",
                report.purity_violations.len()
            );
            for v in &report.purity_violations {
                eprintln!(
                    "  {}:{}: forbidden {} (`{}`)",
                    v.file, v.line, v.rule, v.token
                );
            }
            return ExitCode::FAILURE;
        }
    }

    ExitCode::SUCCESS
}

fn cmd_trace_mine(args: &[String]) -> ExitCode {
    if args.is_empty() {
        eprintln!(
            "usage: ilvm trace-mine <trace1.jsonl> [trace2.jsonl ...] [--spec <file.ilvm>] [--out-graph <file.mmd>] [--emit-ilvm <file.ilvm>]"
        );
        return ExitCode::FAILURE;
    }
    let mut trace_paths: Vec<String> = Vec::new();
    let mut spec_path: Option<String> = None;
    let mut out_graph: Option<String> = None;
    let mut emit_ilvm: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--spec" => {
                if let Some(p) = args.get(i + 1) {
                    spec_path = Some(p.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --spec requires a `.ilvm` path");
                return ExitCode::FAILURE;
            }
            "--out-graph" => {
                if let Some(p) = args.get(i + 1) {
                    out_graph = Some(p.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --out-graph requires an output path");
                return ExitCode::FAILURE;
            }
            "--emit-ilvm" => {
                if let Some(p) = args.get(i + 1) {
                    emit_ilvm = Some(p.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --emit-ilvm requires an output path");
                return ExitCode::FAILURE;
            }
            other => {
                trace_paths.push(other.to_string());
                i += 1;
            }
        }
    }
    if trace_paths.is_empty() {
        eprintln!("error: provide at least one JSONL trace file");
        return ExitCode::FAILURE;
    }

    let mut loaded = Vec::new();
    for p in &trace_paths {
        let Ok(c) = read_src(p) else {
            return ExitCode::FAILURE;
        };
        loaded.push((p.clone(), c));
    }
    let spec_src = match &spec_path {
        Some(p) => match read_src(p) {
            Ok(s) => Some(s),
            Err(code) => return code,
        },
        None => None,
    };
    let refs: Vec<(&str, &str)> = loaded
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();

    match trace_mine_from_traces(&refs, spec_src.as_deref()) {
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            ExitCode::FAILURE
        }
        Ok(rep) => {
            println!(
                "trace-mine: {} trace(s), {} events, {} unique transition edge(s)",
                rep.total_traces,
                rep.total_events,
                rep.edges.len()
            );
            if !rep.observed_flows.is_empty() {
                let fls: Vec<&str> = rep.observed_flows.iter().map(String::as_str).collect();
                println!("  flows: {}", fls.join(", "));
            }
            if !rep.observed_effects.is_empty() {
                let effs: Vec<&str> = rep.observed_effects.iter().map(String::as_str).collect();
                println!("  effects: {}", effs.join(", "));
            }
            if !rep.monotonic_candidates.is_empty() {
                let monos: Vec<&str> = rep.monotonic_candidates.iter().map(String::as_str).collect();
                println!("  candidate monotonic fields: {}", monos.join(", "));
            }
            if !rep.undocumented_divergences.is_empty() {
                println!(
                    "  spec divergences ({}):",
                    rep.undocumented_divergences.len()
                );
                for (lbl, d) in &rep.undocumented_divergences {
                    println!("    - [{lbl}] {d}");
                }
            }
            if let Some(dest) = out_graph {
                if let Err(e) = fs::write(&dest, &rep.mermaid_graph) {
                    eprintln!("error: failed to write '{dest}': {e}");
                    return ExitCode::FAILURE;
                }
                println!("  wrote observed Mermaid graph to {dest}");
            }
            if let Some(dest) = emit_ilvm {
                if let Err(e) = fs::write(&dest, &rep.scaffold_ilvm) {
                    eprintln!("error: failed to write '{dest}': {e}");
                    return ExitCode::FAILURE;
                }
                println!("  wrote starter `.ilvm` spec to {dest}");
            }
            ExitCode::SUCCESS
        }
    }
}

fn cmd_mutate(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!("usage: ilvm mutate <file.ilvm> [--min-score N]");
        return ExitCode::FAILURE;
    };
    let mut min_score: usize = 0;
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--min-score"
            && let Some(v) = args.get(i + 1)
            && let Ok(n) = v.parse::<usize>()
        {
            min_score = n;
            i += 2;
            continue;
        }
        i += 1;
    }
    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    match mutate_source(&src, &CheckConfig::default()) {
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            ExitCode::FAILURE
        }
        Ok((_, rep)) => {
            let score = rep.mutation_score_pct();
            println!(
                "mutate `{}`: {}/{} mutants killed ({score}%)",
                rep.module_name, rep.killed, rep.total_mutants
            );
            for r in &rep.results {
                match &r.status {
                    MutantStatus::Killed { invariant_id, .. } => {
                        println!("  [KILLED by {invariant_id}] {} — {}", r.id, r.description);
                    }
                    MutantStatus::Survived => {
                        println!("  [SURVIVED] {} — {}", r.id, r.description);
                    }
                }
            }
            if score < min_score {
                eprintln!("FAIL: mutation score {score}% is below --min-score {min_score}%");
                return ExitCode::FAILURE;
            }
            ExitCode::SUCCESS
        }
    }
}

fn cmd_grammar() -> ExitCode {
    print!("{}", compact_grammar_card());
    ExitCode::SUCCESS
}

fn load_workspace_sources(target: &str) -> Result<Vec<(String, String)>, ExitCode> {
    let target_path = Path::new(target);
    let mut paths = Vec::new();
    if target_path.is_file() {
        paths.push(target_path.to_path_buf());
    } else if target_path.is_dir() {
        collect_rust_and_ts_prod_files(target_path, &mut paths);
    } else {
        eprintln!("error: path '{target}' does not exist");
        return Err(ExitCode::FAILURE);
    }

    let mut loaded = Vec::new();
    for p in paths {
        if let Ok(content) = fs::read_to_string(&p) {
            let rel = p
                .strip_prefix(target_path)
                .ok()
                .filter(|r| !r.as_os_str().is_empty())
                .map(|r| r.to_string_lossy().replace('\\', "/"))
                .unwrap_or_else(|| p.to_string_lossy().replace('\\', "/"));
            loaded.push((rel, content));
        }
    }
    Ok(loaded)
}

fn cmd_fsm_extract(args: &[String]) -> ExitCode {
    let Some(target) = args.first() else {
        eprintln!(
            "usage: ilvm fsm-extract <file_or_dir> --type <Type> [--audit] [--invariant <expr>] [--out <file.ilvm>]"
        );
        return ExitCode::FAILURE;
    };
    let mut target_type: Option<String> = None;
    let mut out_path: Option<String> = None;
    let mut audit_locate = false;
    let mut cli_invariants: Vec<String> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--type" => {
                if let Some(v) = args.get(i + 1) {
                    target_type = Some(v.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --type requires a struct or class name");
                return ExitCode::FAILURE;
            }
            "--out" => {
                if let Some(v) = args.get(i + 1) {
                    out_path = Some(v.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --out requires a file path");
                return ExitCode::FAILURE;
            }
            "--invariant" => {
                if let Some(v) = args.get(i + 1) {
                    cli_invariants.push(v.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --invariant requires an expression (e.g. \"closed => !has_timer\")");
                return ExitCode::FAILURE;
            }
            "--audit" => {
                audit_locate = true;
                i += 1;
            }
            other => {
                eprintln!("error: unknown fsm-extract option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    let Some(tname) = target_type else {
        eprintln!("error: --type <Type> is required for `ilvm fsm-extract`");
        return ExitCode::FAILURE;
    };

    let Ok(loaded) = load_workspace_sources(target) else {
        return ExitCode::FAILURE;
    };
    let refs: Vec<(&str, &str)> = loaded
        .iter()
        .map(|(p, c)| (p.as_str(), c.as_str()))
        .collect();

    let mut fsm = match extract_fsm_from_sources_with_options(
        refs,
        &tname,
        ScanOptions {
            audit_outer_enums: false,
            heuristic_audit: audit_locate,
        },
    ) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::FAILURE;
        }
    };
    if let Err(e) = inject_cli_invariants(&mut fsm, &cli_invariants) {
        eprintln!("error: {e}");
        return ExitCode::FAILURE;
    }

    // Soundness check: verify extracted `.ilvm` parses and validates cleanly via `ilvm-core`
    if let Err(diags) = compile_source(&fsm.ilvm_source) {
        eprintln!("error: extracted `.ilvm` failed internal validation:");
        for d in diags {
            eprintln!("  {d}");
        }
        return ExitCode::FAILURE;
    }

    if let Some(dest) = out_path {
        if let Err(e) = fs::write(&dest, &fsm.ilvm_source) {
            eprintln!("error: failed to write '{dest}': {e}");
            return ExitCode::FAILURE;
        }
        println!(
            "extracted `{}` ({}, {} fields, {} flows) -> {}",
            fsm.type_name,
            fsm.language.as_str(),
            fsm.fields.len(),
            fsm.flows.len(),
            dest
        );
    } else {
        print!("{}", fsm.ilvm_source);
    }
    ExitCode::SUCCESS
}

fn cmd_fsm_check(args: &[String]) -> ExitCode {
    let Some(target) = args.first() else {
        eprintln!(
            "usage: ilvm fsm-check <file_or_dir> [--type <Type>] [--audit] [--invariant <expr>] [--diff-base <ref_or_path>] [--concurrency K] [--max-reachable-states N] [--max-ghost-ratio P] [--max-states N] [--sync <contract.ilvm>] [--update-sync] [--emit-repro <dir>] [--emit-replay <dir>] [--verify-repro] [--runner auto|standalone|vitest|pytest|cargo|go-test|junit] [--replay-seed N] [--replay-depth N] [--format text|json]"
        );
        return ExitCode::FAILURE;
    };

    let mut target_type: Option<String> = None;
    let mut pair_types: Option<(String, String)> = None;
    let mut joint_invariants: Vec<String> = Vec::new();
    let mut strict_ag = false;
    let mut suggest_invariants = false;
    let mut sync_path: Option<String> = None;
    let mut diff_base: Option<String> = None;
    let mut ledger_path: Option<String> = None;
    let mut cli_invariants: Vec<String> = Vec::new();
    let mut emit_repro_dir: Option<PathBuf> = None;
    let mut emit_replay_dir: Option<PathBuf> = None;
    let mut verify_repro = false;
    let mut cegar_max_iters: usize = 5;
    let mut audit_locate = false;
    let mut replay_opts = ReproEmitOptions::default();
    let mut update_sync = false;
    let mut json_output = false;
    let mut seam_output = false;
    let mut cfg = GraphLintConfig::default();

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--type" => {
                if let Some(v) = args.get(i + 1) {
                    target_type = Some(v.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --type requires a struct or class name");
                return ExitCode::FAILURE;
            }
            "--pair" => {
                if let Some(v) = args.get(i + 1)
                    && let Some((a, b)) = v.split_once(',')
                    && !a.trim().is_empty()
                    && !b.trim().is_empty()
                {
                    pair_types = Some((a.trim().to_string(), b.trim().to_string()));
                    i += 2;
                    continue;
                }
                eprintln!("error: --pair requires 'TypeA,TypeB'");
                return ExitCode::FAILURE;
            }
            "--joint-invariant" => {
                if let Some(v) = args.get(i + 1) {
                    joint_invariants.push(v.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --joint-invariant requires an expression (e.g. \"b.torn_down => a.torn_down\")");
                return ExitCode::FAILURE;
            }
            "--strict-ag" => {
                strict_ag = true;
                i += 1;
            }
            "--suggest-invariants" => {
                suggest_invariants = true;
                i += 1;
            }
            "--invariant" => {
                if let Some(v) = args.get(i + 1) {
                    cli_invariants.push(v.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --invariant requires an expression (e.g. \"closed => !has_timer\")");
                return ExitCode::FAILURE;
            }
            "--diff-base" => {
                if let Some(v) = args.get(i + 1) {
                    diff_base = Some(v.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --diff-base requires a git ref (e.g. origin/main) or file/directory path");
                return ExitCode::FAILURE;
            }
            "--ledger" | "--known-issues" => {
                if let Some(v) = args.get(i + 1) {
                    ledger_path = Some(v.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --ledger requires a compiled `.ilvm` ledger path");
                return ExitCode::FAILURE;
            }
            "--concurrency" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(k) = v.parse::<usize>()
                    && k >= 1
                {
                    cfg.max_concurrent_frames = k;
                    i += 2;
                    continue;
                }
                eprintln!("error: --concurrency requires an integer >= 1");
                return ExitCode::FAILURE;
            }
            "--verify-repro" => {
                verify_repro = true;
                i += 1;
            }
            "--cegar-max-iters" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                    && n >= 1
                {
                    cegar_max_iters = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --cegar-max-iters requires an integer >= 1");
                return ExitCode::FAILURE;
            }
            "--runner" => {
                if let Some(v) = args.get(i + 1)
                    && let Some(kind) = ReproRunnerKind::parse(v)
                {
                    replay_opts.runner = kind;
                    i += 2;
                    continue;
                }
                eprintln!(
                    "error: --runner requires one of: auto, standalone, vitest, pytest, cargo, go-test, junit"
                );
                return ExitCode::FAILURE;
            }
            "--audit" => {
                audit_locate = true;
                i += 1;
            }
            "--max-reachable-states" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                {
                    cfg.max_reachable_states = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --max-reachable-states requires an integer");
                return ExitCode::FAILURE;
            }
            "--max-ghost-ratio" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(p) = v.parse::<f64>()
                {
                    cfg.max_ghost_ratio = if p > 1.0 { p / 100.0 } else { p };
                    i += 2;
                    continue;
                }
                eprintln!("error: --max-ghost-ratio requires a number (e.g. 0.90 or 90)");
                return ExitCode::FAILURE;
            }
            "--max-states" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                {
                    cfg.max_states = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --max-states requires an integer");
                return ExitCode::FAILURE;
            }
            "--sync" => {
                if let Some(v) = args.get(i + 1) {
                    sync_path = Some(v.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --sync requires a `.ilvm` contract path");
                return ExitCode::FAILURE;
            }
            "--update-sync" => {
                update_sync = true;
                i += 1;
            }
            "--emit-repro" => {
                if let Some(v) = args.get(i + 1) {
                    emit_repro_dir = Some(PathBuf::from(v));
                    i += 2;
                    continue;
                }
                eprintln!("error: --emit-repro requires an output directory");
                return ExitCode::FAILURE;
            }
            "--emit-replay" => {
                if let Some(v) = args.get(i + 1) {
                    emit_replay_dir = Some(PathBuf::from(v));
                    i += 2;
                    continue;
                }
                eprintln!("error: --emit-replay requires an output directory");
                return ExitCode::FAILURE;
            }
            "--replay-seed" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(seed) = v.parse::<u64>()
                {
                    replay_opts.replay_seed = seed;
                    i += 2;
                    continue;
                }
                eprintln!("error: --replay-seed requires an unsigned 64-bit integer");
                return ExitCode::FAILURE;
            }
            "--replay-depth" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(depth) = v.parse::<usize>()
                {
                    replay_opts.replay_max_depth = depth;
                    i += 2;
                    continue;
                }
                eprintln!("error: --replay-depth requires an integer");
                return ExitCode::FAILURE;
            }
            "--format" => {
                if let Some(fmt) = args.get(i + 1) {
                    match fmt.as_str() {
                        "json" => {
                            json_output = true;
                            seam_output = false;
                        }
                        "text" => {
                            json_output = false;
                            seam_output = false;
                        }
                        "seam" => {
                            json_output = false;
                            seam_output = true;
                        }
                        other => {
                            eprintln!("error: unknown --format '{other}' (expected text, json, or seam)");
                            return ExitCode::FAILURE;
                        }
                    }
                    i += 2;
                    continue;
                }
                eprintln!("error: --format requires 'text', 'json', or 'seam'");
                return ExitCode::FAILURE;
            }
            other => {
                eprintln!("error: unknown fsm-check option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    let Ok(loaded) = load_workspace_sources(target) else {
        return ExitCode::FAILURE;
    };
    let refs: Vec<(&str, &str)> = loaded
        .iter()
        .map(|(p, c)| (p.as_str(), c.as_str()))
        .collect();

    let scan_opts = ScanOptions {
        audit_outer_enums: false,
        heuristic_audit: audit_locate,
    };

    if let Some((ref type_a, ref type_b)) = pair_types {
        return run_fsm_check_pair_mode(
            &refs,
            type_a,
            type_b,
            scan_opts,
            &joint_invariants,
            strict_ag,
            cfg.max_states,
            json_output,
        );
    }

    if suggest_invariants {
        return run_fsm_suggest_invariants_mode(
            &refs,
            target_type.as_deref(),
            scan_opts,
            &cli_invariants,
            &cfg,
            json_output,
        );
    }

    if !cli_invariants.is_empty() && target_type.is_none() {
        eprintln!("error: --invariant requires --type <Type>");
        return ExitCode::FAILURE;
    }

    if let Some(ref base_spec) = diff_base {
        return run_fsm_check_diff_mode(
            target,
            base_spec,
            &loaded,
            target_type.as_deref(),
            scan_opts,
            &cli_invariants,
            ledger_path.as_deref(),
            verify_repro,
            &replay_opts,
            &cfg,
            json_output,
            seam_output,
        );
    }

    let mut fsms = if let Some(ref tname) = target_type {
        match extract_fsm_from_sources_with_options(refs, tname, scan_opts) {
            Ok(f) => vec![f],
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::FAILURE;
            }
        }
    } else {
        if sync_path.is_some() {
            eprintln!("error: --sync requires --type <Type>");
            return ExitCode::FAILURE;
        }
        extract_all_stateful_fsms_with_options(refs, scan_opts)
    };
    for fsm in &mut fsms {
        if let Err(e) = inject_cli_invariants(fsm, &cli_invariants) {
            eprintln!("error: {e}");
            return ExitCode::FAILURE;
        }
    }

    if fsms.is_empty() {
        if json_output {
            println!("{{\"types_checked\": 0, \"results\": []}}");
        } else {
            println!("fsm-check: 0 stateful types extracted from '{target}'");
        }
        return ExitCode::SUCCESS;
    }

    let mut any_blocking = false;
    let mut json_entries = Vec::new();

    for fsm in &fsms {
        // Optional Code <-> .ilvm contract sync gate
        let mut sync_drifts = Vec::new();
        if let Some(ref sp) = sync_path {
            if update_sync {
                if let Err(e) = fs::write(sp, &fsm.ilvm_source) {
                    eprintln!("error: failed to write sync contract '{sp}': {e}");
                    return ExitCode::FAILURE;
                }
                if !json_output {
                    println!("synced `{}` -> {sp}", fsm.type_name);
                }
            } else {
                let Ok(expected_src) = read_src(sp) else {
                    return ExitCode::FAILURE;
                };
                match sync_contract_sources(&expected_src, &fsm.ilvm_source) {
                    Ok(drifts) => sync_drifts = drifts,
                    Err(diags) => {
                        eprintln!("error: failed to compile contract '{sp}':");
                        for d in diags {
                            eprintln!("  {d}");
                        }
                        return ExitCode::FAILURE;
                    }
                }
            }
        }

        let (ir, mut analysis) = match lint_graph_source(&fsm.ilvm_source, &cfg) {
            Ok(r) => r,
            Err(diags) => {
                let joined = diags
                    .iter()
                    .map(|d| d.to_string())
                    .collect::<Vec<_>>()
                    .join("; ");
                if target_type.is_some() && (!cli_invariants.is_empty() || !fsm.user_invariants.is_empty()) {
                    eprintln!(
                        "error: extracted `.ilvm` for `{}` failed validation: {joined}",
                        fsm.type_name
                    );
                    return ExitCode::FAILURE;
                }
                eprintln!(
                    "warn: skipped `{}` ({}:{}) — extracted `.ilvm` validation failed: {joined}",
                    fsm.type_name, fsm.file, fsm.line
                );
                continue;
            }
        };

        for drift in &sync_drifts {
            analysis
                .violations
                .push(ilvm_core::graph_lint::GraphLintViolation {
                    kind: ilvm_core::graph_lint::GraphLintKind::ContractDrift,
                    id: "CONTRACT_DRIFT".to_string(),
                    confidence: ilvm_core::graph_lint::TraceConfidence::Exact,
                    message: drift.clone(),
                    fix_hint: "Re-sync contract with `ilvm fsm-check ... --sync <file> --update-sync` after reviewing intentional state transitions."
                        .to_string(),
                    trace: Vec::new(),
                });
        }

        // Optional Tier 2.8 concrete repro, True Iterative CEGAR Refinement Loop (`--verify-repro`),
        // and stateless-replay harness emission
        let mut cegar_refuted_notes: Vec<String> = Vec::new();
        let mut cegar_inconclusive_notes: Vec<String> = Vec::new();
        if emit_repro_dir.is_some() || emit_replay_dir.is_some() || verify_repro {
            let target_base = Path::new(target);
            let resolved_file = if target_base.is_file() {
                fs::canonicalize(target_base).unwrap_or_else(|_| target_base.to_path_buf())
            } else {
                let candidate = target_base.join(&fsm.file);
                fs::canonicalize(&candidate).unwrap_or(candidate)
            };
            let source_text = loaded
                .iter()
                .find(|(p, _)| p == &fsm.file)
                .map(|(_, c)| c.clone())
                .unwrap_or_default();
            let mut per_type_opts = replay_opts.clone();
            per_type_opts.source_path = resolved_file.to_string_lossy().replace('\\', "/");
            per_type_opts.source_text = source_text.clone();
            let resolved_runner = repro_runner::detect_repo_runner(
                fsm.language,
                &resolved_file,
                &source_text,
                emit_repro_dir.as_deref(),
                replay_opts.runner,
            );
            repro_runner::apply_resolved_runner(&mut per_type_opts, &resolved_runner);

            if emit_repro_dir.is_some() || verify_repro {
                let (dir, is_temp) = if let Some(ref d) = emit_repro_dir {
                    (d.clone(), false)
                } else {
                    (
                        env::temp_dir().join(format!(
                            "ilvm_cegar_{}_{}",
                            std::process::id(),
                            fsm.module_name
                        )),
                        true,
                    )
                };
                if let Err(e) = fs::create_dir_all(&dir) {
                    eprintln!("error: cannot create repro dir '{}': {e}", dir.display());
                    return ExitCode::FAILURE;
                }

                let mut cegar_cfg = cfg.clone();
                let max_iters = if verify_repro { cegar_max_iters } else { 1 };
                let mut confirmed_by_id: std::collections::BTreeMap<
                    String,
                    ilvm_core::graph_lint::GraphLintViolation,
                > = std::collections::BTreeMap::new();
                let mut last_repro_file: Option<PathBuf> = None;

                for cegar_iter in 1..=max_iters {
                    let pending_violations: Vec<ilvm_core::graph_lint::GraphLintViolation> =
                        analysis
                            .violations
                            .iter()
                            .filter(|v| !confirmed_by_id.contains_key(&v.id))
                            .cloned()
                            .collect();

                    if verify_repro && pending_violations.is_empty() && cegar_iter > 1 {
                        break;
                    }

                    let plans: Vec<ReproViolationPlan> = pending_violations
                        .iter()
                        .map(|v| ReproViolationPlan {
                            kind: v.kind.as_str().to_string(),
                            id: v.id.clone(),
                            confidence: v.confidence.as_str().to_string(),
                            message: v.message.clone(),
                            trace: v
                                .trace
                                .iter()
                                .map(|st| ReproTraceInputStep {
                                    event: st.event.clone(),
                                    state_summary: st.state_summary.clone(),
                                })
                                .collect(),
                        })
                        .collect();
                    let harness = emit_repro_harness(fsm, &plans, &per_type_opts);
                    let dest = dir.join(&harness.file_name);
                    if let Err(e) = fs::write(&dest, &harness.content) {
                        eprintln!("error: failed to write '{}': {e}", dest.display());
                        return ExitCode::FAILURE;
                    }
                    last_repro_file = Some(dest.clone());

                    if !verify_repro {
                        if !is_temp && !json_output {
                            println!(
                                "  emitted_concrete_repro: {} (runner={})",
                                dest.display(),
                                resolved_runner.display_name
                            );
                        }
                        break;
                    }

                    let run_res = repro_runner::run_repo_native_cegar_harness(
                        fsm.language,
                        &resolved_runner,
                        &dest,
                        &resolved_file,
                        &source_text,
                    )
                    .unwrap_or_else(|| {
                        run_live_cegar_harness(fsm.language, &dest, &resolved_file)
                    });
                    let harness_prepared = dest.exists();
                    let mut retained: Vec<ilvm_core::graph_lint::GraphLintViolation> =
                        confirmed_by_id.values().cloned().collect();
                    let mut lifted_rules: Vec<ilvm_core::graph_lint::CegarRefinementRule> =
                        Vec::new();

                    for mut v in pending_violations {
                        let conf = match v.confidence {
                            ilvm_core::graph_lint::TraceConfidence::Exact => {
                                cegar_verifier_v1::Confidence::Exact
                            }
                            ilvm_core::graph_lint::TraceConfidence::Symbolic => {
                                cegar_verifier_v1::Confidence::Symbolic
                            }
                        };
                        let mut port = CliCegarPort {
                            harness_prepared,
                            verdict_entry: run_res
                                .verdicts
                                .as_ref()
                                .map(|m| m.get(&v.id).cloned()),
                            observed_detail: String::new(),
                        };
                        let mut machine = cegar_verifier_v1::Machine::new();
                        let _ = drive_cegar_verified(
                            &mut machine,
                            cegar_verifier_v1::Input::StartVerifyFinding { conf },
                            &mut port,
                        );
                        match machine.state.phase {
                            cegar_verifier_v1::CegarPhase::Refuted => {
                                cegar_refuted_notes.push(format!(
                                    "{}: refuted at CEGAR iter {} by live concrete execution ({})",
                                    v.id, cegar_iter, port.observed_detail
                                ));
                                if let Some(rule) =
                                    ilvm_core::graph_lint::lift_cegar_refinement_rule(&v)
                                    && !cegar_cfg.cegar_refinements.contains(&rule)
                                    && !lifted_rules.contains(&rule)
                                {
                                    lifted_rules.push(rule);
                                }
                                continue;
                            }
                            cegar_verifier_v1::CegarPhase::Confirmed => {
                                v.confidence = ilvm_core::graph_lint::TraceConfidence::Exact;
                                let refine_suffix = if cegar_iter > 1 {
                                    format!(
                                        "; unmasked at CEGAR iter {cegar_iter} after {} lifted predicate(s)",
                                        cegar_cfg.cegar_refinements.len()
                                    )
                                } else {
                                    String::new()
                                };
                                v.message = format!(
                                    "{} [CEGAR-CONFIRMED ON REAL CODE: {}{}]",
                                    v.message, port.observed_detail, refine_suffix
                                );
                                confirmed_by_id.insert(v.id.clone(), v.clone());
                            }
                            cegar_verifier_v1::CegarPhase::Inconclusive => {
                                let reason = if let Some(ref err) = run_res.failure_reason {
                                    format!("runner `{}` failed: {err}", run_res.runner_desc)
                                } else if !port.observed_detail.is_empty() {
                                    format!(
                                        "EXACT finding never downgraded to Refuted (`INV_CEGAR_EXACT_NEVER_REFUTED`): {}",
                                        port.observed_detail
                                    )
                                } else if v.trace.is_empty() {
                                    "structural metric (no executable counterexample trace)"
                                        .to_string()
                                } else {
                                    format!(
                                        "runner `{}` produced no verdict for `{}` (fail-closed)",
                                        run_res.runner_desc, v.id
                                    )
                                };
                                cegar_inconclusive_notes.push(format!("{}: {reason}", v.id));
                                v.message =
                                    format!("{} [CEGAR-INCONCLUSIVE: {reason}]", v.message);
                            }
                            _ => {}
                        }
                        retained.push(v);
                    }

                    analysis.violations = retained;

                    if lifted_rules.is_empty() || cegar_iter >= max_iters {
                        break;
                    }

                    // True CEGAR Refinement Step (Clarke et al. CAV 2000 / Trace Abstraction):
                    // Lift concretely refuted symbolic prefixes into `M × A_{¬Π}` and re-run BFS
                    // so a shorter spurious path can NEVER mask a deeper genuine bug!
                    cegar_cfg.cegar_refinements.extend(lifted_rules);
                    match ilvm_core::graph_lint::analyze_state_graph(&ir, &cegar_cfg) {
                        Ok(mut next_analysis) => {
                            for drift in &sync_drifts {
                                next_analysis.violations.push(
                                    ilvm_core::graph_lint::GraphLintViolation {
                                        kind: ilvm_core::graph_lint::GraphLintKind::ContractDrift,
                                        id: "CONTRACT_DRIFT".to_string(),
                                        confidence:
                                            ilvm_core::graph_lint::TraceConfidence::Exact,
                                        message: drift.clone(),
                                        fix_hint: "Re-sync contract with `ilvm fsm-check ... --sync <file> --update-sync` after reviewing intentional state transitions."
                                            .to_string(),
                                        trace: Vec::new(),
                                    },
                                );
                            }
                            // Preserve already-confirmed violations across refinement iterations.
                            for (cid, cv) in &confirmed_by_id {
                                if !next_analysis.violations.iter().any(|x| &x.id == cid) {
                                    next_analysis.violations.push(cv.clone());
                                }
                            }
                            analysis = next_analysis;
                        }
                        Err(_) => break,
                    }
                }

                if verify_repro
                    && !is_temp
                    && !json_output
                    && let Some(ref dest) = last_repro_file
                {
                    println!(
                        "  emitted_concrete_repro: {} (runner={})",
                        dest.display(),
                        resolved_runner.display_name
                    );
                }
                if is_temp {
                    let _ = fs::remove_dir_all(&dir);
                }
            }

            if let Some(ref dir) = emit_replay_dir {
                if let Err(e) = fs::create_dir_all(dir) {
                    eprintln!("error: cannot create replay dir '{}': {e}", dir.display());
                    return ExitCode::FAILURE;
                }
                let harness = emit_replay_harness(fsm, &per_type_opts);
                let dest = dir.join(&harness.file_name);
                if let Err(e) = fs::write(&dest, &harness.content) {
                    eprintln!("error: failed to write '{}': {e}", dest.display());
                    return ExitCode::FAILURE;
                }
                if !json_output {
                    println!("  emitted_stateless_replay: {}", dest.display());
                }
            }
        }

        if analysis.has_blocking_violations() {
            any_blocking = true;
        }

        if !json_output {
            for note in &cegar_refuted_notes {
                println!("  [CEGAR-REFUTED] {note}");
            }
            for note in &cegar_inconclusive_notes {
                println!("  [CEGAR-INCONCLUSIVE] {note}");
            }
        }

        if json_output {
            json_entries.push(format_graph_analysis_json(&analysis));
        } else {
            let status = if analysis.has_blocking_violations() {
                "FAIL"
            } else if !analysis.violations.is_empty() {
                "WARN"
            } else {
                "OK"
            };
            println!(
                "=== [{status}] `{}` ({}, {}:{}) ===",
                fsm.type_name,
                fsm.language.as_str(),
                fsm.file,
                fsm.line
            );
            println!(
                "  states: cartesian={} | reachable_idle={} | frames_explored={} | edges={} | ghost_ratio={:.1}%{}",
                analysis.cartesian_states,
                analysis.reachable_idle_states,
                analysis.states_explored,
                analysis.edges_explored,
                analysis.ghost_state_ratio * 100.0,
                if analysis.truncated { " [TRUNCATED]" } else { "" }
            );
            if !analysis.mutually_exclusive_groups.is_empty() {
                let groups: Vec<String> = analysis
                    .mutually_exclusive_groups
                    .iter()
                    .map(|g| format!("{{{}}}", g.join(", ")))
                    .collect();
                println!("  mutex_enum_candidates: {}", groups.join(", "));
            }
            if !analysis.implied_invariants.is_empty() {
                let imps: Vec<String> = analysis
                    .implied_invariants
                    .iter()
                    .take(6)
                    .map(|(a, b)| format!("{a} => {b}"))
                    .collect();
                println!("  observed_implications: {}", imps.join(", "));
            }
            println!(
                "  discovered_implicit_states ({}):",
                analysis.discovered_states.len()
            );
            for st in analysis.discovered_states.iter().take(12) {
                let mut tags = Vec::new();
                if st.is_init {
                    tags.push("INIT");
                }
                if st.is_terminal {
                    tags.push("TERMINAL");
                }
                if st.is_deadlock {
                    tags.push("DEADLOCK");
                }
                if st.fault_only {
                    tags.push("FAULT-ONLY");
                }
                let tag_str = if tags.is_empty() {
                    String::new()
                } else {
                    format!(" [{}]", tags.join(","))
                };
                println!("    S{}{}: ({})", st.id, tag_str, st.summary);
            }
            if analysis.discovered_states.len() > 12 {
                println!(
                    "    ... ({} more reachable states)",
                    analysis.discovered_states.len() - 12
                );
            }
            for p in &analysis.proven_liveness {
                let tag = if p.is_cancel_recovery {
                    "PROVEN: CANCEL_RECOVERABLE"
                } else {
                    "PROVEN: LIVENESS"
                };
                println!(
                    "  [{tag} ({})] {} (witnessed={} state(s)): {}",
                    p.fairness.as_str(),
                    p.id,
                    p.trigger_witnessed_states,
                    p.description
                );
            }
            for v in &analysis.violations {
                println!(
                    "  [{} | {}] {}: {}",
                    v.kind.as_str(),
                    v.confidence.as_str(),
                    v.id,
                    v.message
                );
                println!("    hint: {}", v.fix_hint);
                if !v.trace.is_empty() {
                    println!("    counterexample ({} steps):", v.trace.len());
                    for (idx, step) in v.trace.iter().enumerate() {
                        println!("      {idx}. {} => {}", step.event, step.state_summary);
                    }
                }
            }
        }
    }

    if json_output {
        println!(
            "{{\n  \"types_checked\": {},\n  \"blocking_violations\": {},\n  \"results\": [\n{}\n  ]\n}}",
            json_entries.len(),
            any_blocking,
            json_entries.join(",\n")
        );
    }

    if any_blocking {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

// ---------------------------------------------------------------------------
// Incremental CI Diff Gate (`ilvm fsm-check <path> --diff-base <ref_or_path>`)
// ---------------------------------------------------------------------------

fn json_escape_cli(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out
}

fn canonical_diff_violation_id(
    kind: ilvm_core::graph_lint::GraphLintKind,
    id: &str,
) -> String {
    match kind {
        ilvm_core::graph_lint::GraphLintKind::Deadlock if id.starts_with("DEADLOCK_S") => {
            "DEADLOCK".to_string()
        }
        ilvm_core::graph_lint::GraphLintKind::LivelockTrap
            if id.starts_with("LIVELOCK_TRAP") =>
        {
            "LIVELOCK_TRAP".to_string()
        }
        _ => id.to_string(),
    }
}

fn is_blocking_lint_kind(kind: ilvm_core::graph_lint::GraphLintKind) -> bool {
    matches!(
        kind,
        ilvm_core::graph_lint::GraphLintKind::InvariantViolation
            | ilvm_core::graph_lint::GraphLintKind::StateSpaceExplosion
            | ilvm_core::graph_lint::GraphLintKind::Deadlock
            | ilvm_core::graph_lint::GraphLintKind::LivelockTrap
            | ilvm_core::graph_lint::GraphLintKind::LivenessViolation
            | ilvm_core::graph_lint::GraphLintKind::TerminalResurrection
            | ilvm_core::graph_lint::GraphLintKind::FaultBrokenInvariant
            | ilvm_core::graph_lint::GraphLintKind::ContractDrift
    )
}

#[derive(Debug, Clone)]
struct DiffViolationEntry {
    type_name: String,
    file: String,
    kind: ilvm_core::graph_lint::GraphLintKind,
    id: String,
    is_blocking: bool,
    base_confidence: Option<ilvm_core::graph_lint::TraceConfidence>,
    head_confidence: Option<ilvm_core::graph_lint::TraceConfidence>,
    message: String,
    fix_hint: String,
    trace: Vec<ilvm_core::checker::TraceStep>,
}

struct DiffBaseWorkspace {
    sources: Vec<(String, String)>,
    changed_files: Option<BTreeSet<String>>,
}

fn load_diff_base_workspace(
    target: &str,
    diff_base: &str,
    head_loaded: &[(String, String)],
) -> Result<DiffBaseWorkspace, String> {
    let base_path = Path::new(diff_base);
    if base_path.exists() {
        let base_loaded = load_workspace_sources(diff_base)
            .map_err(|_| format!("failed to load diff base path '{diff_base}'"))?;
        return Ok(DiffBaseWorkspace {
            sources: base_loaded,
            changed_files: None,
        });
    }

    // Otherwise treat `diff_base` as a Git revision/ref (`HEAD`, `origin/main`, commit SHA).
    let target_path = Path::new(target);
    let git_dir = if target_path.is_file() {
        target_path.parent().unwrap_or_else(|| Path::new("."))
    } else {
        target_path
    };
    let top_out = Command::new("git")
        .arg("-C")
        .arg(git_dir)
        .args(["rev-parse", "--show-toplevel"])
        .output()
        .map_err(|e| format!("failed to invoke git for --diff-base '{diff_base}': {e}"))?;
    if !top_out.status.success() {
        return Err(format!(
            "--diff-base '{diff_base}' does not exist as a path and '{}' is not inside a git repository",
            target
        ));
    }
    let repo_root = PathBuf::from(String::from_utf8_lossy(&top_out.stdout).trim());
    let repo_root_canon = fs::canonicalize(&repo_root).unwrap_or_else(|_| repo_root.clone());

    let verify_ref = Command::new("git")
        .arg("-C")
        .arg(&repo_root)
        .args(["rev-parse", "--verify", &format!("{diff_base}^{{commit}}")])
        .output()
        .map_err(|e| format!("failed to verify git ref '{diff_base}': {e}"))?;
    if !verify_ref.status.success() {
        return Err(format!(
            "--diff-base '{diff_base}' is neither an existing path nor a valid git commit/ref"
        ));
    }

    let target_canon = fs::canonicalize(target_path).unwrap_or_else(|_| target_path.to_path_buf());
    let target_rel_repo = target_canon
        .strip_prefix(&repo_root_canon)
        .ok()
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .unwrap_or_default();

    if target_path.is_file() {
        if target_rel_repo.is_empty() {
            return Err(format!(
                "cannot resolve repo-relative path for '{target}'"
            ));
        }
        let spec = format!("{diff_base}:{target_rel_repo}");
        let show = Command::new("git")
            .arg("-C")
            .arg(&repo_root)
            .args(["show", &spec])
            .output()
            .map_err(|e| format!("git show {spec} failed: {e}"))?;
        if show.status.success() {
            let key = head_loaded
                .first()
                .map(|(p, _)| p.clone())
                .unwrap_or_else(|| target.to_string());
            let content = String::from_utf8_lossy(&show.stdout).into_owned();
            return Ok(DiffBaseWorkspace {
                sources: vec![(key, content)],
                changed_files: None,
            });
        }
        // Brand-new file not present in diff_base
        return Ok(DiffBaseWorkspace {
            sources: Vec::new(),
            changed_files: None,
        });
    }

    // Directory mode: overlay git-diff changed files onto head_loaded so even multi-file
    // workspaces resolve base imports/impls cleanly without creating a temp checkout.
    let mut diff_cmd = Command::new("git");
    diff_cmd
        .arg("-C")
        .arg(&repo_root)
        .args(["diff", "--name-status", diff_base]);
    if !target_rel_repo.is_empty() {
        diff_cmd.arg("--").arg(&target_rel_repo);
    }
    let diff_out = diff_cmd
        .output()
        .map_err(|e| format!("git diff failed: {e}"))?;
    if !diff_out.status.success() {
        return Err(format!(
            "git diff against '{diff_base}' failed: {}",
            String::from_utf8_lossy(&diff_out.stderr).trim()
        ));
    }

    let mut untracked_cmd = Command::new("git");
    untracked_cmd
        .arg("-C")
        .arg(&repo_root)
        .args(["ls-files", "--others", "--exclude-standard"]);
    if !target_rel_repo.is_empty() {
        untracked_cmd.arg("--").arg(&target_rel_repo);
    }
    let untracked_out = untracked_cmd.output().ok();

    let to_target_rel = |repo_rel: &str| -> Option<String> {
        if target_rel_repo.is_empty() {
            Some(repo_rel.to_string())
        } else {
            let prefix = format!("{target_rel_repo}/");
            repo_rel.strip_prefix(&prefix).map(|s| s.to_string())
        }
    };

    let mut base_map: BTreeMap<String, String> = head_loaded.iter().cloned().collect();
    let mut changed_target_rels: BTreeSet<String> = BTreeSet::new();

    if let Some(uo) = untracked_out
        && uo.status.success()
    {
        for line in String::from_utf8_lossy(&uo.stdout).lines() {
            let repo_rel = line.trim();
            if repo_rel.is_empty() || detect_language(repo_rel).is_none() {
                continue;
            }
            if let Some(trel) = to_target_rel(repo_rel) {
                base_map.remove(&trel);
                changed_target_rels.insert(trel);
            }
        }
    }

    for line in String::from_utf8_lossy(&diff_out.stdout).lines() {
        let parts: Vec<&str> = line.split('\t').collect();
        if parts.len() < 2 {
            continue;
        }
        let status = parts[0];
        if status.starts_with('R') && parts.len() >= 3 {
            let old_repo = parts[1];
            let new_repo = parts[2];
            if let Some(new_trel) = to_target_rel(new_repo)
                && detect_language(new_repo).is_some()
            {
                base_map.remove(&new_trel);
                changed_target_rels.insert(new_trel);
            }
            if let Some(old_trel) = to_target_rel(old_repo)
                && detect_language(old_repo).is_some()
            {
                let spec = format!("{diff_base}:{old_repo}");
                if let Ok(sh) = Command::new("git")
                    .arg("-C")
                    .arg(&repo_root)
                    .args(["show", &spec])
                    .output()
                    && sh.status.success()
                {
                    base_map.insert(
                        old_trel.clone(),
                        String::from_utf8_lossy(&sh.stdout).into_owned(),
                    );
                    changed_target_rels.insert(old_trel);
                }
            }
        } else {
            let repo_rel = parts[1];
            if detect_language(repo_rel).is_none() {
                continue;
            }
            let Some(trel) = to_target_rel(repo_rel) else {
                continue;
            };
            changed_target_rels.insert(trel.clone());
            if status == "A" {
                base_map.remove(&trel);
            } else {
                let spec = format!("{diff_base}:{repo_rel}");
                if let Ok(sh) = Command::new("git")
                    .arg("-C")
                    .arg(&repo_root)
                    .args(["show", &spec])
                    .output()
                    && sh.status.success()
                {
                    base_map.insert(trel, String::from_utf8_lossy(&sh.stdout).into_owned());
                }
            }
        }
    }

    Ok(DiffBaseWorkspace {
        sources: base_map.into_iter().collect(),
        changed_files: Some(changed_target_rels),
    })
}

fn extract_and_inject_fsms(
    loaded: &[(String, String)],
    target_type: Option<&str>,
    scan_opts: ScanOptions,
    cli_invariants: &[String],
    allow_missing_target: bool,
) -> Result<Vec<ExtractedFsm>, String> {
    if loaded.is_empty() {
        return Ok(Vec::new());
    }
    let refs: Vec<(&str, &str)> = loaded
        .iter()
        .map(|(p, c)| (p.as_str(), c.as_str()))
        .collect();
    let mut fsms = if let Some(tname) = target_type {
        match extract_fsm_from_sources_with_options(refs, tname, scan_opts) {
            Ok(f) => vec![f],
            Err(_) if allow_missing_target => Vec::new(),
            Err(e) => return Err(e),
        }
    } else {
        extract_all_stateful_fsms_with_options(refs, scan_opts)
    };
    for fsm in &mut fsms {
        if let Err(e) = inject_cli_invariants(fsm, cli_invariants) {
            if allow_missing_target {
                // Base snapshot might not yet have a newly added field referenced by --invariant;
                // skip injecting CLI invariant on base so the head violation is treated as NEW.
                continue;
            }
            return Err(e);
        }
    }
    Ok(fsms)
}

#[allow(clippy::too_many_arguments)]
fn run_fsm_check_diff_mode(
    target: &str,
    diff_base: &str,
    head_loaded: &[(String, String)],
    target_type: Option<&str>,
    scan_opts: ScanOptions,
    cli_invariants: &[String],
    ledger_path: Option<&str>,
    verify_repro: bool,
    replay_opts: &ReproEmitOptions,
    cfg: &GraphLintConfig,
    json_output: bool,
    seam_output: bool,
) -> ExitCode {
    let exemptions: BTreeMap<String, String> = if let Some(lp) = ledger_path {
        let Ok(lsrc) = read_src(lp) else {
            return ExitCode::FAILURE;
        };
        match parse_and_validate_ledger(&lsrc, &[]) {
            Ok(ledger) => ledger.exemption_map(),
            Err(diags) => {
                for d in diags {
                    eprintln!("{d}");
                }
                return ExitCode::FAILURE;
            }
        }
    } else {
        BTreeMap::new()
    };

    let DiffBaseWorkspace {
        sources: base_loaded,
        changed_files: changed_files_opt,
    } = match load_diff_base_workspace(target, diff_base, head_loaded) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::FAILURE;
        }
    };

    let mut head_fsms = match extract_and_inject_fsms(
        head_loaded,
        target_type,
        scan_opts,
        cli_invariants,
        false,
    ) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::FAILURE;
        }
    };
    let mut base_fsms = match extract_and_inject_fsms(
        &base_loaded,
        target_type,
        scan_opts,
        cli_invariants,
        true,
    ) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::FAILURE;
        }
    };

    // In directory git-diff mode (without explicit --type), scope strictly to changed files.
    if target_type.is_none()
        && let Some(ref changed) = changed_files_opt
    {
        if changed.is_empty() {
            if json_output {
                println!(
                    "{{\n  \"diff_mode\": true,\n  \"diff_base\": \"{}\",\n  \"types_checked\": 0,\n  \"blocking_regressions\": false,\n  \"blocking_guard_regressions\": false,\n  \"new_count\": 0,\n  \"fixed_count\": 0,\n  \"pre_existing_count\": 0,\n  \"new_violations\": [],\n  \"fixed_violations\": [],\n  \"pre_existing_violations\": [],\n  \"contract_diffs\": [],\n  \"results\": []\n}}",
                    json_escape_cli(diff_base)
                );
            } else if seam_output {
                println!("{}", format_seam_review_card(diff_base, &[], 0, 0, 0));
            } else {
                println!(
                    "=== [DIFF-PASS] fsm-check --diff-base {diff_base} (0 changed source files) ==="
                );
            }
            return ExitCode::SUCCESS;
        }
        let norm_changed: BTreeSet<String> = changed
            .iter()
            .map(|p| p.replace('\\', "/").trim_start_matches("./").to_string())
            .collect();
        head_fsms.retain(|f| {
            let nf = f.file.replace('\\', "/").trim_start_matches("./").to_string();
            norm_changed.contains(&nf)
        });
        base_fsms.retain(|f| {
            let nf = f.file.replace('\\', "/").trim_start_matches("./").to_string();
            norm_changed.contains(&nf)
        });
    }

    type ViolKey = (String, ilvm_core::graph_lint::GraphLintKind, String);
    let mut base_viols: BTreeMap<ViolKey, (String, ilvm_core::graph_lint::GraphLintViolation)> =
        BTreeMap::new();
    let mut base_models: BTreeMap<
        String,
        (
            ilvm_core::ir::IrModule,
            ilvm_core::graph_lint::StateGraphAnalysis,
            ExtractedFsm,
        ),
    > = BTreeMap::new();
    for fsm in &base_fsms {
        if let Ok((ir, analysis)) = lint_graph_source(&fsm.ilvm_source, cfg) {
            for v in &analysis.violations {
                let key = (
                    fsm.type_name.clone(),
                    v.kind,
                    canonical_diff_violation_id(v.kind, &v.id),
                );
                // Keep highest confidence (`Exact` > `Symbolic`) if multiple state-numbered entries collapse
                base_viols
                    .entry(key)
                    .and_modify(|existing| {
                        if matches!(v.confidence, ilvm_core::graph_lint::TraceConfidence::Exact) {
                            *existing = (fsm.file.clone(), v.clone());
                        }
                    })
                    .or_insert((fsm.file.clone(), v.clone()));
            }
            base_models.insert(fsm.type_name.clone(), (ir, analysis, fsm.clone()));
        }
    }

    let mut head_viols: BTreeMap<ViolKey, (String, ilvm_core::graph_lint::GraphLintViolation)> =
        BTreeMap::new();
    let mut head_models: BTreeMap<
        String,
        (
            ilvm_core::ir::IrModule,
            ilvm_core::graph_lint::StateGraphAnalysis,
            ExtractedFsm,
        ),
    > = BTreeMap::new();
    let mut head_json_entries: Vec<String> = Vec::new();
    for fsm in &head_fsms {
        match lint_graph_source(&fsm.ilvm_source, cfg) {
            Ok((ir, analysis)) => {
                if json_output {
                    head_json_entries.push(format_graph_analysis_json(&analysis));
                }
                for v in &analysis.violations {
                    let key = (
                        fsm.type_name.clone(),
                        v.kind,
                        canonical_diff_violation_id(v.kind, &v.id),
                    );
                    head_viols
                        .entry(key)
                        .and_modify(|existing| {
                            if matches!(v.confidence, ilvm_core::graph_lint::TraceConfidence::Exact) {
                                *existing = (fsm.file.clone(), v.clone());
                            }
                        })
                        .or_insert((fsm.file.clone(), v.clone()));
                }
                head_models.insert(fsm.type_name.clone(), (ir, analysis, fsm.clone()));
            }
            Err(diags) => {
                let joined = diags
                    .iter()
                    .map(|d| d.to_string())
                    .collect::<Vec<_>>()
                    .join("; ");
                if target_type.is_some()
                    && (!cli_invariants.is_empty() || !fsm.user_invariants.is_empty())
                {
                    eprintln!(
                        "error: extracted `.ilvm` for `{}` failed validation: {joined}",
                        fsm.type_name
                    );
                    return ExitCode::FAILURE;
                }
            }
        }
    }

    // Formal Contract Monotonicity, Vacuity & Abstraction-Precision Analysis (`INV-ILVM-34`)
    let cdiff_cfg = ContractDiffConfig {
        exemptions: exemptions.clone(),
        ..ContractDiffConfig::default()
    };
    let mut contract_diffs: Vec<ContractDiffReport> = Vec::new();
    for (tname, (head_ir, head_analysis, _)) in &head_models {
        if let Some((base_ir, base_analysis, _)) = base_models.get(tname)
            && let Ok(rep) = analyze_contract_diff(
                tname,
                base_ir,
                head_ir,
                base_analysis,
                head_analysis,
                &cdiff_cfg,
            )
        {
            contract_diffs.push(rep);
        }
    }

    let mut new_entries: Vec<DiffViolationEntry> = Vec::new();
    let mut fixed_entries: Vec<DiffViolationEntry> = Vec::new();
    let mut pre_existing_entries: Vec<DiffViolationEntry> = Vec::new();

    for (key, (file, hv)) in &head_viols {
        let fp = canonical_fingerprint(&key.0, key.1.as_str(), &key.2);
        let is_exempt = exemptions.contains_key(&fp);
        let is_blocking = is_blocking_lint_kind(hv.kind) && !is_exempt;
        match base_viols.get(key) {
            None => {
                new_entries.push(DiffViolationEntry {
                    type_name: key.0.clone(),
                    file: file.clone(),
                    kind: key.1,
                    id: key.2.clone(),
                    is_blocking,
                    base_confidence: None,
                    head_confidence: Some(hv.confidence),
                    message: hv.message.clone(),
                    fix_hint: hv.fix_hint.clone(),
                    trace: hv.trace.clone(),
                });
            }
            Some((_, bv)) => {
                use ilvm_core::graph_lint::TraceConfidence::{Exact, Symbolic};
                match (bv.confidence, hv.confidence) {
                    (Symbolic, Exact) => {
                        new_entries.push(DiffViolationEntry {
                            type_name: key.0.clone(),
                            file: file.clone(),
                            kind: key.1,
                            id: key.2.clone(),
                            is_blocking,
                            base_confidence: Some(Symbolic),
                            head_confidence: Some(Exact),
                            message: format!("{} (upgraded SYMBOLIC -> EXACT)", hv.message),
                            fix_hint: hv.fix_hint.clone(),
                            trace: hv.trace.clone(),
                        });
                    }
                    (Exact, Symbolic) => {
                        // `INV-ILVM-34`: EXACT -> SYMBOLIC is abstraction-precision loss, NEVER FIXED!
                        // Tracked as blocking `VERIFICATION_COVERAGE_REGRESSED` inside `contract_diffs`.
                        pre_existing_entries.push(DiffViolationEntry {
                            type_name: key.0.clone(),
                            file: file.clone(),
                            kind: key.1,
                            id: key.2.clone(),
                            is_blocking,
                            base_confidence: Some(Exact),
                            head_confidence: Some(Symbolic),
                            message: format!(
                                "{} (precision loss EXACT -> SYMBOLIC; blocked by VERIFICATION_COVERAGE_REGRESSED)",
                                hv.message
                            ),
                            fix_hint: hv.fix_hint.clone(),
                            trace: Vec::new(),
                        });
                    }
                    _ => {
                        pre_existing_entries.push(DiffViolationEntry {
                            type_name: key.0.clone(),
                            file: file.clone(),
                            kind: key.1,
                            id: key.2.clone(),
                            is_blocking,
                            base_confidence: Some(bv.confidence),
                            head_confidence: Some(hv.confidence),
                            message: hv.message.clone(),
                            fix_hint: hv.fix_hint.clone(),
                            trace: Vec::new(),
                        });
                    }
                }
            }
        }
    }

    for (key, (file, bv)) in &base_viols {
        if !head_viols.contains_key(key) {
            fixed_entries.push(DiffViolationEntry {
                type_name: key.0.clone(),
                file: file.clone(),
                kind: key.1,
                id: key.2.clone(),
                is_blocking: is_blocking_lint_kind(bv.kind),
                base_confidence: Some(bv.confidence),
                head_confidence: None,
                message: bv.message.clone(),
                fix_hint: bv.fix_hint.clone(),
                trace: bv.trace.clone(),
            });
        }
    }

    // Bidirectional Non-Vacuous CEGAR Verification (`--verify-repro` paired with `--diff-base`):
    // For any concretizable FIXED violation, verify `base` reproduces CONFIRMED_REAL_BUG
    // (`M_base |/= phi`) and `head` passes (`M_head |= phi`).
    let mut bidirectional_vacuous_failures: Vec<String> = Vec::new();
    if verify_repro && !fixed_entries.is_empty() {
        let base_src_map: BTreeMap<String, String> = base_loaded
            .iter()
            .map(|(p, c)| (p.clone(), c.clone()))
            .collect();
        let head_src_map: BTreeMap<String, String> = head_loaded
            .iter()
            .map(|(p, c)| (p.clone(), c.clone()))
            .collect();
        for fe in &fixed_entries {
            if fe.trace.is_empty() {
                continue;
            }
            let concretizable = matches!(
                fe.kind,
                ilvm_core::graph_lint::GraphLintKind::TerminalResurrection
            ) || (matches!(
                fe.kind,
                ilvm_core::graph_lint::GraphLintKind::InvariantViolation
            ) && (fe.id == "INV_TEARDOWN_CLEAN"
                || fe.id.starts_with("INV_CANCEL_SAFE_")));
            if !concretizable {
                continue;
            }
            let (Some((_, _, base_fsm)), Some((_, _, head_fsm))) = (
                base_models.get(&fe.type_name),
                head_models.get(&fe.type_name),
            ) else {
                continue;
            };
            let Some(base_code) = base_src_map.get(&base_fsm.file) else {
                continue;
            };
            let Some(head_code) = head_src_map.get(&head_fsm.file) else {
                continue;
            };
            let plan = ReproViolationPlan {
                kind: fe.kind.as_str().to_string(),
                id: fe.id.clone(),
                confidence: fe
                    .base_confidence
                    .map(|c| c.as_str())
                    .unwrap_or("EXACT")
                    .to_string(),
                message: fe.message.clone(),
                trace: fe
                    .trace
                    .iter()
                    .map(|s| ReproTraceInputStep {
                        event: s.event.clone(),
                        state_summary: s.state_summary.clone(),
                    })
                    .collect(),
            };
            let tmp_dir = std::env::temp_dir().join(format!(
                "ilvm_bidir_repro_{}_{}",
                std::process::id(),
                fe.type_name
            ));
            let _ = fs::create_dir_all(&tmp_dir);
            let ext = Path::new(&base_fsm.file)
                .extension()
                .and_then(|s| s.to_str())
                .unwrap_or("rs");
            let base_tmp = tmp_dir.join(format!("base_sut.{ext}"));
            let head_tmp = tmp_dir.join(format!("head_sut.{ext}"));
            if fs::write(&base_tmp, base_code).is_ok() && fs::write(&head_tmp, head_code).is_ok() {
                let mut b_opts = replay_opts.clone();
                b_opts.source_path = base_tmp.to_string_lossy().to_string();
                b_opts.source_text = base_code.clone();
                let mut h_opts = replay_opts.clone();
                h_opts.source_path = head_tmp.to_string_lossy().to_string();
                h_opts.source_text = head_code.clone();

                let b_harness = emit_repro_harness(base_fsm, std::slice::from_ref(&plan), &b_opts);
                let h_harness = emit_repro_harness(head_fsm, std::slice::from_ref(&plan), &h_opts);
                let b_repro = tmp_dir.join(format!("base_{}", b_harness.file_name));
                let h_repro = tmp_dir.join(format!("head_{}", h_harness.file_name));
                if fs::write(&b_repro, &b_harness.content).is_ok()
                    && fs::write(&h_repro, &h_harness.content).is_ok()
                {
                    let b_run = run_live_cegar_harness(base_fsm.language, &b_repro, &base_tmp);
                    let h_run = run_live_cegar_harness(head_fsm.language, &h_repro, &head_tmp);
                    if let (Some(bv), Some(hv)) = (b_run.verdicts, h_run.verdicts) {
                        let base_verdict = bv.get(&fe.id).map(|(v, _)| v.as_str());
                        let head_verdict = hv.get(&fe.id).map(|(v, _)| v.as_str());
                        if base_verdict != Some("CONFIRMED_REAL_BUG") {
                            bidirectional_vacuous_failures.push(format!(
                                "VACUOUS_REGRESSION_TEST: `{}` `{}` did not reproduce CONFIRMED_REAL_BUG on base (got {:?})",
                                fe.type_name, fe.id, base_verdict
                            ));
                        } else if head_verdict == Some("CONFIRMED_REAL_BUG") {
                            bidirectional_vacuous_failures.push(format!(
                                "UNFIXED_CONCRETE_BUG: `{}` `{}` still reproduces CONFIRMED_REAL_BUG on head",
                                fe.type_name, fe.id
                            ));
                        }
                    }
                }
            }
            let _ = fs::remove_dir_all(&tmp_dir);
        }
    }

    let blocking_guard_regressions = contract_diffs
        .iter()
        .any(|r| r.has_blocking_regressions())
        || !bidirectional_vacuous_failures.is_empty();
    let blocking_regressions =
        new_entries.iter().any(|e| e.is_blocking) || blocking_guard_regressions;

    if seam_output {
        print!(
            "{}",
            format_seam_review_card(
                diff_base,
                &contract_diffs,
                new_entries.len(),
                fixed_entries.len(),
                pre_existing_entries.len(),
            )
        );
        for bvf in &bidirectional_vacuous_failures {
            println!("- **[BLOCKING | BIDIRECTIONAL_CEGAR]** {bvf}");
        }
    } else if json_output {
        let fmt_entries = |list: &[DiffViolationEntry]| -> String {
            let items: Vec<String> = list
                .iter()
                .map(|e| {
                    let bc = e
                        .base_confidence
                        .map(|c| format!("\"{}\"", c.as_str()))
                        .unwrap_or_else(|| "null".to_string());
                    let hc = e
                        .head_confidence
                        .map(|c| format!("\"{}\"", c.as_str()))
                        .unwrap_or_else(|| "null".to_string());
                    let fp = canonical_fingerprint(&e.type_name, e.kind.as_str(), &e.id);
                    format!(
                        "    {{\"fingerprint\": \"{}\", \"type_name\": \"{}\", \"file\": \"{}\", \"kind\": \"{}\", \"id\": \"{}\", \"blocking\": {}, \"base_confidence\": {bc}, \"head_confidence\": {hc}, \"message\": \"{}\"}}",
                        json_escape_cli(&fp),
                        json_escape_cli(&e.type_name),
                        json_escape_cli(&e.file),
                        e.kind.as_str(),
                        json_escape_cli(&e.id),
                        e.is_blocking,
                        json_escape_cli(&e.message),
                    )
                })
                .collect();
            if items.is_empty() {
                "[]".to_string()
            } else {
                format!("[\n{}\n  ]", items.join(",\n"))
            }
        };
        let cdiff_json: Vec<String> = contract_diffs
            .iter()
            .map(format_contract_diff_json)
            .collect();
        println!(
            "{{\n  \"diff_mode\": true,\n  \"diff_base\": \"{}\",\n  \"types_checked\": {},\n  \"blocking_regressions\": {},\n  \"blocking_guard_regressions\": {},\n  \"new_count\": {},\n  \"fixed_count\": {},\n  \"pre_existing_count\": {},\n  \"new_violations\": {},\n  \"fixed_violations\": {},\n  \"pre_existing_violations\": {},\n  \"contract_diffs\": [\n{}\n  ],\n  \"results\": [\n{}\n  ]\n}}",
            json_escape_cli(diff_base),
            head_fsms.len(),
            blocking_regressions,
            blocking_guard_regressions,
            new_entries.len(),
            fixed_entries.len(),
            pre_existing_entries.len(),
            fmt_entries(&new_entries),
            fmt_entries(&fixed_entries),
            fmt_entries(&pre_existing_entries),
            cdiff_json.join(",\n"),
            head_json_entries.join(",\n"),
        );
    } else {
        let banner = if blocking_regressions {
            "DIFF-REGRESSION"
        } else if !fixed_entries.is_empty() {
            "DIFF-FIXED"
        } else {
            "DIFF-PASS"
        };
        println!(
            "=== [{banner}] fsm-check --diff-base {diff_base} (types={}, new={}, fixed={}, pre_existing={}, guard_regressions={}) ===",
            head_fsms.len(),
            new_entries.len(),
            fixed_entries.len(),
            pre_existing_entries.len(),
            contract_diffs
                .iter()
                .flat_map(|r| r.regressions.iter())
                .filter(|g| g.exempted_by.is_none())
                .count()
                + bidirectional_vacuous_failures.len()
        );
        for cd in &contract_diffs {
            for g in &cd.regressions {
                let tag = match &g.exempted_by {
                    Some(ex) => format!("EXEMPTED ({ex})"),
                    None => g.kind.category().to_string(),
                };
                println!(
                    "  [GUARD | {} | {}] `{}` [{}]: {}",
                    tag,
                    g.kind.code(),
                    g.type_name,
                    g.fingerprint,
                    g.message
                );
            }
        }
        for bvf in &bidirectional_vacuous_failures {
            println!("  [GUARD | BIDIRECTIONAL_CEGAR] {bvf}");
        }
        for e in &new_entries {
            let conf = e.head_confidence.map(|c| c.as_str()).unwrap_or("EXACT");
            let fp = canonical_fingerprint(&e.type_name, e.kind.as_str(), &e.id);
            println!(
                "  [NEW | {} | {}] `{}` ({}) {} [{}]: {}",
                e.kind.as_str(),
                conf,
                e.type_name,
                e.file,
                e.id,
                fp,
                e.message
            );
            println!("    hint: {}", e.fix_hint);
            if !e.trace.is_empty() {
                println!("    counterexample ({} steps):", e.trace.len());
                for (idx, step) in e.trace.iter().enumerate() {
                    println!("      {idx}. {} => {}", step.event, step.state_summary);
                }
            }
        }
        for e in &fixed_entries {
            let detail = match (e.base_confidence, e.head_confidence) {
                (Some(b), Some(h)) => format!("{} -> {}", b.as_str(), h.as_str()),
                (Some(b), None) => format!("{} -> CLEARED", b.as_str()),
                _ => "CLEARED".to_string(),
            };
            println!(
                "  [FIXED | {} | {}] `{}` ({}) {}",
                e.kind.as_str(),
                detail,
                e.type_name,
                e.file,
                e.id
            );
        }
        for e in &pre_existing_entries {
            let conf = e.head_confidence.map(|c| c.as_str()).unwrap_or("EXACT");
            println!(
                "  [PRE-EXISTING | {} | {}] `{}` ({}) {} (non-blocking)",
                e.kind.as_str(),
                conf,
                e.type_name,
                e.file,
                e.id
            );
        }
    }

    if blocking_regressions {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn collect_rust_and_ts_prod_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut children: Vec<PathBuf> = entries
        .filter_map(|e| e.ok().map(|de| de.path()))
        .collect();
    children.sort();
    for path in children {
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if path.is_dir() {
            if name.starts_with("build-")
                || matches!(
                    name,
                    "target"
                        | ".git"
                        | ".next"
                        | ".nuxt"
                        | ".astro"
                        | ".output"
                        | ".vercel"
                        | "coverage"
                        | "test"
                        | "tests"
                        | "test-utils"
                        | "testing"
                        | "__tests__"
                        | "__pycache__"
                        | ".venv"
                        | "venv"
                        | "benches"
                        | "examples"
                        | "docs"
                        | "docs_src"
                        | "node_modules"
                        | "dist"
                        | "build"
                        | "vendor"
                        | ".gradle"
                        | "out"
                        | "bin"
                )
            {
                continue;
            }
            collect_rust_and_ts_prod_files(&path, out);
        } else if !name.ends_with(".test.ts")
            && !name.ends_with(".spec.ts")
            && !name.ends_with(".d.ts")
            && !name.ends_with(".min.js")
            && !name.ends_with(".min.mjs")
            && !name.ends_with(".bundle.js")
            && !name.ends_with(".bundle.mjs")
            && !name.starts_with("test_")
            && !name.ends_with("_test.py")
            && !name.ends_with("_test.go")
            && !name.ends_with("Test.java")
            && !name.ends_with("Tests.java")
            && !name.ends_with("IT.java")
            && !name.contains("test-util")
            && !name.contains("test_util")
            && name != "testing.rs"
            && name != "conftest.py"
            && detect_language(name).is_some()
        {
            out.push(path);
        }
    }
}

fn collect_rust_prod_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut children: Vec<PathBuf> = entries
        .filter_map(|e| e.ok().map(|de| de.path()))
        .collect();
    children.sort();
    for path in children {
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if path.is_dir() {
            if matches!(
                name,
                "target" | ".git" | "tests" | "benches" | "examples" | "node_modules"
            ) {
                continue;
            }
            collect_rust_prod_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

/// Thin Port adapter connecting `ilvm-cli`'s live CEGAR execution to its own
/// self-hosted, formally verified pure core (`crates/ilvm-cli/src/cegar_verifier_v1/`).
struct CliCegarPort {
    harness_prepared: bool,
    /// `None` => compiler/runtime fault (`Ambiguous`); `Some(None)` => unobserved; `Some(Some((verdict, detail)))`.
    verdict_entry: Option<Option<(String, String)>>,
    observed_detail: String,
}

impl cegar_verifier_v1::CegarStatePort for CliCegarPort {
    fn execute(
        &mut self,
        effect: cegar_verifier_v1::Effect,
        state: &mut cegar_verifier_v1::CegarState,
    ) -> cegar_verifier_v1::EffectOutcome {
        match effect {
            cegar_verifier_v1::Effect::PrepareHarness => {
                if self.harness_prepared {
                    state.harness_ready = true;
                    cegar_verifier_v1::EffectOutcome::PrepareHarnessOk
                } else {
                    cegar_verifier_v1::EffectOutcome::Rejected
                }
            }
            cegar_verifier_v1::Effect::ExecuteHarness => match &self.verdict_entry {
                None => cegar_verifier_v1::EffectOutcome::Ambiguous,
                Some(None) => cegar_verifier_v1::EffectOutcome::ExecuteHarnessOk(
                    cegar_verifier_v1::HarnessVerdict::Unobserved,
                ),
                Some(Some((verdict, detail))) => {
                    self.observed_detail = detail.clone();
                    let hv = match verdict.as_str() {
                        "CONFIRMED_REAL_BUG" => {
                            cegar_verifier_v1::HarnessVerdict::ConfirmedRealBug
                        }
                        "SPURIOUS_ABSTRACT_PATH" => {
                            cegar_verifier_v1::HarnessVerdict::SpuriousAbstractPath
                        }
                        _ => cegar_verifier_v1::HarnessVerdict::Unobserved,
                    };
                    cegar_verifier_v1::EffectOutcome::ExecuteHarnessOk(hv)
                }
            },
        }
    }
}

/// Drive the self-hosted `cegar_verifier_v1` core with Online Runtime Verification (`FailFast`).
fn drive_cegar_verified<P: cegar_verifier_v1::CegarStatePort>(
    machine: &mut cegar_verifier_v1::Machine,
    start: cegar_verifier_v1::Input,
    port: &mut P,
) -> Result<Option<Result<(), &'static str>>, &'static str> {
    let mut pending: Option<cegar_verifier_v1::Effect> = None;
    let mut fin = machine.observe(
        start,
        cegar_verifier_v1::OnViolation::FailFast,
        |e| pending = Some(e),
        |ev| {
            eprintln!(
                "INTERNAL RV VIOLATION [{}]: {}",
                ev.invariant_id, ev.description
            );
        },
    )?;
    let mut steps = 0usize;
    while let Some(eff) = pending.take() {
        if steps >= 16 {
            return Err("max_steps exceeded");
        }
        steps += 1;
        let outcome = port.execute(eff, &mut machine.state);
        fin = machine.observe(
            cegar_verifier_v1::Input::Resume(outcome),
            cegar_verifier_v1::OnViolation::FailFast,
            |e| pending = Some(e),
            |ev| {
                eprintln!(
                    "INTERNAL RV VIOLATION [{}]: {}",
                    ev.invariant_id, ev.description
                );
            },
        )?;
    }
    Ok(fin)
}

pub(crate) struct CegarRunResult {
    pub(crate) verdicts: Option<BTreeMap<String, (String, String)>>,
    pub(crate) runner_desc: String,
    pub(crate) failure_reason: Option<String>,
}

pub(crate) fn extract_concise_error(stderr: &str, stdout: &str) -> String {
    let pick_from = |text: &str| -> Option<String> {
        let lines: Vec<&str> = text
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty())
            .collect();
        // Prefer high-signal language error lines
        for line in lines.iter().rev() {
            if line.contains("ModuleNotFoundError")
                || line.contains("ImportError")
                || line.contains("SyntaxError")
                || line.contains("TypeError")
                || line.contains("ReferenceError")
                || line.contains("ERR_")
                || line.starts_with("Error:")
                || line.starts_with("error[E")
                || line.starts_with("error:")
            {
                return Some((*line).to_string());
            }
        }
        lines.last().map(|s| (*s).to_string())
    };
    let raw = pick_from(stderr)
        .or_else(|| pick_from(stdout))
        .unwrap_or_else(|| "non-zero exit with empty output".to_string());
    let cleaned = raw.replace(['\r', '\n', '\t'], " ");
    let mut out = String::new();
    for ch in cleaned.chars().take(160) {
        out.push(ch);
    }
    if cleaned.chars().count() > 160 {
        out.push_str("...");
    }
    out
}

pub(crate) fn discover_python_env(source_file: &Path) -> (PathBuf, Vec<PathBuf>) {
    let mut extra_paths: Vec<PathBuf> = Vec::new();
    let mut discovered_venv_py: Option<PathBuf> = None;

    // 1. Outermost Python package parent (handles relative imports inside packages)
    if let Some(mut cur) = source_file.parent() {
        let mut inside_pkg = false;
        while cur.join("__init__.py").is_file() {
            inside_pkg = true;
            match cur.parent() {
                Some(p) if p != cur => cur = p,
                _ => break,
            }
        }
        if inside_pkg {
            extra_paths.push(cur.to_path_buf());
        }
    }

    // 2. Walk upward for project root & local virtualenvs (.venv / venv)
    let mut cur_opt = source_file.parent();
    let mut depth = 0usize;
    while let Some(dir) = cur_opt {
        if depth > 10 {
            break;
        }
        depth += 1;
        if discovered_venv_py.is_none() {
            for rel in [
                ".venv/bin/python",
                ".venv/bin/python3",
                "venv/bin/python",
                "venv/bin/python3",
                ".venv/Scripts/python.exe",
                "venv/Scripts/python.exe",
            ] {
                let cand = dir.join(rel);
                if cand.is_file() {
                    discovered_venv_py = Some(cand);
                    break;
                }
            }
        }
        let is_py_root = dir.join("pyproject.toml").is_file()
            || dir.join("setup.py").is_file()
            || dir.join("setup.cfg").is_file();
        if is_py_root {
            if !extra_paths.contains(&dir.to_path_buf()) {
                extra_paths.push(dir.to_path_buf());
            }
            let src_dir = dir.join("src");
            if src_dir.is_dir() && !extra_paths.contains(&src_dir) {
                extra_paths.push(src_dir);
            }
            if discovered_venv_py.is_some() {
                break;
            }
        }
        if dir.join(".git").exists() && discovered_venv_py.is_some() {
            break;
        }
        cur_opt = dir.parent();
    }

    // Priority: explicit ILVM_CEGAR_PYTHON > repo .venv/venv > active VIRTUAL_ENV > system python3
    let python_bin = env::var_os("ILVM_CEGAR_PYTHON")
        .map(PathBuf::from)
        .filter(|p| p.is_file())
        .or(discovered_venv_py)
        .or_else(|| {
            env::var_os("VIRTUAL_ENV").and_then(|v| {
                let root = PathBuf::from(v);
                ["bin/python", "bin/python3", "Scripts/python.exe"]
                    .iter()
                    .map(|rel| root.join(rel))
                    .find(|p| p.is_file())
            })
        })
        .unwrap_or_else(|| {
            if cfg!(windows) {
                PathBuf::from("python")
            } else {
                PathBuf::from("python3")
            }
        });

    (python_bin, extra_paths)
}

fn discover_js_env(source_file: &Path) -> (PathBuf, Vec<String>, Option<PathBuf>, Option<PathBuf>) {
    let is_ts = matches!(
        source_file.extension().and_then(|e| e.to_str()),
        Some("ts" | "tsx" | "mts" | "cts" | "jsx")
    );
    let mut node_modules_dir: Option<PathBuf> = None;
    let mut pkg_root: Option<PathBuf> = None;
    let mut tsx_bin: Option<PathBuf> = None;

    let mut cur_opt = source_file.parent();
    let mut depth = 0usize;
    while let Some(dir) = cur_opt {
        if depth > 10 {
            break;
        }
        depth += 1;
        if pkg_root.is_none() && dir.join("package.json").is_file() {
            pkg_root = Some(dir.to_path_buf());
        }
        let nm = dir.join("node_modules");
        if nm.is_dir() {
            if node_modules_dir.is_none() {
                node_modules_dir = Some(nm.clone());
            }
            if tsx_bin.is_none() {
                for bin_name in ["tsx", "tsx.cmd"] {
                    let cand = nm.join(".bin").join(bin_name);
                    if cand.is_file() {
                        tsx_bin = Some(cand);
                        break;
                    }
                }
            }
        }
        if dir.join(".git").exists() && node_modules_dir.is_some() {
            break;
        }
        cur_opt = dir.parent();
    }

    if let Some(explicit) = env::var_os("ILVM_CEGAR_NODE")
        .map(PathBuf::from)
        .filter(|p| p.is_file())
    {
        return (explicit, Vec::new(), node_modules_dir, pkg_root);
    }

    if is_ts {
        if let Some(tsx) = tsx_bin {
            return (tsx, Vec::new(), node_modules_dir, pkg_root);
        }
        return (
            PathBuf::from("node"),
            vec!["--experimental-strip-types".to_string()],
            node_modules_dir,
            pkg_root,
        );
    }

    (PathBuf::from("node"), Vec::new(), node_modules_dir, pkg_root)
}

pub(crate) fn find_ancestor_file(start: &Path, file_name: &str) -> Option<PathBuf> {
    let mut cur = start.parent();
    let mut depth = 0usize;
    while let Some(dir) = cur {
        if depth > 10 {
            break;
        }
        depth += 1;
        let cand = dir.join(file_name);
        if cand.is_file() {
            return Some(cand);
        }
        cur = dir.parent();
    }
    None
}

pub(crate) fn parse_cegar_verdicts(stdout: &str) -> BTreeMap<String, (String, String)> {
    let mut verdicts = BTreeMap::new();
    for line in stdout.lines() {
        let Some(rest) = line.strip_prefix("ILVM_CEGAR_VERDICT ") else {
            continue;
        };
        let mut case_id = None;
        let mut verdict = None;
        let detail = rest
            .split_once(" detail=")
            .map(|(_, d)| d.trim().to_string())
            .unwrap_or_default();
        let head = rest.split_once(" detail=").map(|(h, _)| h).unwrap_or(rest);
        for tok in head.split_whitespace() {
            if let Some(v) = tok.strip_prefix("case=") {
                case_id = Some(v.to_string());
            } else if let Some(v) = tok.strip_prefix("verdict=") {
                verdict = Some(v.to_string());
            }
        }
        if let (Some(c), Some(v)) = (case_id, verdict) {
            verdicts.insert(c, (v, detail));
        }
    }
    verdicts
}

/// Live CEGAR concretization runner (`--verify-repro`): auto-discovers repo virtualenv /
/// `PYTHONPATH` / `node_modules` / `tsx` / `Cargo.toml` context, executes the emitted
/// concrete harness using the native host toolchain, and returns either parsed
/// `ILVM_CEGAR_VERDICT` records or an explicit Fail-Closed diagnostic reason.
fn run_live_cegar_harness(
    lang: ilvm_scan::model::Language,
    repro_file: &Path,
    source_file: &Path,
) -> CegarRunResult {
    match lang {
        ilvm_scan::model::Language::Rust => {
            let bin = repro_file.with_extension("cegar_bin");
            let Some(repro_s) = repro_file.to_str() else {
                return CegarRunResult {
                    verdicts: None,
                    runner_desc: "rustc".to_string(),
                    failure_reason: Some("non-UTF-8 repro path".to_string()),
                };
            };
            let Some(bin_s) = bin.to_str() else {
                return CegarRunResult {
                    verdicts: None,
                    runner_desc: "rustc".to_string(),
                    failure_reason: Some("non-UTF-8 binary path".to_string()),
                };
            };
            let compiled = match Command::new("rustc")
                .args(["--edition", "2021", repro_s, "-o", bin_s])
                .output()
            {
                Ok(out) => out,
                Err(e) => {
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc: "rustc".to_string(),
                        failure_reason: Some(format!("failed to invoke rustc: {e}")),
                    };
                }
            };
            if !compiled.status.success() {
                let _ = fs::remove_file(&bin);
                let err = extract_concise_error(
                    &String::from_utf8_lossy(&compiled.stderr),
                    &String::from_utf8_lossy(&compiled.stdout),
                );
                let reason = if find_ancestor_file(source_file, "Cargo.toml").is_some() {
                    format!("Cargo crate dependencies required for standalone rustc ({err})")
                } else {
                    err
                };
                return CegarRunResult {
                    verdicts: None,
                    runner_desc: "rustc".to_string(),
                    failure_reason: Some(reason),
                };
            }
            let ran = match Command::new(&bin).output() {
                Ok(out) => out,
                Err(e) => {
                    let _ = fs::remove_file(&bin);
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc: "rustc".to_string(),
                        failure_reason: Some(format!("failed to run compiled harness: {e}")),
                    };
                }
            };
            let _ = fs::remove_file(&bin);
            if !ran.status.success() {
                let err = extract_concise_error(
                    &String::from_utf8_lossy(&ran.stderr),
                    &String::from_utf8_lossy(&ran.stdout),
                );
                return CegarRunResult {
                    verdicts: None,
                    runner_desc: "rustc".to_string(),
                    failure_reason: Some(err),
                };
            }
            let stdout = String::from_utf8_lossy(&ran.stdout);
            CegarRunResult {
                verdicts: Some(parse_cegar_verdicts(&stdout)),
                runner_desc: "rustc".to_string(),
                failure_reason: None,
            }
        }
        ilvm_scan::model::Language::TypeScript => {
            let (runner_bin, runner_args, node_modules, pkg_root) = discover_js_env(source_file);
            let runner_desc = if runner_args.is_empty() {
                runner_bin.display().to_string()
            } else {
                format!("{} {}", runner_bin.display(), runner_args.join(" "))
            };
            let mut cmd = Command::new(&runner_bin);
            cmd.args(&runner_args).arg(repro_file);
            if let Some(ref root) = pkg_root {
                cmd.current_dir(root);
            }
            if let Some(ref nm) = node_modules {
                let mut paths = vec![nm.clone()];
                if let Some(existing) = env::var_os("NODE_PATH") {
                    paths.extend(env::split_paths(&existing));
                }
                if let Ok(joined) = env::join_paths(paths) {
                    cmd.env("NODE_PATH", joined);
                }
            }
            let ran = match cmd.output() {
                Ok(out) => out,
                Err(e) => {
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc,
                        failure_reason: Some(format!("failed to spawn JS/TS runner: {e}")),
                    };
                }
            };
            if !ran.status.success() {
                let err = extract_concise_error(
                    &String::from_utf8_lossy(&ran.stderr),
                    &String::from_utf8_lossy(&ran.stdout),
                );
                return CegarRunResult {
                    verdicts: None,
                    runner_desc,
                    failure_reason: Some(err),
                };
            }
            let stdout = String::from_utf8_lossy(&ran.stdout);
            CegarRunResult {
                verdicts: Some(parse_cegar_verdicts(&stdout)),
                runner_desc,
                failure_reason: None,
            }
        }
        ilvm_scan::model::Language::Python => {
            let (python_bin, mut py_paths) = discover_python_env(source_file);
            let runner_desc = python_bin.display().to_string();
            let mut cmd = Command::new(&python_bin);
            cmd.arg(repro_file);
            if !py_paths.is_empty() {
                if let Some(existing) = env::var_os("PYTHONPATH") {
                    py_paths.extend(env::split_paths(&existing));
                }
                if let Ok(joined) = env::join_paths(py_paths) {
                    cmd.env("PYTHONPATH", joined);
                }
            }
            let ran = match cmd.output() {
                Ok(out) => out,
                Err(e) => {
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc,
                        failure_reason: Some(format!("failed to spawn Python interpreter: {e}")),
                    };
                }
            };
            if !ran.status.success() {
                let err = extract_concise_error(
                    &String::from_utf8_lossy(&ran.stderr),
                    &String::from_utf8_lossy(&ran.stdout),
                );
                return CegarRunResult {
                    verdicts: None,
                    runner_desc,
                    failure_reason: Some(err),
                };
            }
            let stdout = String::from_utf8_lossy(&ran.stdout);
            CegarRunResult {
                verdicts: Some(parse_cegar_verdicts(&stdout)),
                runner_desc,
                failure_reason: None,
            }
        }
        ilvm_scan::model::Language::Go => {
            let go_bin = env::var("ILVM_CEGAR_GO").unwrap_or_else(|_| "go".to_string());
            let runner_desc = format!("{go_bin} test");
            let work_dir = source_file
                .parent()
                .unwrap_or_else(|| Path::new("."))
                .to_path_buf();
            let temp_test = work_dir.join(
                repro_file
                    .file_name()
                    .unwrap_or_else(|| std::ffi::OsStr::new("ilvm_cegar_repro_test.go")),
            );
            let copied = temp_test != repro_file;
            if copied && let Err(e) = fs::copy(repro_file, &temp_test) {
                return CegarRunResult {
                    verdicts: None,
                    runner_desc,
                    failure_reason: Some(format!("failed to stage Go CEGAR test: {e}")),
                };
            }
            let ran = Command::new(&go_bin)
                .args(["test", "-v", "-run", "TestIlvmCegar"])
                .current_dir(&work_dir)
                .output();
            if copied {
                let _ = fs::remove_file(&temp_test);
            }
            let ran = match ran {
                Ok(out) => out,
                Err(e) => {
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc,
                        failure_reason: Some(format!("failed to invoke Go toolchain (`{go_bin}`): {e}")),
                    };
                }
            };
            if !ran.status.success() {
                let err = extract_concise_error(
                    &String::from_utf8_lossy(&ran.stderr),
                    &String::from_utf8_lossy(&ran.stdout),
                );
                return CegarRunResult {
                    verdicts: None,
                    runner_desc,
                    failure_reason: Some(err),
                };
            }
            let stdout = String::from_utf8_lossy(&ran.stdout);
            CegarRunResult {
                verdicts: Some(parse_cegar_verdicts(&stdout)),
                runner_desc,
                failure_reason: None,
            }
        }
        ilvm_scan::model::Language::Java => {
            let javac_bin = env::var("ILVM_CEGAR_JAVAC").unwrap_or_else(|_| "javac".to_string());
            let java_bin = env::var("ILVM_CEGAR_JAVA").unwrap_or_else(|_| "java".to_string());
            let runner_desc = format!("{javac_bin} + {java_bin}");
            let out_dir = repro_file
                .parent()
                .unwrap_or_else(|| Path::new("."))
                .join("ilvm_java_classes");
            let _ = fs::create_dir_all(&out_dir);
            let compiled = match Command::new(&javac_bin)
                .args([
                    "-d",
                    out_dir.to_str().unwrap_or("."),
                    source_file.to_str().unwrap_or_default(),
                    repro_file.to_str().unwrap_or_default(),
                ])
                .output()
            {
                Ok(out) => out,
                Err(e) => {
                    let _ = fs::remove_dir_all(&out_dir);
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc,
                        failure_reason: Some(format!("failed to invoke `{javac_bin}`: {e}")),
                    };
                }
            };
            if !compiled.status.success() {
                let _ = fs::remove_dir_all(&out_dir);
                let err = extract_concise_error(
                    &String::from_utf8_lossy(&compiled.stderr),
                    &String::from_utf8_lossy(&compiled.stdout),
                );
                return CegarRunResult {
                    verdicts: None,
                    runner_desc,
                    failure_reason: Some(err),
                };
            }
            let main_cls = repro_file
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or_default();
            let ran = Command::new(&java_bin)
                .args(["-ea", "-cp", out_dir.to_str().unwrap_or("."), main_cls])
                .output();
            let _ = fs::remove_dir_all(&out_dir);
            let ran = match ran {
                Ok(out) => out,
                Err(e) => {
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc,
                        failure_reason: Some(format!("failed to invoke `{java_bin}`: {e}")),
                    };
                }
            };
            if !ran.status.success() {
                let err = extract_concise_error(
                    &String::from_utf8_lossy(&ran.stderr),
                    &String::from_utf8_lossy(&ran.stdout),
                );
                return CegarRunResult {
                    verdicts: None,
                    runner_desc,
                    failure_reason: Some(err),
                };
            }
            let stdout = String::from_utf8_lossy(&ran.stdout);
            CegarRunResult {
                verdicts: Some(parse_cegar_verdicts(&stdout)),
                runner_desc,
                failure_reason: None,
            }
        }
    }
}

fn cmd_cluster_check(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!(
            "usage: ilvm cluster-check <file.ilvm> [--nodes N] [--no-drop] [--no-dup] [--no-reorder] [--no-partition] [--no-crash] [--no-symmetry] [--fairness none|weak|strong] [--max-states N] [--max-u64 N] [--max-in-flight N] [--max-dup N] [--emit-tla <dir>] [--emit-lean <dir>] [--emit-lean-param <dir>] [--seed N] [--swarm] [--dst-trials N] [--dst-steps N] [--format text|json]"
        );
        return ExitCode::FAILURE;
    };
    let mut cfg = ClusterCheckConfig::default();
    let mut json_output = false;
    let mut emit_tla_dir: Option<PathBuf> = None;
    let mut emit_lean_dir: Option<PathBuf> = None;
    let mut emit_lean_param_dir: Option<PathBuf> = None;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--nodes" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                    && n >= 2
                {
                    cfg.node_count_override = Some(n);
                    i += 2;
                    continue;
                }
                eprintln!("error: --nodes requires an integer >= 2");
                return ExitCode::FAILURE;
            }
            "--no-drop" => {
                cfg.faults.drop = false;
                i += 1;
            }
            "--no-dup" => {
                cfg.faults.duplicate = false;
                i += 1;
            }
            "--no-reorder" => {
                cfg.faults.reorder = false;
                i += 1;
            }
            "--no-partition" => {
                cfg.faults.partition = false;
                i += 1;
            }
            "--no-crash" => {
                cfg.faults.crash_restart = false;
                i += 1;
            }
            "--no-symmetry" => {
                cfg.symmetry_reduction = false;
                i += 1;
            }
            "--fairness" => {
                if let Some(v) = args.get(i + 1)
                    && let Some(fm) = FairnessMode::parse(v)
                {
                    cfg.fairness = fm;
                    i += 2;
                    continue;
                }
                eprintln!("error: --fairness requires 'none', 'weak', or 'strong'");
                return ExitCode::FAILURE;
            }
            "--max-states" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                {
                    cfg.max_states = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --max-states requires an integer");
                return ExitCode::FAILURE;
            }
            "--max-u64" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<u64>()
                {
                    cfg.max_u64_bound = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --max-u64 requires an unsigned integer");
                return ExitCode::FAILURE;
            }
            "--max-in-flight" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                {
                    cfg.faults.max_in_flight = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --max-in-flight requires an integer");
                return ExitCode::FAILURE;
            }
            "--max-dup" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<u8>()
                    && n >= 1
                {
                    cfg.faults.max_dup_count = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --max-dup requires an integer >= 1");
                return ExitCode::FAILURE;
            }
            "--emit-tla" => {
                if let Some(p) = args.get(i + 1) {
                    emit_tla_dir = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --emit-tla requires an output directory path");
                return ExitCode::FAILURE;
            }
            "--emit-lean" => {
                if let Some(p) = args.get(i + 1) {
                    emit_lean_dir = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --emit-lean requires an output directory path");
                return ExitCode::FAILURE;
            }
            "--emit-lean-param" => {
                if let Some(p) = args.get(i + 1) {
                    emit_lean_param_dir = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --emit-lean-param requires an output directory path");
                return ExitCode::FAILURE;
            }
            "--seed" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(s) = v.parse::<u64>()
                {
                    cfg.dst_seed = Some(s);
                    i += 2;
                    continue;
                }
                eprintln!("error: --seed requires an unsigned 64-bit integer");
                return ExitCode::FAILURE;
            }
            "--swarm" => {
                cfg.dst_swarm = true;
                i += 1;
            }
            "--dst-trials" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                    && n >= 1
                {
                    cfg.dst_trials = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --dst-trials requires an integer >= 1");
                return ExitCode::FAILURE;
            }
            "--dst-steps" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                    && n >= 1
                {
                    cfg.dst_max_steps = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --dst-steps requires an integer >= 1");
                return ExitCode::FAILURE;
            }
            "--format" => {
                if let Some(v) = args.get(i + 1) {
                    match v.as_str() {
                        "json" => json_output = true,
                        "text" => json_output = false,
                        other => {
                            eprintln!("error: unknown --format '{other}'");
                            return ExitCode::FAILURE;
                        }
                    }
                    i += 2;
                    continue;
                }
                eprintln!("error: --format requires 'text' or 'json'");
                return ExitCode::FAILURE;
            }
            other => {
                eprintln!("error: unknown cluster-check option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    let (ir, report) = match check_cluster_source(&src, &cfg) {
        Ok(res) => res,
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            return ExitCode::FAILURE;
        }
    };

    if let Some(dir) = &emit_tla_dir {
        if let Err(e) = fs::create_dir_all(dir) {
            eprintln!("error: cannot create TLA+ output dir `{}`: {e}", dir.display());
            return ExitCode::FAILURE;
        }
        let stem = format!("{}_cluster_v{}", ir.name, ir.version);
        let (tla_src, cfg_src) = emit_tla_cluster(&ir, &cfg);
        let tla_path = dir.join(format!("{stem}.tla"));
        let cfg_path = dir.join(format!("{stem}.cfg"));
        if let Err(e) = fs::write(&tla_path, tla_src) {
            eprintln!("error: cannot write `{}`: {e}", tla_path.display());
            return ExitCode::FAILURE;
        }
        if let Err(e) = fs::write(&cfg_path, cfg_src) {
            eprintln!("error: cannot write `{}`: {e}", cfg_path.display());
            return ExitCode::FAILURE;
        }
    }
    if let Some(dir) = &emit_lean_dir {
        if let Err(e) = fs::create_dir_all(dir) {
            eprintln!("error: cannot create Lean output dir `{}`: {e}", dir.display());
            return ExitCode::FAILURE;
        }
        let stem = format!("{}_cluster_v{}", ir.name, ir.version);
        let lean_src = emit_lean_cluster(&ir, &cfg);
        let lean_path = dir.join(format!("{stem}.lean"));
        if let Err(e) = fs::write(&lean_path, lean_src) {
            eprintln!("error: cannot write `{}`: {e}", lean_path.display());
            return ExitCode::FAILURE;
        }
    }
    if let Some(dir) = &emit_lean_param_dir {
        if let Err(e) = fs::create_dir_all(dir) {
            eprintln!("error: cannot create Lean param output dir `{}`: {e}", dir.display());
            return ExitCode::FAILURE;
        }
        let stem = format!("{}_cluster_v{}_param", ir.name, ir.version);
        let lean_src = emit_lean_cluster_parameterized(&ir, &cfg);
        let lean_path = dir.join(format!("{stem}.lean"));
        if let Err(e) = fs::write(&lean_path, lean_src) {
            eprintln!("error: cannot write `{}`: {e}", lean_path.display());
            return ExitCode::FAILURE;
        }
        if is_raft_majority_quorum_eligible(&ir) {
            let q_src = emit_lean_param_raft_quorum(&ir, &cfg, true);
            let q_path = dir.join(format!("{stem}_quorum.lean"));
            if let Err(e) = fs::write(&q_path, q_src) {
                eprintln!("error: cannot write `{}`: {e}", q_path.display());
                return ExitCode::FAILURE;
            }
        }
    }

    let cutoff_cert = analyze_cluster_cutoff(&ir);

    if json_output {
        let mut base = format_cluster_report_json(&ir, &report);
        if let Some(ref cc) = cutoff_cert
            && let Some(pos) = base.rfind('}')
        {
            let cc_json = format_cutoff_json(cc);
            let indented = cc_json
                .lines()
                .map(|l| format!("  {l}"))
                .collect::<Vec<_>>()
                .join("\n");
            let prefix = base[..pos].trim_end();
            base = format!("{prefix},\n  \"cutoff_certificate\":\n{indented}\n}}\n");
        }
        print!("{base}");
        return if report.is_ok() {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        };
    }

    if let Some(cex) = report.violation {
        eprintln!(
            "FAIL CLUSTER [{}] — {}",
            cex.invariant_id, cex.business_description
        );
        eprintln!(
            "Cluster `{}` ({} nodes, symmetry={}): {} states, {} edges ({} trace steps):",
            ir.name,
            report.node_count,
            report.symmetry_reduction,
            report.states_explored,
            report.edges_explored,
            cex.trace.len()
        );
        for (idx, step) in cex.trace.iter().enumerate() {
            eprintln!("  {idx}. {}  ==>  {}", step.event, step.state_summary);
        }
        return ExitCode::FAILURE;
    }
    if let Some(lv) = report.liveness_violation {
        eprintln!(
            "FAIL CLUSTER LIVENESS [{} | {}] — {}",
            lv.property_id, lv.kind, lv.business_description
        );
        for (idx, step) in lv.stem.iter().enumerate() {
            eprintln!("  {idx}. {}  ==>  {}", step.event, step.state_summary);
        }
        for (idx, step) in lv.cycle.iter().enumerate() {
            eprintln!("  [C{idx}] {}  ==>  {}", step.event, step.state_summary);
        }
        return ExitCode::FAILURE;
    }
    println!(
        "OK cluster `{}` ({} nodes, symmetry={}): {} states, {} edges verified{}",
        ir.name,
        report.node_count,
        report.symmetry_reduction,
        report.states_explored,
        report.edges_explored,
        if report.dst_runs > 0 {
            format!(", +DST {} runs ({} steps)", report.dst_runs, report.dst_steps)
        } else {
            String::new()
        }
    );
    if report.truncated {
        println!(
            "   warning: cluster state space truncated at max_states={}",
            cfg.max_states
        );
    }
    if let Some(ref cc) = cutoff_cert {
        println!(
            "   cutoff_certificate: {} (certified_for_all_n={}, cutoff={:?}) — {}",
            cc.class.as_str(),
            cc.certified_for_all_n,
            cc.certified_cutoff_n,
            cc.recommendation
        );
    }
    ExitCode::SUCCESS
}

fn cmd_compose(args: &[String]) -> ExitCode {
    if args.len() < 2 {
        eprintln!(
            "usage: ilvm compose <a.ilvm> <b.ilvm> [--link a:effect=flow] [--joint-invariant <expr>] [--strict-ag] [--max-states N] [--format text|json]"
        );
        return ExitCode::FAILURE;
    }
    let path_a = &args[0];
    let path_b = &args[1];
    let mut cfg = CompositionConfig::default();
    let mut json_output = false;
    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--link" => {
                if let Some(v) = args.get(i + 1)
                    && let Some(link) = parse_cli_effect_link(v)
                {
                    cfg.links.push(link);
                    i += 2;
                    continue;
                }
                eprintln!("error: --link requires 'a:<effect>=<callee_flow>' or 'b:<effect>=<callee_flow>'");
                return ExitCode::FAILURE;
            }
            "--joint-invariant" => {
                if let Some(v) = args.get(i + 1) {
                    let idx = cfg.joint_invariants.len() + 1;
                    cfg.joint_invariants.push(JointInvariantSpec {
                        id: format!("INV_JOINT_{idx}"),
                        description: format!("joint invariant: {v}"),
                        expr_src: v.clone(),
                    });
                    i += 2;
                    continue;
                }
                eprintln!("error: --joint-invariant requires an expression");
                return ExitCode::FAILURE;
            }
            "--strict-ag" => {
                cfg.strict_assume_guarantee = true;
                i += 1;
            }
            "--max-states" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                {
                    cfg.max_states = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --max-states requires an integer");
                return ExitCode::FAILURE;
            }
            "--format" => {
                if let Some(v) = args.get(i + 1) {
                    match v.as_str() {
                        "json" => json_output = true,
                        "text" => json_output = false,
                        other => {
                            eprintln!("error: unknown --format '{other}'");
                            return ExitCode::FAILURE;
                        }
                    }
                    i += 2;
                    continue;
                }
                eprintln!("error: --format requires 'text' or 'json'");
                return ExitCode::FAILURE;
            }
            other => {
                eprintln!("error: unknown compose option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    let Ok(src_a) = read_src(path_a) else {
        return ExitCode::FAILURE;
    };
    let Ok(src_b) = read_src(path_b) else {
        return ExitCode::FAILURE;
    };
    let (_, _, report) = match compose_sources(&src_a, &src_b, &cfg) {
        Ok(r) => r,
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            return ExitCode::FAILURE;
        }
    };
    print_composition_result(&report, json_output)
}

fn parse_cli_effect_link(raw: &str) -> Option<EffectLink> {
    let (side_s, rest) = raw.split_once(':')?;
    let (eff, flow) = rest.split_once('=')?;
    let caller = match side_s.trim().to_ascii_lowercase().as_str() {
        "a" => CallerSide::A,
        "b" => CallerSide::B,
        _ => return None,
    };
    if eff.trim().is_empty() || flow.trim().is_empty() {
        return None;
    }
    Some(EffectLink {
        caller,
        effect: eff.trim().to_string(),
        callee_flow: flow.trim().to_string(),
    })
}

fn print_composition_result(
    report: &ilvm_core::compose::CompositionReport,
    json_output: bool,
) -> ExitCode {
    if json_output {
        print!("{}", format_composition_report_json(report));
        return if report.is_ok() {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        };
    }
    if let Some(cex) = &report.violation {
        eprintln!(
            "FAIL COMPOSE `{} + {}` [{}] — {}",
            report.module_a, report.module_b, cex.invariant_id, cex.business_description
        );
        eprintln!(
            "Explored {} product states, {} edges ({} links):",
            report.states_explored,
            report.edges_explored,
            report.links_active.len()
        );
        for (idx, step) in cex.trace.iter().enumerate() {
            eprintln!("  {idx}. {}  ==>  {}", step.event, step.state_summary);
        }
        return ExitCode::FAILURE;
    }
    if !report.local_a_ok || !report.local_b_ok {
        eprintln!(
            "FAIL COMPOSE `{} + {}`: local safety check failed (local_a_ok={}, local_b_ok={})",
            report.module_a, report.module_b, report.local_a_ok, report.local_b_ok
        );
        return ExitCode::FAILURE;
    }
    println!(
        "OK compose `{} + {}`: {} product states, {} edges, {} contract link(s) verified.",
        report.module_a,
        report.module_b,
        report.states_explored,
        report.edges_explored,
        report.links_active.len()
    );
    ExitCode::SUCCESS
}

fn cmd_hyper_check(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!(
            "usage: ilvm hyper-check <file.ilvm> --mode non-interference|crash-transparency|equivalence --obs <f1,f2> [--high <fl1,fl2>] [--volatile <f1,f2>] [--other <opt.ilvm>] [--max-states N] [--format text|json]"
        );
        return ExitCode::FAILURE;
    };
    let mut mode: Option<String> = None;
    let mut obs: Vec<String> = Vec::new();
    let mut high: Vec<String> = Vec::new();
    let mut volatile: Vec<String> = Vec::new();
    let mut other_path: Option<String> = None;
    let mut cfg = HyperConfig::default();
    let mut json_output = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--mode" => {
                if let Some(v) = args.get(i + 1) {
                    mode = Some(v.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --mode requires non-interference|crash-transparency|equivalence");
                return ExitCode::FAILURE;
            }
            "--obs" => {
                if let Some(v) = args.get(i + 1) {
                    obs.extend(
                        v.split(',')
                            .map(str::trim)
                            .filter(|s| !s.is_empty())
                            .map(String::from),
                    );
                    i += 2;
                    continue;
                }
                eprintln!("error: --obs requires comma-separated observable field names");
                return ExitCode::FAILURE;
            }
            "--high" => {
                if let Some(v) = args.get(i + 1) {
                    high.extend(
                        v.split(',')
                            .map(str::trim)
                            .filter(|s| !s.is_empty())
                            .map(String::from),
                    );
                    i += 2;
                    continue;
                }
                eprintln!("error: --high requires comma-separated high/secret flow names");
                return ExitCode::FAILURE;
            }
            "--volatile" => {
                if let Some(v) = args.get(i + 1) {
                    volatile.extend(
                        v.split(',')
                            .map(str::trim)
                            .filter(|s| !s.is_empty())
                            .map(String::from),
                    );
                    i += 2;
                    continue;
                }
                eprintln!("error: --volatile requires comma-separated volatile field names");
                return ExitCode::FAILURE;
            }
            "--other" => {
                if let Some(v) = args.get(i + 1) {
                    other_path = Some(v.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --other requires a second `.ilvm` file path");
                return ExitCode::FAILURE;
            }
            "--max-states" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                {
                    cfg.max_states = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --max-states requires an integer");
                return ExitCode::FAILURE;
            }
            "--format" => {
                if let Some(v) = args.get(i + 1) {
                    match v.as_str() {
                        "json" => json_output = true,
                        "text" => json_output = false,
                        other => {
                            eprintln!("error: unknown --format '{other}'");
                            return ExitCode::FAILURE;
                        }
                    }
                    i += 2;
                    continue;
                }
                eprintln!("error: --format requires 'text' or 'json'");
                return ExitCode::FAILURE;
            }
            other => {
                eprintln!("error: unknown hyper-check option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    let Some(mode_str) = mode else {
        eprintln!("error: --mode is required (non-interference | crash-transparency | equivalence)");
        return ExitCode::FAILURE;
    };
    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    let ir = match compile_source(&src) {
        Ok(m) => m,
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            return ExitCode::FAILURE;
        }
    };

    let report_res = match mode_str.as_str() {
        "non-interference" => check_non_interference(&ir, &obs, &high, &cfg),
        "crash-transparency" => check_crash_transparency(&ir, &obs, &volatile, &cfg),
        "equivalence" => {
            let Some(ref op) = other_path else {
                eprintln!("error: --mode equivalence requires --other <opt.ilvm>");
                return ExitCode::FAILURE;
            };
            let Ok(other_src) = read_src(op) else {
                return ExitCode::FAILURE;
            };
            let opt_ir = match compile_source(&other_src) {
                Ok(m) => m,
                Err(diags) => {
                    for d in diags {
                        eprintln!("{d}");
                    }
                    return ExitCode::FAILURE;
                }
            };
            check_refinement_equivalence(&ir, &opt_ir, &obs, &cfg)
        }
        other => {
            eprintln!("error: unknown hyper-check mode '{other}'");
            return ExitCode::FAILURE;
        }
    };

    let report = match report_res {
        Ok(r) => r,
        Err(d) => {
            eprintln!("{d}");
            return ExitCode::FAILURE;
        }
    };

    if json_output {
        print!("{}", format_hyper_report_json(&report));
        return if report.is_ok() {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        };
    }

    if let Some(cex) = report.violation {
        eprintln!("FAIL HYPER [{}] — {}", cex.kind, cex.description);
        eprintln!("  Left trace ({} steps):", cex.left_trace.len());
        for (idx, step) in cex.left_trace.iter().enumerate() {
            eprintln!("    L{idx}. {}  ==>  {}", step.event, step.state_summary);
        }
        eprintln!("  Right trace ({} steps):", cex.right_trace.len());
        for (idx, step) in cex.right_trace.iter().enumerate() {
            eprintln!("    R{idx}. {}  ==>  {}", step.event, step.state_summary);
        }
        return ExitCode::FAILURE;
    }

    println!(
        "OK hyper-check ({}): {} state-pairs, {} edges verified on `{}`.",
        report.mode, report.pairs_explored, report.edges_explored, ir.name
    );
    ExitCode::SUCCESS
}

#[allow(clippy::too_many_arguments)]
fn run_fsm_check_pair_mode(
    refs: &[(&str, &str)],
    type_a: &str,
    type_b: &str,
    scan_opts: ScanOptions,
    joint_invariants: &[String],
    strict_ag: bool,
    max_states: usize,
    json_output: bool,
) -> ExitCode {
    let fsm_a = match extract_fsm_from_sources_with_options(refs.to_vec(), type_a, scan_opts) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("error extracting '{type_a}': {e}");
            return ExitCode::FAILURE;
        }
    };
    let fsm_b = match extract_fsm_from_sources_with_options(refs.to_vec(), type_b, scan_opts) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("error extracting '{type_b}': {e}");
            return ExitCode::FAILURE;
        }
    };
    let ir_a = match compile_source(&fsm_a.ilvm_source) {
        Ok(m) => m,
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            return ExitCode::FAILURE;
        }
    };
    let ir_b = match compile_source(&fsm_b.ilvm_source) {
        Ok(m) => m,
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            return ExitCode::FAILURE;
        }
    };
    let links = auto_discover_pair_links(&ir_a, &ir_b);
    let mut cfg = CompositionConfig {
        max_states,
        links,
        strict_assume_guarantee: strict_ag,
        ..CompositionConfig::default()
    };
    for (idx, expr_src) in joint_invariants.iter().enumerate() {
        cfg.joint_invariants.push(JointInvariantSpec {
            id: format!("INV_PAIR_{}", idx + 1),
            description: format!("pair invariant: {expr_src}"),
            expr_src: expr_src.clone(),
        });
    }
    match check_composition(&ir_a, &ir_b, &cfg) {
        Ok(rep) => print_composition_result(&rep, json_output),
        Err(d) => {
            eprintln!("{d}");
            ExitCode::FAILURE
        }
    }
}

fn run_fsm_suggest_invariants_mode(
    refs: &[(&str, &str)],
    target_type: Option<&str>,
    scan_opts: ScanOptions,
    cli_invariants: &[String],
    lint_cfg: &GraphLintConfig,
    json_output: bool,
) -> ExitCode {
    let mut fsms = if let Some(tname) = target_type {
        match extract_fsm_from_sources_with_options(refs.to_vec(), tname, scan_opts) {
            Ok(f) => vec![f],
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::FAILURE;
            }
        }
    } else {
        extract_all_stateful_fsms_with_options(refs.to_vec(), scan_opts)
    };
    for fsm in &mut fsms {
        let _ = inject_cli_invariants(fsm, cli_invariants);
    }

    let gap_cfg = InvariantGapConfig {
        max_states: lint_cfg.max_states.min(8_000),
        max_concurrent_frames: lint_cfg.max_concurrent_frames,
        ..InvariantGapConfig::default()
    };

    let mut results = Vec::new();
    for fsm in &fsms {
        if let Ok(ir) = compile_source(&fsm.ilvm_source)
            && let Ok(mut gap) = analyze_invariant_gaps(&ir, &gap_cfg)
        {
            let comment_prefix = if fsm.file.ends_with(".py") { "#" } else { "//" };
            for c in &mut gap.candidates {
                let directive = if c.expr.contains("~>") {
                    "@ilvm-eventually"
                } else {
                    "@ilvm-invariant"
                };
                c.annotation_comment = format!("{comment_prefix} {directive}: {}", c.expr);
            }
            for r in &mut gap.adt_refactors {
                r.skeleton = format_adt_skeleton_for_ext(
                    r.kind,
                    &r.fields,
                    &r.reachable_variants,
                    &fsm.file,
                );
            }
            results.push((fsm.file.clone(), fsm.type_name.clone(), gap));
        }
    }

    if json_output {
        println!("[");
        for (idx, (file, tname, gap)) in results.iter().enumerate() {
            println!("  {{");
            println!("    \"file\": \"{}\",", json_escape_cli(file));
            println!("    \"type\": \"{}\",", json_escape_cli(tname));
            println!("    \"report\": {}", format_invariant_gap_json(gap).trim());
            println!("  }}{}", if idx + 1 < results.len() { "," } else { "" });
        }
        println!("]");
        return ExitCode::SUCCESS;
    }

    let mut any_gap = false;
    for (file, tname, gap) in &results {
        if gap.has_gap {
            any_gap = true;
            print_invariant_gap_text(gap, Some((file.as_str(), tname.as_str())));
        }
    }
    if !any_gap {
        println!(
            "OK: no invariant gaps detected across {} extracted stateful class(es).",
            results.len()
        );
    }
    ExitCode::SUCCESS
}

fn print_invariant_gap_text(
    gap: &ilvm_core::invariant_gap::InvariantGapReport,
    source_loc: Option<(&str, &str)>,
) {
    let header = match source_loc {
        Some((file, tname)) => format!("{tname} ({file})"),
        None => gap.module.clone(),
    };
    if !gap.has_gap {
        println!(
            "OK `{header}`: {} invariant(s) declared (happy={} / all={} states, mutation={:?}%).",
            gap.declared_invariants, gap.happy_states, gap.all_states, gap.mutation_score_pct
        );
        return;
    }
    println!(
        "INVARIANT_GAP `{header}` [{}] (declared={}, happy={} / all={} states):",
        gap.gap_reasons.join(", "),
        gap.declared_invariants,
        gap.happy_states,
        gap.all_states
    );
    let fields: Vec<String> = gap
        .available_fields
        .iter()
        .map(|(n, t)| format!("{n}: {t}"))
        .collect();
    println!("  fields: {}", fields.join(", "));
    for c in &gap.candidates {
        let tag = match c.kind {
            SuggestionKind::FaultBrokenCandidate => "FAULT_BROKEN (potential bug!)",
            SuggestionKind::LockCandidate => "LOCK_CANDIDATE",
        };
        println!("  - [{tag}] {}", c.annotation_comment);
        println!("      why: {}", c.rationale);
    }
    for r in &gap.adt_refactors {
        let tear_tag = if r.eliminates_fault_tear {
            " | ELIMINATES_FAULT_TEAR"
        } else {
            ""
        };
        println!(
            "  * [{} | {} -> {} states (-{} ghost){}] {{{}}}",
            r.kind.as_str(),
            r.cartesian_before,
            r.adt_states_after,
            r.ghost_states_eliminated,
            tear_tag,
            r.fields.join(", ")
        );
        println!("      refactor: {}", r.skeleton);
        println!("      why: {}", r.rationale);
    }
    println!("  -> {}", gap.agent_prompt_hint);
}
