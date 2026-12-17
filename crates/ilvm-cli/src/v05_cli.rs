//! v0.5 CLI Orchestration Module (`INV-ILVM-34..38`):
//! - Occam's Razor 6-Verb Unified Dispatchers (`check`, `diff`, `trace`, `extract`, `build`, `inspect`)
//! - Same-Language & Cross-Language `EquivLens` Parity + `--emit-parity-replay` + `--parity-manifest`
//! - Zero-PII Shadow `trace diff` + Outer-Loop Feature-Stratified A/B Clearance
//! - Compiled `.ilvm` Ledger + Liskov-Wing Behavioral Subtyping (`E_VACUOUS_CONTRACT_SCOPE`)
//! - Static Type-and-Effect Shadow Non-Interference (`--shadow-safe`)

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use ilvm_core::checker::CheckConfig;
use ilvm_core::consistency::{
    ConsistencyModel, check_consistency, format_consistency_report_json, format_cycle,
    parse_history_jsonl,
};
use ilvm_core::contract_diff::canonical_fingerprint;
use ilvm_core::hyper::{
    EquivLens, EquivalenceMode, HyperConfig, check_equivalence_with_lens,
    format_lens_equivalence_json,
};
use ilvm_core::ledger_ilvm::{
    ContractBindTarget, check_behavioral_subtyping, check_ledger_markdown_drift,
    format_ledger_json, is_ledger_ilvm_source, parse_and_validate_ledger, render_ledger_markdown,
    verify_architecture_layers, verify_compiled_ledger_paths,
};
use ilvm_core::middleware::{
    MiddlewareAdapter, MiddlewareEnvSpec, MiddlewarePortLang, MiddlewarePreset,
    emit_middleware_adapter_skeleton, emit_middleware_port_for_lang, emit_middleware_preset_ilvm,
    format_assumption_grounding_json, ground_middleware_assumption,
};
use ilvm_core::mutate::mutate_module;
use ilvm_core::trace_diff::{
    ShadowDiffConfig, compare_ab_shadow_clearance, diff_shadow_traces,
    export_shadow_work_orders_jsonl, format_ab_clearance_json, format_shadow_diff_json,
};
use ilvm_core::validate::check_shadow_safety;
use ilvm_core::{check_source, compile_source};
use ilvm_scan::extract::{
    ExtractedFsm, extract_all_stateful_fsms_with_options, extract_fsm_from_sources_with_options,
};
use ilvm_scan::model::ScanOptions;
use ilvm_scan::parity_replay::{ParityReplayOptions, emit_parity_replay_harnesses};
use ilvm_scan::subtype::{ScopeMatcher, find_types_matching_scope};

use crate::cmd::{
    compile_file_with_imports, compile_file_with_imports_raw, eprint_rendered_diagnostics,
};
use crate::{
    cmd_build, cmd_check, cmd_cluster_check, cmd_compose, cmd_diff, cmd_fsm_check, cmd_fsm_extract,
    cmd_fsm_scan, cmd_grammar, cmd_hyper_check, cmd_inspect, cmd_ledger_check, cmd_mutate,
    cmd_test_harness, cmd_trace_check, cmd_trace_coverage, cmd_trace_ingest, cmd_trace_mine,
    cmd_traces, cmd_validate, load_workspace_sources, read_src,
};

// ---------------------------------------------------------------------------
// 1. Unified 6-Verb Entry Points (Occam's Razor `INV-ILVM-38`)
// ---------------------------------------------------------------------------

pub(crate) fn cmd_unified_check(args: &[String]) -> ExitCode {
    let Some(target) = args.first() else {
        eprintln!(
            "usage: ilvm check <file.ilvm|ledger.ilvm|invariants.md|src_path> [options]\n\
             options:\n\
               --static                 Fast static-only validation (<1ms, replaces `validate`)\n\
               --mutate [--min-score N] Anti-vacuity spec mutation test (replaces `mutate`)\n\
               --shadow-safe            Static type-and-effect shadow non-interference check\n\
               --check-hidden           2-Safety non-interference check for `hidden` fields & `reveals(...)`\n\
               --hyper <mode>           Hyperproperties (`non-interference|hidden-non-interference|crash-transparency|equivalence`)\n\
               --compose <b.ilvm>       Assume-Guarantee composition with peer module\n\
               --env <layers>           Compose user app with adversarial middleware (storage:rc|si|ser|eventual|linearizable,cache:lookaside|lookaside-fenced,queue:at_least_once|at_least_once_idempotent|partition_fifo)\n\
               --fast | --purity-check  Tier 1 structural AST/CFG radar / pure-core gate\n\
               --root <dir>             Workspace root for compiled ledger / Liskov-Wing subtyping"
        );
        return ExitCode::FAILURE;
    };

    if target == "--middleware" {
        return cmd_check_middleware_preset(&args[1..]);
    }

    if target.ends_with(".md") {
        return cmd_ledger_check(args);
    }

    if target.ends_with(".ilvm") {
        let Ok(src) = read_src(target) else {
            return ExitCode::FAILURE;
        };
        if is_ledger_ilvm_source(&src) {
            return cmd_check_compiled_ledger(args);
        }
        if args.iter().any(|a| a == "--smt") {
            return crate::cmd_smt(args);
        }
        if args.iter().any(|a| a == "--static") {
            return cmd_validate(std::slice::from_ref(target));
        }
        if args.iter().any(|a| a == "--mutate") {
            let mut forwarded = vec![target.clone()];
            let mut i = 1;
            while i < args.len() {
                if args[i] == "--mutate" {
                    i += 1;
                    continue;
                }
                forwarded.push(args[i].clone());
                i += 1;
            }
            return cmd_mutate(&forwarded);
        }
        if args.iter().any(|a| a == "--shadow-safe") {
            return cmd_check_shadow_safety(args);
        }
        if args.iter().any(|a| a == "--check-hidden") {
            let mut forwarded = vec![
                target.clone(),
                "--mode".to_string(),
                "hidden-non-interference".to_string(),
            ];
            for arg in &args[1..] {
                if arg == "--check-hidden" {
                    continue;
                }
                forwarded.push(arg.clone());
            }
            return cmd_hyper_check(&forwarded);
        }
        if let Some(pos) = args.iter().position(|a| a == "--hyper") {
            let mut forwarded = vec![target.clone()];
            let mut i = 1;
            while i < args.len() {
                if i == pos {
                    forwarded.push("--mode".to_string());
                    if let Some(m) = args.get(i + 1) {
                        forwarded.push(m.clone());
                        i += 2;
                    } else {
                        i += 1;
                    }
                    continue;
                }
                forwarded.push(args[i].clone());
                i += 1;
            }
            return cmd_hyper_check(&forwarded);
        }
        if let Some(pos) = args.iter().position(|a| a == "--compose") {
            let Some(peer) = args.get(pos + 1) else {
                eprintln!("error: --compose requires <peer.ilvm>");
                return ExitCode::FAILURE;
            };
            let mut forwarded = vec![target.clone(), peer.clone()];
            let mut i = 1;
            while i < args.len() {
                if i == pos {
                    i += 2;
                    continue;
                }
                forwarded.push(args[i].clone());
                i += 1;
            }
            return cmd_compose(&forwarded);
        }
        let has_cluster = src.lines().any(|l| l.trim_start().starts_with("cluster "));
        let force_single = args.iter().any(|a| a == "--single-node");
        if has_cluster && !force_single {
            return cmd_cluster_check(args);
        }
        return cmd_check(args);
    }

    // Source file or directory -> auto-dispatch Tier 1 (`--fast`/`--purity-check`) vs Tier 2 (`fsm-check`)
    let use_scan = args.iter().any(|a| {
        matches!(
            a.as_str(),
            "--fast" | "--purity-check" | "--purity" | "--scaffold"
        )
    });
    if use_scan {
        let mut forwarded = vec![target.clone()];
        let mut has_ast = false;
        let mut i = 1;
        while i < args.len() {
            match args[i].as_str() {
                "--fast" => {
                    if !has_ast {
                        forwarded.push("--ast".to_string());
                        has_ast = true;
                    }
                }
                "--ast" => {
                    has_ast = true;
                    forwarded.push("--ast".to_string());
                }
                "--purity" => forwarded.push("--purity-check".to_string()),
                other => forwarded.push(other.to_string()),
            }
            i += 1;
        }
        if !has_ast && !forwarded.iter().any(|a| a == "--purity-check") {
            forwarded.push("--ast".to_string());
        }
        return cmd_fsm_scan(&forwarded);
    }

    cmd_fsm_check(args)
}

pub(crate) fn cmd_unified_diff(args: &[String]) -> ExitCode {
    if args.is_empty() {
        eprintln!(
            "usage:\n\
               ilvm diff <v1.ilvm> <v2.ilvm> [--bidirectional]                      # Rolling upgrade / rollback lens\n\
               ilvm diff <left> <right> --mode bisim|refine [--left-type A] [--right-type B] [--map l=r] [--proj f=expr] [--emit-parity-replay <dir>]\n\
               ilvm diff [<path>] --base <git-ref|path> [--type T] [--ledger <ledger.ilvm>] [--format text|json|seam|sarif]\n\
               ilvm diff [<path>] --sync <contract.ilvm> [--type T] [--update-sync]\n\
               ilvm diff --parity-manifest <manifest.txt> [--base <git-ref>]"
        );
        return ExitCode::FAILURE;
    }

    if args.iter().any(|a| a == "--parity-manifest") {
        return cmd_parity_manifest(args);
    }

    // Route `--base` / `--diff-base` or `--sync` to tamper-resistant `fsm-check` diff engine
    if args
        .iter()
        .any(|a| matches!(a.as_str(), "--base" | "--diff-base" | "--sync"))
    {
        let mut forwarded: Vec<String> = Vec::with_capacity(args.len() + 1);
        if args.first().is_some_and(|a| a.starts_with('-')) {
            forwarded.push(".".to_string());
        }
        forwarded.extend(args.iter().map(|a| {
            if a == "--base" {
                "--diff-base".to_string()
            } else {
                a.clone()
            }
        }));
        return cmd_fsm_check(&forwarded);
    }

    // Two positional arguments: `.ilvm` vs `.ilvm` upgrade vs relational parity
    let positional: Vec<&String> = args.iter().take_while(|a| !a.starts_with('-')).collect();
    if positional.len() >= 2 {
        let left = positional[0];
        let right = positional[1];
        let explicit_parity = args.iter().any(|a| {
            matches!(
                a.as_str(),
                "--mode"
                    | "--map"
                    | "--flow-map"
                    | "--variant-map"
                    | "--proj"
                    | "--left-type"
                    | "--right-type"
                    | "--stutter"
                    | "--no-stutter"
                    | "--emit-parity-replay"
            )
        });
        if left.ends_with(".ilvm") && right.ends_with(".ilvm") && !explicit_parity {
            return cmd_diff(args);
        }
        return cmd_parity_diff(args);
    }

    cmd_diff(args)
}

pub(crate) fn cmd_unified_trace(args: &[String]) -> ExitCode {
    let Some(sub) = args.first() else {
        eprintln!(
            "usage:\n\
               ilvm trace check <spec.ilvm> <actual.jsonl>\n\
               ilvm trace cov   <spec.ilvm> <trace1.jsonl> [...] [--min-checkpoint-pct N] [--min-outcome-pct N]\n\
               ilvm trace mine  <trace1.jsonl> [...] [--spec <s.ilvm>] [--out-graph <g.mmd>] [--emit-ilvm <f.ilvm>]\n\
               ilvm trace diff  <old.jsonl> <new.jsonl> [--spec <s.ilvm>] [--ledger <l.ilvm>] [--baseline-old <bo> --baseline-new <bn>] [--export-cex <dir>] [--format text|json]\n\
               ilvm trace export <spec.ilvm> [--out <file.json>]"
        );
        return ExitCode::FAILURE;
    };
    match sub.as_str() {
        "check" => cmd_trace_check(&args[1..]),
        "cov" | "coverage" => cmd_trace_coverage(&args[1..]),
        "mine" => cmd_trace_mine(&args[1..]),
        "diff" => cmd_trace_diff(&args[1..]),
        "ingest" => cmd_trace_ingest(&args[1..]),
        "consistency" | "check-consistency" => cmd_trace_consistency(&args[1..]),
        "export" => cmd_traces(&args[1..]),
        other => {
            eprintln!(
                "error: unknown `ilvm trace` subcommand '{other}' (expected check | cov | mine | diff | ingest | consistency | export)"
            );
            ExitCode::FAILURE
        }
    }
}

pub(crate) fn cmd_unified_extract(args: &[String]) -> ExitCode {
    let Some(target) = args.first() else {
        eprintln!(
            "usage: ilvm extract <file_or_dir|trace.jsonl> [--type <Type>] [--scaffold <Type>] [--out <file.ilvm>]"
        );
        return ExitCode::FAILURE;
    };
    if target.ends_with(".jsonl") {
        let mut forwarded = Vec::new();
        let mut i = 0;
        while i < args.len() {
            if args[i] == "--out" {
                forwarded.push("--emit-ilvm".to_string());
                if let Some(v) = args.get(i + 1) {
                    forwarded.push(v.clone());
                    i += 2;
                } else {
                    i += 1;
                }
                continue;
            }
            forwarded.push(args[i].clone());
            i += 1;
        }
        return cmd_trace_mine(&forwarded);
    }
    if args.iter().any(|a| a == "--scaffold") {
        let mut forwarded = vec![target.clone(), "--ast".to_string()];
        forwarded.extend_from_slice(&args[1..]);
        return cmd_fsm_scan(&forwarded);
    }
    cmd_fsm_extract(args)
}

pub(crate) fn cmd_unified_build(args: &[String]) -> ExitCode {
    let Some(target) = args.first() else {
        return cmd_build(args);
    };

    // Compiled ledger -> read-only Markdown view rendering (`ilvm build spec/ledger.ilvm --emit markdown`)
    if target.ends_with(".ilvm")
        && let Ok(src) = fs::read_to_string(target)
        && is_ledger_ilvm_source(&src)
    {
        return cmd_build_ledger_markdown(target, &src, &args[1..]);
    }

    // Check for unified `--emit traces` or `--emit harness` shortcuts
    if let Some(pos) = args.iter().position(|a| a == "--emit")
        && let Some(val) = args.get(pos + 1)
    {
        if val == "traces" {
            let mut forwarded = vec![target.clone()];
            let mut i = 1;
            while i < args.len() {
                if i == pos {
                    i += 2;
                    continue;
                }
                forwarded.push(args[i].clone());
                i += 1;
            }
            return cmd_traces(&forwarded);
        }
        if val == "middleware-port" {
            let out_dir = args
                .iter()
                .position(|a| a == "--out")
                .and_then(|p| args.get(p + 1))
                .map(PathBuf::from)
                .unwrap_or_else(|| PathBuf::from("."));
            let mut langs: Vec<MiddlewarePortLang> = Vec::new();
            if let Some(lp) = args.iter().position(|a| a == "--lang") {
                let Some(lv) = args.get(lp + 1) else {
                    eprintln!("error: --lang requires comma-separated languages (rust,ts,go,java)");
                    return ExitCode::FAILURE;
                };
                for part in lv.split(',') {
                    let p = part.trim();
                    if p.is_empty() {
                        continue;
                    }
                    match MiddlewarePortLang::parse(p) {
                        Some(l) => {
                            if !langs.contains(&l) {
                                langs.push(l);
                            }
                        }
                        None => {
                            eprintln!(
                                "error: unknown --lang '{p}' (expected rust, ts, go, or java)"
                            );
                            return ExitCode::FAILURE;
                        }
                    }
                }
            }
            if langs.is_empty() {
                langs.push(MiddlewarePortLang::Rust);
            }
            let mut adapters: Vec<MiddlewareAdapter> = Vec::new();
            if let Some(ap) = args.iter().position(|a| a == "--adapter") {
                let Some(av) = args.get(ap + 1) else {
                    eprintln!(
                        "error: --adapter requires comma-separated adapters (postgres,redis,kafka,etcd)"
                    );
                    return ExitCode::FAILURE;
                };
                for part in av.split(',') {
                    let p = part.trim();
                    if p.is_empty() {
                        continue;
                    }
                    match MiddlewareAdapter::parse(p) {
                        Some(ad) => {
                            if !adapters.contains(&ad) {
                                adapters.push(ad);
                            }
                        }
                        None => {
                            eprintln!(
                                "error: unknown --adapter '{p}' (expected postgres, redis, kafka, or etcd)"
                            );
                            return ExitCode::FAILURE;
                        }
                    }
                }
            }
            if let Err(e) = fs::create_dir_all(&out_dir) {
                eprintln!("error: cannot create '{}': {e}", out_dir.display());
                return ExitCode::FAILURE;
            }
            for lang in &langs {
                let dest = out_dir.join(lang.filename());
                if let Err(e) = fs::write(&dest, emit_middleware_port_for_lang(*lang)) {
                    eprintln!("error: cannot write '{}': {e}", dest.display());
                    return ExitCode::FAILURE;
                }
                println!(
                    "OK emitted consistency-typed middleware ports & conformance TCK ({}) -> {}",
                    lang.as_str(),
                    dest.display()
                );
                for ad in &adapters {
                    let ad_dest = out_dir.join(ad.filename(*lang));
                    if let Err(e) =
                        fs::write(&ad_dest, emit_middleware_adapter_skeleton(*ad, *lang))
                    {
                        eprintln!("error: cannot write '{}': {e}", ad_dest.display());
                        return ExitCode::FAILURE;
                    }
                    println!(
                        "OK emitted thin middleware adapter skeleton ({}/{}) -> {}",
                        ad.as_str(),
                        lang.as_str(),
                        ad_dest.display()
                    );
                }
            }
            return ExitCode::SUCCESS;
        }
        if val == "harness" {
            let mut forwarded = vec![target.clone()];
            let mut i = 1;
            while i < args.len() {
                if i == pos {
                    i += 2;
                    continue;
                }
                forwarded.push(args[i].clone());
                i += 1;
            }
            return cmd_test_harness(&forwarded);
        }
        // Composite `--emit` lists containing `harness` and/or `traces` alongside standard codegen targets
        // (e.g. `ilvm build spec.ilvm --layout fvdd --emit rust,harness --out dir`).
        if val.contains(',') {
            let parts: Vec<&str> = val
                .split(',')
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .collect();
            let wants_harness = parts.contains(&"harness");
            let wants_traces = parts.contains(&"traces");
            if wants_harness || wants_traces {
                let codegen_parts: Vec<&str> = parts
                    .iter()
                    .copied()
                    .filter(|p| *p != "harness" && *p != "traces")
                    .collect();
                if !codegen_parts.is_empty() {
                    let mut build_args = args.to_vec();
                    build_args[pos + 1] = codegen_parts.join(",");
                    // Filter out harness-only flags (`--run`, `--lang`) when invoking `cmd_build`.
                    let mut cleaned = Vec::with_capacity(build_args.len());
                    let mut idx = 0;
                    while idx < build_args.len() {
                        if build_args[idx] == "--run" {
                            idx += 1;
                            continue;
                        }
                        if build_args[idx] == "--lang" {
                            idx += 2;
                            continue;
                        }
                        cleaned.push(build_args[idx].clone());
                        idx += 1;
                    }
                    let rc = cmd_build(&cleaned);
                    if rc != ExitCode::SUCCESS {
                        return rc;
                    }
                }
                if wants_traces {
                    let mut t_args = vec![target.clone()];
                    if let Some(op) = args.iter().position(|a| a == "--out")
                        && let Some(dir) = args.get(op + 1)
                    {
                        let stem = Path::new(target)
                            .file_stem()
                            .and_then(|s| s.to_str())
                            .unwrap_or("module");
                        let dest = PathBuf::from(dir).join(format!("{stem}_traces.json"));
                        t_args.push("--out".to_string());
                        t_args.push(dest.to_string_lossy().to_string());
                    }
                    let rc = cmd_traces(&t_args);
                    if rc != ExitCode::SUCCESS {
                        return rc;
                    }
                }
                if wants_harness {
                    let mut h_args = vec![target.clone()];
                    if let Some(op) = args.iter().position(|a| a == "--out")
                        && let Some(dir) = args.get(op + 1)
                    {
                        h_args.push("--out".to_string());
                        h_args.push(dir.clone());
                    }
                    if let Some(lp) = args.iter().position(|a| a == "--lang")
                        && let Some(lv) = args.get(lp + 1)
                    {
                        h_args.push("--lang".to_string());
                        h_args.push(lv.clone());
                    }
                    if args.iter().any(|a| a == "--run") {
                        h_args.push("--run".to_string());
                    }
                    let rc = cmd_test_harness(&h_args);
                    if rc != ExitCode::SUCCESS {
                        return rc;
                    }
                }
                return ExitCode::SUCCESS;
            }
        }
    }

    cmd_build(args)
}

pub(crate) fn cmd_unified_inspect(args: &[String]) -> ExitCode {
    if args.first().map(String::as_str) == Some("--lsp")
        || args.first().map(String::as_str) == Some("lsp")
    {
        return crate::lsp::cmd_lsp(&args[1..]);
    }
    if args.first().map(String::as_str) == Some("--grammar")
        || args.first().map(String::as_str) == Some("grammar")
    {
        return cmd_grammar();
    }
    if let Some(path) = args.first()
        && path.ends_with(".ilvm")
        && let Ok(src) = fs::read_to_string(path)
        && is_ledger_ilvm_source(&src)
    {
        match parse_and_validate_ledger(&src, &[]) {
            Ok(ledger) => {
                println!(
                    "ledger {} v{} ({} obligations, {} audited exemptions)",
                    ledger.name,
                    ledger.version,
                    ledger.obligations.len(),
                    ledger.exemptions.len()
                );
                for ob in &ledger.obligations {
                    println!("  - {} [{}]: {}", ob.id, ob.category, ob.description);
                }
                for ex in &ledger.exemptions {
                    println!(
                        "  - exempt {} (owner: {}): {}",
                        ex.fingerprint, ex.owner, ex.reason
                    );
                }
                return ExitCode::SUCCESS;
            }
            Err(diags) => {
                eprint_rendered_diagnostics(&diags, Some(&src), Some(path), &BTreeMap::new());
                return ExitCode::FAILURE;
            }
        }
    }
    cmd_inspect(args)
}

// ---------------------------------------------------------------------------
// 2. Static Shadow Side-Effect Safety (`--shadow-safe`, `INV-ILVM-36`)
// ---------------------------------------------------------------------------

fn cmd_check_shadow_safety(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!(
            "usage: ilvm check <file.ilvm> --shadow-safe [--shadow-flow <f>] [--allow-cap <Cap>]"
        );
        return ExitCode::FAILURE;
    };
    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    let mut shadow_flows = Vec::new();
    let mut allowed_caps = Vec::new();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--shadow-flow" => {
                if let Some(v) = args.get(i + 1) {
                    for s in v.split(',') {
                        let t = s.trim();
                        if !t.is_empty() {
                            shadow_flows.push(t.to_string());
                        }
                    }
                    i += 2;
                    continue;
                }
            }
            "--allow-cap" => {
                if let Some(v) = args.get(i + 1) {
                    for s in v.split(',') {
                        let t = s.trim();
                        if !t.is_empty() {
                            allowed_caps.push(t.to_string());
                        }
                    }
                    i += 2;
                    continue;
                }
            }
            _ => {}
        }
        i += 1;
    }

    let Ok((ir, _sources)) = compile_file_with_imports(path, &src) else {
        return ExitCode::FAILURE;
    };

    let errors = check_shadow_safety(&ir, &shadow_flows, &allowed_caps);
    if errors.is_empty() {
        println!(
            "OK shadow-safe: module `{}` v{} emits 0 unauthorized mutating side effects on shadow paths.",
            ir.name, ir.version
        );
        ExitCode::SUCCESS
    } else {
        eprintln!(
            "FAIL shadow-safe: module `{}` has {} violation(s):",
            ir.name,
            errors.len()
        );
        for d in errors {
            eprintln!("  - {d}");
        }
        ExitCode::FAILURE
    }
}

// ---------------------------------------------------------------------------
// 3. Same-Language & Cross-Language `EquivLens` Parity (`INV-ILVM-35`)
// ---------------------------------------------------------------------------

fn split_path_and_type(spec: &str) -> (&str, Option<&str>) {
    // Support `path/to/file.rs:TypeName` shorthand (ignoring Windows drive letters `C:\...`)
    if let Some(idx) = spec.rfind(':')
        && idx > 1
    {
        let right = &spec[idx + 1..];
        if !right.contains('/') && !right.contains('\\') && !right.is_empty() {
            return (&spec[..idx], Some(right));
        }
    }
    (spec, None)
}

fn load_side_ir_and_fsm(
    raw_spec: &str,
    explicit_type: Option<&str>,
) -> Result<(ilvm_core::ir::IrModule, Option<ExtractedFsm>, String), String> {
    let (path, inline_type) = split_path_and_type(raw_spec);
    let wanted_type = explicit_type.or(inline_type);

    if path.ends_with(".ilvm") {
        let src = fs::read_to_string(path).map_err(|e| format!("failed to read '{path}': {e}"))?;
        let (ir, _) = compile_file_with_imports_raw(path, &src).map_err(|(diags, _)| {
            diags
                .iter()
                .map(|d| d.to_string())
                .collect::<Vec<_>>()
                .join("; ")
        })?;
        return Ok((ir, None, path.to_string()));
    }

    let loaded = load_workspace_sources(path).map_err(|_| format!("failed to load '{path}'"))?;
    let refs: Vec<(&str, &str)> = loaded
        .iter()
        .map(|(p, c)| (p.as_str(), c.as_str()))
        .collect();
    let fsm = if let Some(tname) = wanted_type {
        extract_fsm_from_sources_with_options(refs, tname, ScanOptions::default())?
    } else {
        let mut all = extract_all_stateful_fsms_with_options(refs, ScanOptions::default());
        if all.is_empty() {
            return Err(format!(
                "no stateful struct/class extracted from '{path}'; specify --left-type / --right-type"
            ));
        }
        all.remove(0)
    };
    let ir = compile_source(&fsm.ilvm_source).map_err(|diags| {
        diags
            .iter()
            .map(|d| d.to_string())
            .collect::<Vec<_>>()
            .join("; ")
    })?;
    let abs_path = fs::canonicalize(path)
        .unwrap_or_else(|_| PathBuf::from(path))
        .to_string_lossy()
        .to_string();
    Ok((ir, Some(fsm), abs_path))
}

fn parse_kv_pairs(raw: &str, target: &mut BTreeMap<String, String>) -> Result<(), String> {
    for part in raw.split(',') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            continue;
        }
        let Some((k, v)) = trimmed.split_once('=') else {
            return Err(format!(
                "invalid mapping '{trimmed}' (expected `left=right`)"
            ));
        };
        target.insert(k.trim().to_string(), v.trim().to_string());
    }
    Ok(())
}

pub(crate) fn cmd_parity_diff(args: &[String]) -> ExitCode {
    if args.len() < 2 {
        eprintln!(
            "usage: ilvm diff <left[:Type]> <right[:Type]> [--mode bisim|refine] [--left-type A] [--right-type B] [--map l=r,...] [--flow-map lf=rf,...] [--variant-map lv=rv,...] [--proj left_field=right_expr] [--stutter|--no-stutter] [--emit-parity-replay <dir>] [--replay-seed N] [--format text|json]"
        );
        return ExitCode::FAILURE;
    }

    let left_arg = &args[0];
    let right_arg = &args[1];
    let mut left_type: Option<String> = None;
    let mut right_type: Option<String> = None;
    let mut lens = EquivLens::default();
    let mut hcfg = HyperConfig::default();
    let mut emit_replay_dir: Option<PathBuf> = None;
    let mut replay_seed: u64 = 0x517c_c1b7_2722_0a95;
    let mut json_output = false;

    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--left-type" => {
                let Some(v) = args.get(i + 1) else {
                    eprintln!("error: --left-type requires a type name");
                    return ExitCode::FAILURE;
                };
                left_type = Some(v.clone());
                i += 2;
            }
            "--right-type" => {
                let Some(v) = args.get(i + 1) else {
                    eprintln!("error: --right-type requires a type name");
                    return ExitCode::FAILURE;
                };
                right_type = Some(v.clone());
                i += 2;
            }
            "--mode" => {
                let Some(v) = args.get(i + 1) else {
                    eprintln!("error: --mode requires bisim | refine");
                    return ExitCode::FAILURE;
                };
                match EquivalenceMode::parse(v) {
                    Some(m) => lens.mode = m,
                    None => {
                        eprintln!("error: unknown --mode '{v}' (expected bisim | refine)");
                        return ExitCode::FAILURE;
                    }
                }
                i += 2;
            }
            "--map" => {
                let Some(v) = args.get(i + 1) else {
                    eprintln!("error: --map requires left=right[,...]");
                    return ExitCode::FAILURE;
                };
                if let Err(e) = parse_kv_pairs(v, &mut lens.field_map) {
                    eprintln!("error: {e}");
                    return ExitCode::FAILURE;
                }
                i += 2;
            }
            "--flow-map" => {
                let Some(v) = args.get(i + 1) else {
                    eprintln!("error: --flow-map requires left_flow=right_flow[,...]");
                    return ExitCode::FAILURE;
                };
                if let Err(e) = parse_kv_pairs(v, &mut lens.flow_map) {
                    eprintln!("error: {e}");
                    return ExitCode::FAILURE;
                }
                i += 2;
            }
            "--variant-map" => {
                let Some(v) = args.get(i + 1) else {
                    eprintln!("error: --variant-map requires LeftVar=RightVar[,...]");
                    return ExitCode::FAILURE;
                };
                if let Err(e) = parse_kv_pairs(v, &mut lens.variant_map) {
                    eprintln!("error: {e}");
                    return ExitCode::FAILURE;
                }
                i += 2;
            }
            "--proj" => {
                let Some(v) = args.get(i + 1) else {
                    eprintln!("error: --proj requires `left_field=right_expr`");
                    return ExitCode::FAILURE;
                };
                let Some((lf, expr)) = v.split_once('=') else {
                    eprintln!("error: --proj expects `left_field=right_expr`, got '{v}'");
                    return ExitCode::FAILURE;
                };
                lens.right_projections
                    .insert(lf.trim().to_string(), expr.trim().to_string());
                i += 2;
            }
            "--stutter" => {
                lens.stutter_invariant = true;
                i += 1;
            }
            "--no-stutter" => {
                lens.stutter_invariant = false;
                i += 1;
            }
            "--max-states" => {
                if let Some(v) = args.get(i + 1).and_then(|s| s.parse::<usize>().ok()) {
                    hcfg.max_states = v;
                    i += 2;
                } else {
                    eprintln!("error: --max-states requires a positive integer");
                    return ExitCode::FAILURE;
                }
            }
            "--emit-parity-replay" => {
                let Some(v) = args.get(i + 1) else {
                    eprintln!("error: --emit-parity-replay requires an output directory");
                    return ExitCode::FAILURE;
                };
                emit_replay_dir = Some(PathBuf::from(v));
                i += 2;
            }
            "--replay-seed" => {
                if let Some(v) = args.get(i + 1).and_then(|s| s.parse::<u64>().ok()) {
                    replay_seed = v;
                    i += 2;
                } else {
                    eprintln!("error: --replay-seed requires a u64");
                    return ExitCode::FAILURE;
                }
            }
            "--format" => {
                if let Some(v) = args.get(i + 1) {
                    json_output = v == "json";
                    i += 2;
                } else {
                    i += 1;
                }
            }
            other => {
                eprintln!("error: unknown `ilvm diff` parity option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    let (left_ir, left_fsm, left_abs) = match load_side_ir_and_fsm(left_arg, left_type.as_deref()) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: left target '{left_arg}': {e}");
            return ExitCode::FAILURE;
        }
    };
    let (right_ir, right_fsm, right_abs) =
        match load_side_ir_and_fsm(right_arg, right_type.as_deref()) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("error: right target '{right_arg}': {e}");
                return ExitCode::FAILURE;
            }
        };

    if let Some(dir) = &emit_replay_dir {
        if let (Some(lf), Some(rf)) = (&left_fsm, &right_fsm) {
            if let Err(e) = fs::create_dir_all(dir) {
                eprintln!("error: failed to create '{}': {e}", dir.display());
                return ExitCode::FAILURE;
            }
            let opts = ParityReplayOptions {
                left_source_path: left_abs,
                right_source_path: right_abs,
                field_map: lens.field_map.clone(),
                flow_map: lens.flow_map.clone(),
                seed: replay_seed,
                ..ParityReplayOptions::default()
            };
            let emitted = emit_parity_replay_harnesses(lf, rf, &opts);
            for h in &emitted {
                let dest = dir.join(&h.file_name);
                if let Err(e) = fs::write(&dest, &h.content) {
                    eprintln!("error: failed to write '{}': {e}", dest.display());
                    return ExitCode::FAILURE;
                }
                if !json_output {
                    println!("emitted parity replay harness: {}", dest.display());
                }
            }
        } else {
            eprintln!(
                "error: --emit-parity-replay requires two concrete source code targets (not .ilvm)"
            );
            return ExitCode::FAILURE;
        }
    }

    match check_equivalence_with_lens(&left_ir, &right_ir, &lens, &hcfg) {
        Err(d) => {
            eprintln!("{d}");
            ExitCode::FAILURE
        }
        Ok(rep) => {
            if json_output {
                println!("{}", format_lens_equivalence_json(&rep));
            } else if rep.is_ok() {
                println!(
                    "OK parity ({}, stutter={}): `{}` <-> `{}` verified ({} pairs, {} edges, obs=[{}]).",
                    rep.equiv_mode.as_str(),
                    rep.stutter_invariant,
                    left_ir.name,
                    right_ir.name,
                    rep.hyper.pairs_explored,
                    rep.hyper.edges_explored,
                    rep.observable_keys.join(", ")
                );
                if !rep.eliminated_fault_states.is_empty() {
                    println!(
                        "   eliminated {} fault/ghost state(s) in `{}`:",
                        rep.eliminated_fault_states.len(),
                        right_ir.name
                    );
                    for s in &rep.eliminated_fault_states {
                        println!("     - {{{s}}}");
                    }
                }
            } else if let Some(cex) = &rep.hyper.violation {
                let fp = canonical_fingerprint(
                    &format!("{}<->{}", left_ir.name, right_ir.name),
                    &cex.kind,
                    "parity",
                );
                eprintln!(
                    "FAIL parity ({}, {}) [{}]: {}",
                    rep.equiv_mode.as_str(),
                    cex.kind,
                    fp,
                    cex.description
                );
                eprintln!("  left trace ({} steps):", cex.left_trace.len());
                for (idx, step) in cex.left_trace.iter().enumerate() {
                    eprintln!("    {idx}. {} => {}", step.event, step.state_summary);
                }
                eprintln!("  right trace ({} steps):", cex.right_trace.len());
                for (idx, step) in cex.right_trace.iter().enumerate() {
                    eprintln!("    {idx}. {} => {}", step.event, step.state_summary);
                }
            }
            if rep.is_ok() {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
    }
}

/// Moving-Target Dual-Change CI Gate (`--parity-manifest <file>`):
/// Each non-comment line declares: `<left[:Type]> <-> <right[:Type]> [bisim|refine]`
fn cmd_parity_manifest(args: &[String]) -> ExitCode {
    let mut manifest_path: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--parity-manifest"
            && let Some(v) = args.get(i + 1)
        {
            manifest_path = Some(v.clone());
            i += 2;
            continue;
        }
        i += 1;
    }
    let Some(mpath) = manifest_path else {
        eprintln!("error: --parity-manifest requires a file path");
        return ExitCode::FAILURE;
    };
    let Ok(content) = read_src(&mpath) else {
        return ExitCode::FAILURE;
    };
    let base_dir = Path::new(&mpath).parent().unwrap_or_else(|| Path::new("."));
    let mut checked = 0usize;
    let mut failed = 0usize;

    for (idx, raw) in content.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') || line.starts_with("//") {
            continue;
        }
        let Some((lhs_raw, rhs_rest)) = line.split_once("<->") else {
            eprintln!(
                "error: {mpath}:{}: expected `<left[:Type]> <-> <right[:Type]> [bisim|refine]`",
                idx + 1
            );
            return ExitCode::FAILURE;
        };
        let lhs = lhs_raw.trim();
        let mut rhs_tokens = rhs_rest.split_whitespace();
        let Some(rhs) = rhs_tokens.next() else {
            eprintln!(
                "error: {mpath}:{}: missing right target after `<->`",
                idx + 1
            );
            return ExitCode::FAILURE;
        };
        let mode = rhs_tokens.next().unwrap_or("bisim");

        let resolve = |spec: &str| -> String {
            let (p, t) = split_path_and_type(spec);
            let joined = if Path::new(p).is_absolute() {
                PathBuf::from(p)
            } else {
                base_dir.join(p)
            };
            match t {
                Some(tn) => format!("{}:{tn}", joined.display()),
                None => joined.display().to_string(),
            }
        };

        checked += 1;
        let pair_args = vec![
            resolve(lhs),
            resolve(rhs),
            "--mode".to_string(),
            mode.to_string(),
        ];
        if cmd_parity_diff(&pair_args) != ExitCode::SUCCESS {
            failed += 1;
        }
    }

    if checked == 0 {
        eprintln!("error: parity manifest '{mpath}' contained 0 pairs");
        return ExitCode::FAILURE;
    }
    if failed == 0 {
        println!("OK parity-manifest: all {checked} moving-target twin pair(s) verified.");
        ExitCode::SUCCESS
    } else {
        eprintln!("FAIL parity-manifest: {failed}/{checked} pair(s) diverged.");
        ExitCode::FAILURE
    }
}

// ---------------------------------------------------------------------------
// 4. Zero-PII Shadow `ilvm trace diff` + Outer-Loop A/B Clearance (`INV-ILVM-36`)
// ---------------------------------------------------------------------------

pub(crate) fn cmd_trace_diff(args: &[String]) -> ExitCode {
    if args.len() < 2 {
        eprintln!(
            "usage: ilvm trace diff <old.jsonl> <new.jsonl> [--spec <spec.ilvm>] [--ledger <ledger.ilvm>] [--secret-fields f1,f2] [--baseline-old <bo.jsonl> --baseline-new <bn.jsonl>] [--export-cex <dir>] [--format text|json]"
        );
        return ExitCode::FAILURE;
    }
    let old_path = &args[0];
    let new_path = &args[1];
    let mut spec_path: Option<String> = None;
    let mut ledger_path: Option<String> = None;
    let mut secret_fields: BTreeSet<String> = BTreeSet::new();
    let mut baseline_old: Option<String> = None;
    let mut baseline_new: Option<String> = None;
    let mut export_cex_dir: Option<PathBuf> = None;
    let mut json_output = false;

    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--spec" => {
                spec_path = args.get(i + 1).cloned();
                i += 2;
            }
            "--ledger" | "--known-issues" => {
                ledger_path = args.get(i + 1).cloned();
                i += 2;
            }
            "--secret-fields" => {
                if let Some(v) = args.get(i + 1) {
                    for f in v.split(',') {
                        let t = f.trim();
                        if !t.is_empty() {
                            secret_fields.insert(t.to_string());
                        }
                    }
                }
                i += 2;
            }
            "--baseline-old" => {
                baseline_old = args.get(i + 1).cloned();
                i += 2;
            }
            "--baseline-new" => {
                baseline_new = args.get(i + 1).cloned();
                i += 2;
            }
            "--export-cex" => {
                export_cex_dir = args.get(i + 1).map(PathBuf::from);
                i += 2;
            }
            "--format" => {
                if let Some(v) = args.get(i + 1) {
                    json_output = v == "json";
                }
                i += 2;
            }
            other => {
                eprintln!("error: unknown `ilvm trace diff` option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    let Ok(old_jsonl) = read_src(old_path) else {
        return ExitCode::FAILURE;
    };
    let Ok(new_jsonl) = read_src(new_path) else {
        return ExitCode::FAILURE;
    };

    let mut cfg = ShadowDiffConfig {
        secret_fields,
        known_issues: BTreeMap::new(),
    };
    if let Some(sp) = &spec_path {
        let Ok(ssrc) = read_src(sp) else {
            return ExitCode::FAILURE;
        };
        let Ok((ir, _)) = compile_file_with_imports(sp, &ssrc) else {
            return ExitCode::FAILURE;
        };
        cfg = cfg.with_spec_secrets(&ir);
    }
    if let Some(lp) = &ledger_path {
        let Ok(lsrc) = read_src(lp) else {
            return ExitCode::FAILURE;
        };
        match parse_and_validate_ledger(&lsrc, &[]) {
            Ok(ledger) => cfg.known_issues = ledger.exemption_map(),
            Err(diags) => {
                eprint_rendered_diagnostics(&diags, Some(&lsrc), Some(lp), &BTreeMap::new());
                return ExitCode::FAILURE;
            }
        }
    }

    let candidate_report = match diff_shadow_traces(&old_jsonl, &new_jsonl, &cfg) {
        Ok(r) => r,
        Err(d) => {
            eprintln!("{d}");
            return ExitCode::FAILURE;
        }
    };

    if let Some(dir) = &export_cex_dir {
        if let Err(e) = fs::create_dir_all(dir) {
            eprintln!("error: failed to create '{}': {e}", dir.display());
            return ExitCode::FAILURE;
        }
        let work_jsonl = export_shadow_work_orders_jsonl(&candidate_report);
        let dest = dir.join("shadow_work_orders.jsonl");
        if let Err(e) = fs::write(&dest, work_jsonl) {
            eprintln!("error: failed to write '{}': {e}", dest.display());
            return ExitCode::FAILURE;
        }
    }

    // Outer-Loop A/B Clearance mode if baseline traces supplied
    if let (Some(bo_p), Some(bn_p)) = (&baseline_old, &baseline_new) {
        let Ok(bo_src) = read_src(bo_p) else {
            return ExitCode::FAILURE;
        };
        let Ok(bn_src) = read_src(bn_p) else {
            return ExitCode::FAILURE;
        };
        let baseline_report = match diff_shadow_traces(&bo_src, &bn_src, &cfg) {
            Ok(r) => r,
            Err(d) => {
                eprintln!("{d}");
                return ExitCode::FAILURE;
            }
        };
        let ab = compare_ab_shadow_clearance(&baseline_report, &candidate_report);
        if json_output {
            println!("{}", format_ab_clearance_json(&ab));
        } else {
            println!(
                "=== [AB-{}] ilvm trace diff Outer-Loop Clearance (parity {:.2}% -> {:.2}%) ===",
                if ab.has_regressions_or_persisting {
                    "FAIL"
                } else {
                    "CLEARED"
                },
                (ab.baseline_parity_pct_x100 as f64) / 100.0,
                (ab.candidate_parity_pct_x100 as f64) / 100.0
            );
            for e in &ab.entries {
                println!(
                    "  [{}] `{}` ({} -> {} hits): {}",
                    e.verdict.as_str(),
                    e.fingerprint,
                    e.baseline_hits,
                    e.candidate_hits,
                    e.note
                );
            }
        }
        return if ab.has_regressions_or_persisting {
            ExitCode::FAILURE
        } else {
            ExitCode::SUCCESS
        };
    }

    if json_output {
        println!("{}", format_shadow_diff_json(&candidate_report));
    } else {
        println!(
            "=== [SHADOW-{}] ilvm trace diff ({} requests, parity {:.2}%, {} unique fingerprint(s), {} env_mismatch) ===",
            if candidate_report.is_clean() {
                "OK"
            } else {
                "DIVERGED"
            },
            candidate_report.total_requests_compared,
            candidate_report.parity_pct(),
            candidate_report.clusters.len(),
            candidate_report.env_replay_mismatches
        );
        for c in &candidate_report.clusters {
            let known_tag = match &c.known_issue {
                Some(k) => format!(" [KNOWN: {k}]"),
                None => String::new(),
            };
            println!(
                "  - [hits={}] `{}` @`{}` piece=`{}`{known_tag}: {}",
                c.hit_count, c.fingerprint, c.checkpoint, c.piece, c.divergence_reason
            );
            if !c.masked_downstream_checkpoints.is_empty() {
                let masked: Vec<&str> = c
                    .masked_downstream_checkpoints
                    .iter()
                    .map(String::as_str)
                    .collect();
                println!("      masked downstream: {}", masked.join(", "));
            }
        }
    }

    if candidate_report.is_clean() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

// ---------------------------------------------------------------------------
// 5. Compiled `.ilvm` Ledger & Liskov-Wing Behavioral Subtyping (`INV-ILVM-37`)
// ---------------------------------------------------------------------------

pub(crate) fn cmd_check_compiled_ledger(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!(
            "usage: ilvm check <ledger.ilvm> [--root <dir>] [--require-prefix INV-A,INV-B] [--verify-markdown <view.md>] [--format text|json]"
        );
        return ExitCode::FAILURE;
    };
    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };

    let mut root_dir = Path::new(path)
        .parent()
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."));
    let mut explicit_root = false;
    let mut required_prefixes: Vec<String> = Vec::new();
    let mut verify_markdown_path: Option<PathBuf> = None;
    let mut json_output = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--root" => {
                if let Some(v) = args.get(i + 1) {
                    root_dir = PathBuf::from(v);
                    explicit_root = true;
                    i += 2;
                    continue;
                }
            }
            "--require-prefix" => {
                if let Some(v) = args.get(i + 1) {
                    for p in v.split(',') {
                        let t = p.trim();
                        if !t.is_empty() {
                            required_prefixes.push(t.to_string());
                        }
                    }
                    i += 2;
                    continue;
                }
            }
            "--verify-markdown" | "--check-view" => {
                if let Some(v) = args.get(i + 1) {
                    verify_markdown_path = Some(PathBuf::from(v));
                    i += 2;
                    continue;
                }
                eprintln!("error: {} requires a Markdown file path", args[i]);
                return ExitCode::FAILURE;
            }
            "--format" => {
                if let Some(v) = args.get(i + 1) {
                    json_output = v == "json";
                    i += 2;
                    continue;
                }
            }
            _ => {}
        }
        i += 1;
    }
    if !explicit_root && root_dir.ends_with("spec") {
        if let Some(parent) = root_dir.parent()
            && !parent.as_os_str().is_empty()
        {
            root_dir = parent.to_path_buf();
        } else {
            root_dir = PathBuf::from(".");
        }
    }

    let ledger = match parse_and_validate_ledger(&src, &required_prefixes) {
        Ok(l) => l,
        Err(diags) => {
            eprint_rendered_diagnostics(&diags, Some(&src), Some(path), &BTreeMap::new());
            return ExitCode::FAILURE;
        }
    };

    let mut failures: Vec<String> = Vec::new();
    let mut specs_verified = 0usize;
    let mut subtype_checks_passed = 0usize;
    let total_path_refs: usize = ledger
        .obligations
        .iter()
        .map(|o| o.referenced_paths().len())
        .sum();
    let check_cfg = CheckConfig::default();

    // 0. Fail-Closed path existence check across every module, spec, and contract reference
    for diag in verify_compiled_ledger_paths(&ledger, |rel| root_dir.join(rel).exists()) {
        failures.push(format!("{diag}"));
    }

    // Lazily load workspace source files if any obligation declares `bind:` or any `layer` is declared
    let needs_workspace =
        ledger.obligations.iter().any(|o| o.bind.is_some()) || !ledger.layers.is_empty();
    let ws_loaded: Vec<(String, String)> = if needs_workspace {
        load_workspace_sources(&root_dir.to_string_lossy()).unwrap_or_default()
    } else {
        Vec::new()
    };
    let ws_refs: Vec<(&str, &str)> = ws_loaded
        .iter()
        .map(|(p, c)| (p.as_str(), c.as_str()))
        .collect();

    // 0b. Formal architecture `layer` boundary enforcement (DAG, purity, forbidden imports/types, implicit FSM)
    let mut layers_verified = 0usize;
    if !ledger.layers.is_empty() {
        let layer_diags = verify_architecture_layers(&ledger, &ws_refs);
        let had_layer_err = !layer_diags.is_empty();
        for diag in layer_diags {
            failures.push(format!("{diag}"));
        }
        // Check `forbids_implicit_fsm: true` layers using the real AST/CFG scanner
        for layer in &ledger.layers {
            if !layer.forbids_implicit_fsm {
                continue;
            }
            let assigned: Vec<(&str, &str)> = ws_refs
                .iter()
                .copied()
                .filter(|(p, _)| {
                    let norm = p.trim_start_matches("./").replace('\\', "/");
                    layer.paths.iter().any(|lp| {
                        let np = lp
                            .trim_start_matches("./")
                            .trim_end_matches('/')
                            .replace('\\', "/");
                        norm == np || norm.starts_with(&format!("{np}/"))
                    })
                })
                .collect();
            if !assigned.is_empty() {
                let rep = ilvm_scan::scan_sources_with_options(assigned, ScanOptions::default());
                for f in &rep.findings {
                    if f.kind == ilvm_scan::model::FindingKind::ImplicitFsm
                        && f.severity == ilvm_scan::model::Severity::High
                    {
                        failures.push(format!(
                            "E_LAYER_IMPLICIT_FSM: layer '{}' forbids implicit state machines, found `{}` at {}:{}",
                            layer.name, f.type_name, f.file, f.line
                        ));
                    }
                }
            }
        }
        if !had_layer_err {
            layers_verified = ledger.layers.len();
        }
    }

    for ob in &ledger.obligations {
        // 1. Verify standalone `.ilvm` specs (`spec:` + `specs: [...]`) + anti-vacuity mutation floors
        for sc in ob.all_spec_checks() {
            let spec_rel = &sc.path;
            let spec_path = root_dir.join(spec_rel);
            let spec_src = match fs::read_to_string(&spec_path) {
                Ok(s) => s,
                Err(_) => {
                    // Already reported as `E_LEDGER_BROKEN_PATH` above; skip redundant I/O error
                    continue;
                }
            };
            let spec_path_str = spec_path.to_string_lossy();
            match compile_file_with_imports_raw(&spec_path_str, &spec_src).and_then(|(ir, _)| {
                ilvm_core::checker::check_module(&ir, &check_cfg)
                    .map(|rep| (ir, rep))
                    .map_err(|d| (vec![d], BTreeMap::new()))
            }) {
                Err((diags, _)) => {
                    let msg = diags
                        .iter()
                        .map(|d| d.to_string())
                        .collect::<Vec<_>>()
                        .join("; ");
                    failures.push(format!(
                        "[{}] spec '{}' failed compile: {msg}",
                        ob.id, spec_rel
                    ));
                }
                Ok((ir, rep)) => {
                    if let Some(cex) = rep.violation {
                        failures.push(format!(
                            "[{}] spec '{}' violated safety invariant `{}`: {}",
                            ob.id, spec_rel, cex.invariant_id, cex.business_description
                        ));
                    } else if let Some(lcex) = rep.liveness_violation {
                        failures.push(format!(
                            "[{}] spec '{}' violated liveness `{}`: {}",
                            ob.id, spec_rel, lcex.property_id, lcex.business_description
                        ));
                    } else {
                        specs_verified += 1;
                        if let Some(min_mut) = sc.min_mutation {
                            match mutate_module(&ir, &check_cfg) {
                                Ok(mrep) if mrep.mutation_score_pct() < min_mut => {
                                    failures.push(format!(
                                        "[{}] spec '{}' mutation score {}% < required {}%",
                                        ob.id,
                                        spec_rel,
                                        mrep.mutation_score_pct(),
                                        min_mut
                                    ));
                                }
                                Err(d) => {
                                    failures.push(format!(
                                        "[{}] spec '{}' mutation failed: {d}",
                                        ob.id, spec_rel
                                    ));
                                }
                                Ok(_) => {}
                            }
                        }
                    }
                }
            }
        }

        // 2. Compiled Liskov-Wing Behavioral Subtyping (`contract:` + `bind:`)
        if let (Some(contract_rel), Some(bind)) = (&ob.contract, &ob.bind) {
            let contract_path = root_dir.join(contract_rel);
            let contract_src = match fs::read_to_string(&contract_path) {
                Ok(s) => s,
                Err(_) => {
                    // Already reported as `E_LEDGER_BROKEN_PATH` above
                    continue;
                }
            };
            let contract_path_str = contract_path.to_string_lossy();
            let contract_ir = match compile_file_with_imports_raw(&contract_path_str, &contract_src)
            {
                Ok((ir, _)) => ir,
                Err((diags, _)) => {
                    let msg = diags
                        .iter()
                        .map(|d| d.to_string())
                        .collect::<Vec<_>>()
                        .join("; ");
                    failures.push(format!(
                        "[{}] contract '{}' failed compile: {msg}",
                        ob.id, contract_rel
                    ));
                    continue;
                }
            };

            let matcher = match bind {
                ContractBindTarget::Implements(t) => ScopeMatcher::Implements(t.clone()),
                ContractBindTarget::Extends(b) => ScopeMatcher::Extends(b.clone()),
                ContractBindTarget::TypeName(n) => ScopeMatcher::TypeName(n.clone()),
                ContractBindTarget::PathPrefix(p) => ScopeMatcher::PathPrefix(p.clone()),
            };
            let matches = find_types_matching_scope(&ws_refs, &matcher);
            // Strict Fail-Closed: zero-target vacuous scope is a compile/check error!
            if matches.is_empty() {
                failures.push(format!(
                    "[{}] E_VACUOUS_CONTRACT_SCOPE: bind `{}` matched 0 concrete types under '{}' (renamed trait/class or wrong --root?)",
                    ob.id,
                    bind.describe(),
                    root_dir.display()
                ));
                continue;
            }

            for m in matches {
                let fsm = match extract_fsm_from_sources_with_options(
                    ws_refs.clone(),
                    &m.type_name,
                    ScanOptions::default(),
                ) {
                    Ok(f) => f,
                    Err(e) => {
                        failures.push(format!(
                            "[{}] failed to extract implementing type `{}` ({}): {e}",
                            ob.id, m.type_name, m.file
                        ));
                        continue;
                    }
                };
                let impl_ir = match compile_source(&fsm.ilvm_source) {
                    Ok(ir) => ir,
                    Err(diags) => {
                        let msg = diags
                            .iter()
                            .map(|d| d.to_string())
                            .collect::<Vec<_>>()
                            .join("; ");
                        failures.push(format!(
                            "[{}] extracted `{}` failed compile: {msg}",
                            ob.id, m.type_name
                        ));
                        continue;
                    }
                };
                let res = check_behavioral_subtyping(
                    &ob.id,
                    &m.type_name,
                    &contract_ir,
                    &impl_ir,
                    ob.mode,
                    &check_cfg,
                );
                if let Some(err) = res.failure {
                    failures.push(format!("{err}"));
                } else {
                    subtype_checks_passed += 1;
                }
            }
        }
    }

    // 3. Optional byte-for-byte zero-drift check against generated read-only Markdown view
    if let Some(view_path) = &verify_markdown_path {
        let resolved = if view_path.exists() {
            view_path.clone()
        } else {
            root_dir.join(view_path)
        };
        match fs::read_to_string(&resolved) {
            Ok(existing_md) => {
                if let Some(drift_diag) = check_ledger_markdown_drift(&ledger, &existing_md) {
                    failures.push(format!("{drift_diag}"));
                }
            }
            Err(e) => {
                failures.push(format!(
                    "E_LEDGER_VIEW_MISSING: failed to read Markdown view '{}': {e}",
                    resolved.display()
                ));
            }
        }
    }

    if json_output {
        println!("{}", format_ledger_json(&ledger));
    }

    if failures.is_empty() {
        if !json_output {
            let view_suffix = match &verify_markdown_path {
                Some(vp) => format!(", view '{}' zero-drift verified", vp.display()),
                None => String::new(),
            };
            let layers_suffix = if layers_verified > 0 {
                format!(", {layers_verified} architecture layer(s) verified")
            } else {
                String::new()
            };
            println!(
                "OK ledger `{}` v{}: {} obligation(s) compiled ({} path ref(s) verified, {} spec(s) verified, {} Liskov-Wing subtype check(s) passed, {} audited exemption(s){layers_suffix}{view_suffix}).",
                ledger.name,
                ledger.version,
                ledger.obligations.len(),
                total_path_refs,
                specs_verified,
                subtype_checks_passed,
                ledger.exemptions.len()
            );
        }
        ExitCode::SUCCESS
    } else {
        eprintln!(
            "FAIL ledger `{}` v{} has {} failure(s):",
            ledger.name,
            ledger.version,
            failures.len()
        );
        for f in failures {
            eprintln!("  - {f}");
        }
        ExitCode::FAILURE
    }
}

fn cmd_build_ledger_markdown(path: &str, src: &str, rest: &[String]) -> ExitCode {
    let ledger = match parse_and_validate_ledger(src, &[]) {
        Ok(l) => l,
        Err(diags) => {
            eprint_rendered_diagnostics(&diags, Some(src), Some(path), &BTreeMap::new());
            return ExitCode::FAILURE;
        }
    };
    let mut out_path: Option<PathBuf> = None;
    let mut check_only = false;
    let mut i = 0;
    while i < rest.len() {
        if rest[i] == "--out"
            && let Some(v) = rest.get(i + 1)
        {
            out_path = Some(PathBuf::from(v));
            i += 2;
            continue;
        }
        if rest[i] == "--check" {
            check_only = true;
            i += 1;
            continue;
        }
        i += 1;
    }
    let md = render_ledger_markdown(&ledger);
    match out_path {
        Some(p) => {
            let dest = if p.is_dir() {
                p.join(format!("{}_ledger.md", ledger.name))
            } else {
                p
            };
            if check_only {
                match fs::read_to_string(&dest) {
                    Ok(existing) => {
                        if let Some(drift) = check_ledger_markdown_drift(&ledger, &existing) {
                            eprintln!("{drift}");
                            return ExitCode::FAILURE;
                        }
                        println!(
                            "OK zero-drift: {} matches compiled ledger `{path}` byte-for-byte.",
                            dest.display()
                        );
                        return ExitCode::SUCCESS;
                    }
                    Err(e) => {
                        eprintln!("error: failed to read '{}': {e}", dest.display());
                        return ExitCode::FAILURE;
                    }
                }
            }
            if let Some(parent) = dest.parent()
                && !parent.as_os_str().is_empty()
            {
                let _ = fs::create_dir_all(parent);
            }
            if let Err(e) = fs::write(&dest, md) {
                eprintln!("error: failed to write '{}': {e}", dest.display());
                return ExitCode::FAILURE;
            }
            println!("emitted {} (from compiled ledger `{path}`)", dest.display());
        }
        None => print!("{md}"),
    }
    ExitCode::SUCCESS
}

fn cmd_check_middleware_preset(args: &[String]) -> ExitCode {
    let Some(preset_name) = args.first() else {
        eprintln!(
            "usage: ilvm check --middleware <preset> [--format text|json]\n\
             presets: storage:rc, storage:si-lost-update, storage:si, storage:ser, storage:eventual, storage:linearizable, cache:lookaside, cache:lookaside-fenced, queue:at-least-once, queue:at-least-once-idempotent, queue:partition-fifo"
        );
        return ExitCode::FAILURE;
    };
    let Some(preset) = MiddlewarePreset::parse(preset_name) else {
        eprintln!(
            "error: unknown middleware preset '{preset_name}' (try storage:rc, storage:si, storage:ser, storage:eventual, storage:linearizable, cache:lookaside, cache:lookaside-fenced, queue:at-least-once, queue:at-least-once-idempotent, queue:partition-fifo)"
        );
        return ExitCode::FAILURE;
    };
    let json_output = args
        .windows(2)
        .any(|w| w[0] == "--format" && w[1] == "json");
    let src = emit_middleware_preset_ilvm(preset);
    match check_source(src, &CheckConfig::default()) {
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            ExitCode::FAILURE
        }
        Ok((ir, report)) => {
            if json_output {
                print!(
                    "{}",
                    ilvm_core::checker::format_check_report_json(&ir, &report)
                );
            } else if report.is_ok() {
                println!(
                    "OK middleware preset `{}` (consistency={}): {} states, {} edges verified.",
                    preset.as_str(),
                    preset.required_consistency().as_str(),
                    report.states_explored,
                    report.edges_explored
                );
            } else if let Some(ref cex) = report.violation {
                eprintln!(
                    "FAIL middleware preset `{}` [{}] — {}",
                    preset.as_str(),
                    cex.invariant_id,
                    cex.business_description
                );
                for (idx, step) in cex.trace.iter().enumerate() {
                    eprintln!("  {idx}. {}  ==>  {}", step.event, step.state_summary);
                }
            }
            if report.is_ok() {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
    }
}

fn cmd_trace_consistency(args: &[String]) -> ExitCode {
    let Some(hist_path) = args.first() else {
        eprintln!(
            "usage: ilvm trace consistency <history.jsonl> [--model <ryw|mr|mw|wfr|causal|sequential|linearizable|ru|rc|si|ser>] [--spec <app.ilvm> --env <layers>] [--strict-assumption] [--format text|json]"
        );
        return ExitCode::FAILURE;
    };
    let mut model_opt: Option<ConsistencyModel> = None;
    let mut spec_path: Option<String> = None;
    let mut env_spec_str: Option<String> = None;
    let mut strict_assumption = false;
    let mut json_output = false;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--model" => {
                let Some(v) = args.get(i + 1) else {
                    eprintln!("error: --model requires a consistency model name");
                    return ExitCode::FAILURE;
                };
                match ConsistencyModel::parse(v) {
                    Some(m) => model_opt = Some(m),
                    None => {
                        eprintln!(
                            "error: unknown consistency model '{v}' (expected ryw|mr|mw|wfr|causal|sequential|linearizable|ru|rc|si|ser)"
                        );
                        return ExitCode::FAILURE;
                    }
                }
                i += 2;
            }
            "--spec" => {
                let Some(v) = args.get(i + 1) else {
                    eprintln!("error: --spec requires <app.ilvm>");
                    return ExitCode::FAILURE;
                };
                spec_path = Some(v.clone());
                i += 2;
            }
            "--env" => {
                let Some(v) = args.get(i + 1) else {
                    eprintln!("error: --env requires middleware layers (e.g. storage:ser)");
                    return ExitCode::FAILURE;
                };
                env_spec_str = Some(v.clone());
                i += 2;
            }
            "--strict-assumption" => {
                strict_assumption = true;
                i += 1;
            }
            "--format" => {
                if let Some(v) = args.get(i + 1) {
                    json_output = v == "json";
                    i += 2;
                } else {
                    i += 1;
                }
            }
            other => {
                eprintln!("error: unknown `ilvm trace consistency` option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    let Ok(raw) = read_src(hist_path) else {
        return ExitCode::FAILURE;
    };
    let hist = match parse_history_jsonl(&raw) {
        Ok(h) => h,
        Err(d) => {
            eprintln!("{d}");
            return ExitCode::FAILURE;
        }
    };

    // Assume-Guarantee Runtime Assumption Grounding mode (`--spec <app.ilvm> [--env <layers>]`)
    if let Some(sp) = spec_path {
        let env_str = env_spec_str.as_deref().unwrap_or("storage:ser");
        let declared_env = match MiddlewareEnvSpec::parse(env_str) {
            Ok(e) => e,
            Err(msg) => {
                eprintln!("error: {msg}");
                return ExitCode::FAILURE;
            }
        };
        let Ok(spec_src) = read_src(&sp) else {
            return ExitCode::FAILURE;
        };
        let Ok((ir, _sources)) = compile_file_with_imports(&sp, &spec_src) else {
            return ExitCode::FAILURE;
        };
        let rep = match ground_middleware_assumption(
            &ir,
            &declared_env,
            &hist,
            model_opt,
            &CheckConfig::default(),
        ) {
            Ok(r) => r,
            Err(d) => {
                eprintln!("{d}");
                return ExitCode::FAILURE;
            }
        };
        if json_output {
            print!("{}", format_assumption_grounding_json(&rep));
        } else {
            println!(
                "[{}] module `{}` | declared={} -> observed={} | trace_ok={} | app_impacted={}",
                rep.verdict.as_str(),
                rep.module_name,
                rep.declared_storage,
                rep.observed_storage,
                rep.trace_report.ok,
                rep.verdict.app_impacted(),
            );
            for v in &rep.trace_report.violations {
                eprintln!("  trace anomaly [{}]: {}", v.anomaly, v.description);
                if !v.cycle.is_empty() {
                    eprintln!("    cycle: {}", format_cycle(&v.cycle));
                }
            }
            if let Some(ref inv) = rep.broken_invariant_id {
                eprintln!(
                    "  impacted business invariant `{}`: {}",
                    inv,
                    rep.broken_invariant_desc.as_deref().unwrap_or("")
                );
                if !rep.counterexample_steps.is_empty() {
                    eprintln!(
                        "    business trace: {}",
                        rep.counterexample_steps.join(" -> ")
                    );
                }
            }
        }
        let fail =
            rep.verdict.app_impacted() || (strict_assumption && !rep.verdict.assumption_held());
        return if fail {
            ExitCode::FAILURE
        } else {
            ExitCode::SUCCESS
        };
    }

    let model = model_opt.unwrap_or(ConsistencyModel::Serializable);
    let rep = check_consistency(&hist, model);
    if json_output {
        print!("{}", format_consistency_report_json(&rep));
    } else if rep.ok {
        println!(
            "OK consistency `{}`: {} ops, {} tx(s), {} DSG edges — 0 anomalies.",
            rep.model.as_str(),
            rep.operations_checked,
            rep.transactions_checked,
            rep.dsg_edges
        );
        if let Some(ref w) = rep.witness_order {
            println!("   witness_order: {}", w.join(" -> "));
        }
    } else {
        eprintln!(
            "FAIL consistency `{}`: {} anomaly(s) detected:",
            rep.model.as_str(),
            rep.violations.len()
        );
        for v in &rep.violations {
            eprintln!("  - [{}] {}", v.anomaly, v.description);
            if !v.cycle.is_empty() {
                eprintln!("      cycle: {}", format_cycle(&v.cycle));
            }
        }
    }
    if rep.ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
