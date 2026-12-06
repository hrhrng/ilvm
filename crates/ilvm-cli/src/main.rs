use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use ilvm_core::checker::{
    CheckConfig, counterexample_to_jsonl, format_check_report_json,
};
use ilvm_core::emit::mermaid::emit_mermaid;
use ilvm_core::emit::{Target, emit_target};
use ilvm_core::fsm_scan::{format_fsm_scan_json, scan_rust_files};
use ilvm_core::ledger::{LedgerCheckConfig, check_ledger_markdown, verify_ledger_paths};
use ilvm_core::mutate::MutantStatus;
use ilvm_core::{
    check_source, compact_grammar_card, compile_source, diff_sources, mutate_source,
    trace_coverage_from_source, trace_mine_from_traces, traces_from_source,
    validate_trace_from_source,
};
use ilvm_scan::model::ScanOptions;
use ilvm_scan::scaffold::scaffold_ilvm_from_matrix;
use ilvm_scan::{detect_language, scan_sources_with_options};

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return ExitCode::SUCCESS;
    }

    match args[0].as_str() {
        "check" => cmd_check(&args[1..]),
        "diff" => cmd_diff(&args[1..]),
        "inspect" => cmd_inspect(&args[1..]),
        "graph" => cmd_graph(&args[1..]),
        "traces" => cmd_traces(&args[1..]),
        "trace-check" => cmd_trace_check(&args[1..]),
        "trace-coverage" => cmd_trace_coverage(&args[1..]),
        "trace-mine" => cmd_trace_mine(&args[1..]),
        "ledger-check" => cmd_ledger_check(&args[1..]),
        "fsm-scan" => cmd_fsm_scan(&args[1..]),
        "mutate" => cmd_mutate(&args[1..]),
        "grammar" => cmd_grammar(),
        "build" => cmd_build(&args[1..]),
        other => {
            eprintln!("error: unknown command '{other}'\n");
            print_usage();
            ExitCode::FAILURE
        }
    }
}

fn print_usage() {
    eprintln!(
        "ILVM — Intent-Level Virtual Machine (v0.2.3)\n\
         \n\
         ZERO-INTRUSION FVDD SMALL TOOLS (run on any Rust/TS/Python repo today):\n\
           ilvm ledger-check   <invariants.md> [--root <dir>] [--require-prefix INV-S,INV-L,INV-SEC] [--no-path-check]\n\
           ilvm fsm-scan       <file_or_dir> [--ast] [--core <pure_dir>] [--purity-check] [--scaffold <Type>] [--max-suspects N] [--format text|json]\n\
           ilvm trace-check    <spec.ilvm> <actual.jsonl>\n\
           ilvm trace-coverage <spec.ilvm> <trace1.jsonl> [trace2.jsonl ...] [--min-checkpoint-pct N] [--min-outcome-pct N]\n\
           ilvm trace-mine     <trace1.jsonl> [trace2.jsonl ...] [--spec <file.ilvm>] [--out-graph <file.mmd>] [--emit-ilvm <file.ilvm>]\n\
         \n\
         MODEL CHECKING, ANTI-VACUITY, UPGRADE LENSES & PROGRESSIVE CODEGEN:\n\
           ilvm check          <file.ilvm> [--max-states N] [--format text|json] [--counterexamples-dir <dir>]\n\
           ilvm mutate         <file.ilvm> [--min-score N]\n\
           ilvm diff           <v1.ilvm> <v2.ilvm>\n\
           ilvm inspect        <file.ilvm>\n\
           ilvm graph          <file.ilvm> [--out <file.mmd>]\n\
           ilvm traces         <file.ilvm> [--out <file.json>]\n\
           ilvm grammar\n\
           ilvm build          <file.ilvm> --emit rust,ts,quint,lean,mermaid [--out <dir>]"
    );
}

fn read_src(path: &str) -> Result<String, ExitCode> {
    fs::read_to_string(path).map_err(|e| {
        eprintln!("error: failed to read '{path}': {e}");
        ExitCode::FAILURE
    })
}

fn cmd_check(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!(
            "usage: ilvm check <file.ilvm> [--max-states N] [--format text|json] [--counterexamples-dir <dir>]"
        );
        return ExitCode::FAILURE;
    };
    let mut cfg = CheckConfig::default();
    let mut json_output = false;
    let mut cex_dir: Option<PathBuf> = None;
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
            other => {
                eprintln!("error: unknown option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };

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
                    "Explored {} states, {} edges before finding shortest counterexample ({} steps):",
                    report.states_explored,
                    report.edges_explored,
                    cex.trace.len()
                );
                for (idx, step) in cex.trace.iter().enumerate() {
                    eprintln!("  {idx}. {}  ==>  {}", step.event, step.state_summary);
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
                    "OK module `{}` v{}: {} states, {} edges, {} invariants verified.",
                    ir.name,
                    ir.version,
                    report.states_explored,
                    report.edges_explored,
                    ir.invariants.len()
                );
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
                ExitCode::SUCCESS
            }
        }
    }
}

fn cmd_diff(args: &[String]) -> ExitCode {
    if args.len() < 2 {
        eprintln!("usage: ilvm diff <v1.ilvm> <v2.ilvm>");
        return ExitCode::FAILURE;
    }
    let Ok(v1_src) = read_src(&args[0]) else {
        return ExitCode::FAILURE;
    };
    let Ok(v2_src) = read_src(&args[1]) else {
        return ExitCode::FAILURE;
    };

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
            ExitCode::SUCCESS
        }
    }
}

fn cmd_build(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!("usage: ilvm build <file.ilvm> --emit rust,ts,quint,lean [--out <dir>]");
        return ExitCode::FAILURE;
    };
    let mut targets = Vec::new();
    let mut out_dir = PathBuf::from("out");
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--emit"
            && let Some(list) = args.get(i + 1)
        {
            for item in list.split(',') {
                match Target::parse(item) {
                    Some(t) => targets.push(t),
                    None => {
                        eprintln!("error: unknown emit target '{item}' (expected rust, ts, quint, lean)");
                        return ExitCode::FAILURE;
                    }
                }
            }
            i += 2;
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
    // Always verify invariants before emitting production artifacts (Fail-Closed)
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

    if let Err(e) = fs::create_dir_all(&out_dir) {
        eprintln!("error: cannot create output directory '{}': {e}", out_dir.display());
        return ExitCode::FAILURE;
    }

    for target in targets {
        let code = emit_target(&ir, target);
        let file_name = format!("{}_v{}.{}", ir.name, ir.version, target.extension());
        let dest = Path::new(&out_dir).join(&file_name);
        if let Err(e) = fs::write(&dest, code) {
            eprintln!("error: failed to write '{}': {e}", dest.display());
            return ExitCode::FAILURE;
        }
        println!("emitted {}", dest.display());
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
            "--max-suspects" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                {
                    max_suspects = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: --max-suspects requires an integer");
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
        && matches!(ext, "ts" | "tsx" | "mts" | "js" | "mjs" | "py")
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
        let ast_report = scan_sources_with_options(
            ast_input,
            ScanOptions {
                audit_outer_enums: core_canon.is_some(),
            },
        );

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

        // Optionally run pure-core Sans-I/O purity gate on Rust core files too
        let mut purity_failed = false;
        if purity_check {
            let rust_core_input = loaded
                .iter()
                .filter(|(p, _, _)| p.ends_with(".rs"))
                .map(|(p, s, c)| (p.as_str(), s.as_str(), *c || core_canon.is_none()));
            let purity_rep = scan_rust_files(rust_core_input, true);
            if !purity_rep.purity_violations.is_empty() {
                purity_failed = true;
                if !json_output {
                    eprintln!(
                        "FAIL purity-check: {} violation(s) found inside pure core:",
                        purity_rep.purity_violations.len()
                    );
                    for v in &purity_rep.purity_violations {
                        eprintln!("  {}:{}: forbidden {} (`{}`)", v.file, v.line, v.rule, v.token);
                    }
                }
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
            "fsm-scan --ast `{}`: {} file(s) scanned (Rust={}, TypeScript={}, Python={})",
            target_path.display(),
            ast_report.files_scanned,
            ast_report.rust_files,
            ast_report.ts_files,
            ast_report.py_files
        );
        println!(
            "  AST+CFG findings: {} total ({} HIGH), {} state matrices",
            ast_report.findings.len(),
            ast_report.high_count(),
            ast_report.matrices.len()
        );
        for f in ast_report.findings.iter().take(max_suspects) {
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
            println!(
                "    - [{}][{}]{} {}:{} `{}{}` — {}",
                f.severity.as_str(),
                f.kind.as_str(),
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

    // Fast L1 lexer mode (zero-dep Rust scanner + pure-core gate)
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
            if matches!(
                name,
                "target"
                    | ".git"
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
                    | "node_modules"
                    | "dist"
                    | "build"
            ) {
                continue;
            }
            collect_rust_and_ts_prod_files(&path, out);
        } else if !name.ends_with(".test.ts")
            && !name.ends_with(".spec.ts")
            && !name.ends_with(".d.ts")
            && !name.starts_with("test_")
            && !name.ends_with("_test.py")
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
