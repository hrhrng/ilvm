use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use ilvm_core::checker::CheckConfig;
use ilvm_core::emit::mermaid::emit_mermaid;
use ilvm_core::emit::{Target, emit_target};
use ilvm_core::{
    check_source, compile_source, diff_sources, traces_from_source, validate_trace_from_source,
};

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
        "ILVM — Intent-Level Virtual Machine (v0.1.0)\n\
         \n\
         USAGE:\n\
           ilvm check   <file.ilvm> [--max-states N]\n\
           ilvm diff    <v1.ilvm> <v2.ilvm>\n\
           ilvm inspect <file.ilvm>\n\
           ilvm graph       <file.ilvm> [--out <file.mmd>]\n\
           ilvm traces      <file.ilvm> [--out <file.json>]\n\
           ilvm trace-check <spec.ilvm> <actual.jsonl>\n\
           ilvm build       <file.ilvm> --emit rust,ts,quint,lean,mermaid [--out <dir>]"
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
        eprintln!("usage: ilvm check <file.ilvm> [--max-states N]");
        return ExitCode::FAILURE;
    };
    let mut cfg = CheckConfig::default();
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--max-states"
            && let Some(val) = args.get(i + 1)
            && let Ok(n) = val.parse::<usize>()
        {
            cfg.max_states = n;
            i += 2;
            continue;
        }
        i += 1;
    }

    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    match check_source(&src, &cfg) {
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            ExitCode::FAILURE
        }
        Ok((ir, report)) => {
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
                if report.truncated {
                    println!("   warning: state space truncated at max_states={}", cfg.max_states);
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
