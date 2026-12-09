use std::fs;
use std::process::ExitCode;
use std::time::Instant;

use ilvm_core::checker::CheckConfig;
use ilvm_core::trace_check::{compute_trace_coverage, validate_jsonl_trace};
use ilvm_core::trace_ingest::{IngestConfig, IngestFormat, IngestTarget, ingest_production_traces};
use ilvm_core::trace_mine_from_traces;
use ilvm_core::traces::{format_trace_suite_json, generate_trace_suite};
use super::{compile_file_with_imports, eprint_rendered_diagnostics, read_src};

pub(crate) fn cmd_trace_ingest(args: &[String]) -> ExitCode {
    let Some(input_path) = args.first() else {
        eprintln!(
            "usage: ilvm trace ingest <input.json|jsonl> [--format auto|otel|log] [--target auto|trace|shadow|consistency] [--spec <spec.ilvm>] [--secret-field <name> ...] [--out <out.jsonl>] [--stats-json]"
        );
        return ExitCode::FAILURE;
    };

    let mut cfg = IngestConfig::default();
    let mut spec_path: Option<String> = None;
    let mut out_path: Option<String> = None;
    let mut stats_json = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--format" => {
                if let Some(v) = args.get(i + 1)
                    && let Some(f) = IngestFormat::parse(v)
                {
                    cfg.format = f;
                    i += 2;
                    continue;
                }
                eprintln!("error: --format requires auto | otel | log");
                return ExitCode::FAILURE;
            }
            "--target" => {
                if let Some(v) = args.get(i + 1)
                    && let Some(t) = IngestTarget::parse(v)
                {
                    cfg.target = t;
                    i += 2;
                    continue;
                }
                eprintln!("error: --target requires auto | trace | shadow | consistency");
                return ExitCode::FAILURE;
            }
            "--spec" => {
                if let Some(p) = args.get(i + 1) {
                    spec_path = Some(p.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --spec requires a `.ilvm` file path");
                return ExitCode::FAILURE;
            }
            "--secret-field" => {
                if let Some(f) = args.get(i + 1) {
                    cfg.secret_fields.insert(f.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --secret-field requires a field name");
                return ExitCode::FAILURE;
            }
            "--out" => {
                if let Some(p) = args.get(i + 1) {
                    out_path = Some(p.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --out requires an output file path");
                return ExitCode::FAILURE;
            }
            "--stats-json" => {
                stats_json = true;
                i += 1;
            }
            other => {
                eprintln!("error: unknown `ilvm trace ingest` option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    if let Some(sp) = &spec_path {
        let Ok(spec_src) = read_src(sp) else {
            return ExitCode::FAILURE;
        };
        let Ok((ir, _sources)) = compile_file_with_imports(sp, &spec_src) else {
            return ExitCode::FAILURE;
        };
        cfg = cfg.with_spec_secrets(&ir);
    }

    let Ok(raw_input) = read_src(input_path) else {
        return ExitCode::FAILURE;
    };

    let t0 = Instant::now();
    let rep = match ingest_production_traces(&raw_input, &cfg) {
        Ok(r) => r,
        Err(d) => {
            eprintln!("{d}");
            return ExitCode::FAILURE;
        }
    };
    let elapsed_secs = t0.elapsed().as_secs_f64();
    let events_per_sec = (rep.events_out as f64) / elapsed_secs.max(1e-6);

    if let Some(dest) = &out_path {
        if let Err(e) = fs::write(dest, &rep.jsonl) {
            eprintln!("error: failed to write '{dest}': {e}");
            return ExitCode::FAILURE;
        }
        if stats_json {
            println!(
                "{{\"format\":\"{}\",\"target\":\"{}\",\"events_in\":{},\"events_out\":{},\"secret_values_redacted\":{},\"wall_ms\":{:.3},\"events_per_sec\":{:.1}}}",
                rep.format_detected,
                rep.target_detected,
                rep.events_in,
                rep.events_out,
                rep.secret_values_redacted,
                elapsed_secs * 1000.0,
                events_per_sec
            );
        } else {
            println!(
                "OK trace ingest [{} -> {}]: {} -> {} events ({} secret values redacted, {:.1} ev/s) -> {dest}",
                rep.format_detected,
                rep.target_detected,
                rep.events_in,
                rep.events_out,
                rep.secret_values_redacted,
                events_per_sec
            );
        }
    } else if stats_json {
        println!(
            "{{\"format\":\"{}\",\"target\":\"{}\",\"events_in\":{},\"events_out\":{},\"secret_values_redacted\":{},\"wall_ms\":{:.3},\"events_per_sec\":{:.1}}}",
            rep.format_detected,
            rep.target_detected,
            rep.events_in,
            rep.events_out,
            rep.secret_values_redacted,
            elapsed_secs * 1000.0,
            events_per_sec
        );
    } else {
        print!("{}", rep.jsonl);
    }
    ExitCode::SUCCESS
}

pub(crate) fn cmd_trace_check(args: &[String]) -> ExitCode {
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
    let Ok((ir, sources)) = compile_file_with_imports(&args[0], &spec_src) else {
        return ExitCode::FAILURE;
    };
    let report = match validate_jsonl_trace(&ir, &jsonl) {
        Ok(r) => r,
        Err(d) => {
            eprint_rendered_diagnostics(&[d], Some(&spec_src), Some(&args[0]), &sources);
            return ExitCode::FAILURE;
        }
    };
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

pub(crate) fn cmd_traces(args: &[String]) -> ExitCode {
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
    let Ok((ir, sources)) = compile_file_with_imports(path, &src) else {
        return ExitCode::FAILURE;
    };
    let suite = match generate_trace_suite(&ir, &CheckConfig::default()) {
        Ok(s) => s,
        Err(d) => {
            eprint_rendered_diagnostics(&[d], Some(&src), Some(path), &sources);
            return ExitCode::FAILURE;
        }
    };
    let json = format_trace_suite_json(&suite);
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

pub(crate) fn cmd_trace_coverage(args: &[String]) -> ExitCode {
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

    let Ok((ir, sources)) = compile_file_with_imports(spec_path, &spec_src) else {
        return ExitCode::FAILURE;
    };
    match compute_trace_coverage(&ir, &refs, &CheckConfig::default()) {
        Err(d) => {
            eprint_rendered_diagnostics(&[d], Some(&spec_src), Some(spec_path), &sources);
            ExitCode::FAILURE
        }
        Ok(rep) => {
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


pub(crate) fn cmd_trace_mine(args: &[String]) -> ExitCode {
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

