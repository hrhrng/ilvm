use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use ilvm_core::ast::FairnessMode;
use ilvm_core::checker::{CheckConfig, check_module, counterexample_to_jsonl, format_check_report_json};
use ilvm_core::emit::lean::{
    emit_lean_concurrent_with_hints, emit_lean_with_config, emit_lean_with_hints,
};
use ilvm_core::emit::lean_liveness::emit_lean_liveness;
use ilvm_core::emit::lean_lowering::emit_lean_certified_lowering;
use ilvm_core::emit::lean_refinement::emit_lean_refinement;
use ilvm_core::emit::tla::{emit_tla_cfg_with_config, emit_tla_with_config};
use ilvm_core::imports::resolve_and_merge_module;
use ilvm_core::invariant_gap::{InvariantGapConfig, analyze_invariant_gaps, format_invariant_gap_json};
use ilvm_core::ledger::{LedgerCheckConfig, check_ledger_markdown, verify_ledger_paths};
use ilvm_core::middleware::{MiddlewareEnvSpec, compose_module_with_env};
use ilvm_core::mutate::{MutantStatus, mutate_module};
use ilvm_core::trace_check::validate_jsonl_trace;
use ilvm_core::upgrade::{verify_bidirectional_upgrade, verify_upgrade};
use super::fsm_check::print_invariant_gap_text;
use super::{
    FsSourceResolver, check_file_with_imports, compile_file_with_imports,
    eprint_rendered_diagnostics, read_src,
};

pub(crate) fn cmd_validate(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!("usage: ilvm validate <file.ilvm>");
        return ExitCode::FAILURE;
    };
    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    let Ok((ir, _sources)) = compile_file_with_imports(path, &src) else {
        return ExitCode::FAILURE;
    };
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


pub(crate) fn cmd_check(args: &[String]) -> ExitCode {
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
    let mut env_spec: Option<MiddlewareEnvSpec> = None;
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
            "--json" => {
                json_output = true;
                i += 1;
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
            "--env" => {
                if let Some(val) = args.get(i + 1) {
                    match MiddlewareEnvSpec::parse(val) {
                        Ok(spec) => {
                            env_spec = Some(spec);
                            i += 2;
                            continue;
                        }
                        Err(e) => {
                            eprintln!("error: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
                eprintln!(
                    "error: --env requires a middleware overlay spec (e.g. storage:si,cache:lookaside,queue:at_least_once)"
                );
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

    if suggest_invariants {
        let gap_cfg = InvariantGapConfig {
            max_states: cfg.max_states.min(8_000),
            max_u64_bound: cfg.max_u64_bound,
            max_concurrent_frames: cfg.max_concurrent_frames,
            ..InvariantGapConfig::default()
        };
        let Ok((ir, sources)) = compile_file_with_imports(path, &src) else {
            return ExitCode::FAILURE;
        };
        return match analyze_invariant_gaps(&ir, &gap_cfg) {
            Err(d) => {
                eprint_rendered_diagnostics(&[d], Some(&src), Some(path), &sources);
                ExitCode::FAILURE
            }
            Ok(gap) => {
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
        && let Ok((cegis_ir, _)) = compile_file_with_imports(path, &src)
    {
        let mut bank: Vec<PathBuf> = entries
            .filter_map(|e| e.ok().map(|de| de.path()))
            .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("jsonl"))
            .collect();
        bank.sort();
        for cex_file in bank {
            if let Ok(jsonl) = fs::read_to_string(&cex_file)
                && let Ok(rep) = validate_jsonl_trace(&cegis_ir, &jsonl)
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

    cfg.materialize_states = emit_lean_dir.is_some();

    let check_res = if let Some(ref env) = env_spec {
        match compile_file_with_imports(path, &src) {
            Err(code) => return code,
            Ok((base_ir, sources)) => {
                let composed = compose_module_with_env(&base_ir, env);
                cfg.max_concurrent_frames = cfg
                    .max_concurrent_frames
                    .max(composed.recommended_concurrency);
                match check_module(&composed.ir, &cfg) {
                    Ok(rep) => Ok((composed.ir, rep)),
                    Err(d) => {
                        eprint_rendered_diagnostics(&[d], Some(&src), Some(path), &sources);
                        return ExitCode::FAILURE;
                    }
                }
            }
        }
    } else {
        match check_file_with_imports(path, &src, &cfg) {
            Ok((ir, rep, _)) => Ok((ir, rep)),
            Err(code) => return code,
        }
    };

    match check_res {
        Err(()) => ExitCode::FAILURE,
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
                let resolver = FsSourceResolver::new(None);
                let raw_ast = match resolve_and_merge_module(path, &src, &resolver) {
                    Ok(res) => res.module,
                    Err(diags) => {
                        let extra = resolver.into_loaded_sources();
                        eprint_rendered_diagnostics(&diags, Some(&src), Some(path), &extra);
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

pub(crate) fn cmd_diff(args: &[String]) -> ExitCode {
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

    let Ok((v1_ir, v1_sources)) = compile_file_with_imports(&args[0], &v1_src) else {
        return ExitCode::FAILURE;
    };
    let Ok((v2_ir, mut v2_sources)) = compile_file_with_imports(&args[1], &v2_src) else {
        return ExitCode::FAILURE;
    };
    v2_sources.extend(v1_sources);

    if bidirectional {
        return match verify_bidirectional_upgrade(&v1_ir, &v2_ir, &CheckConfig::default()) {
            Err(d) => {
                eprint_rendered_diagnostics(&[d], Some(&v2_src), Some(&args[1]), &v2_sources);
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

    match verify_upgrade(&v1_ir, &v2_ir, &CheckConfig::default()) {
        Err(d) => {
            eprint_rendered_diagnostics(&[d], Some(&v2_src), Some(&args[1]), &v2_sources);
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


pub(crate) fn cmd_ledger_check(args: &[String]) -> ExitCode {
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


pub(crate) fn cmd_mutate(args: &[String]) -> ExitCode {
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
    let Ok((ir, sources)) = compile_file_with_imports(path, &src) else {
        return ExitCode::FAILURE;
    };
    match mutate_module(&ir, &CheckConfig::default()) {
        Err(d) => {
            eprint_rendered_diagnostics(&[d], Some(&src), Some(path), &sources);
            ExitCode::FAILURE
        }
        Ok(rep) => {
            let score = rep.mutation_score_pct();
            if rep.equivalent > 0 {
                println!(
                    "mutate `{}`: {}/{} non-equivalent mutants killed ({score}%, {} equivalent excluded)",
                    rep.module_name,
                    rep.killed,
                    rep.effective_mutants(),
                    rep.equivalent
                );
            } else {
                println!(
                    "mutate `{}`: {}/{} mutants killed ({score}%)",
                    rep.module_name, rep.killed, rep.total_mutants
                );
            }
            for r in &rep.results {
                match &r.status {
                    MutantStatus::Killed { invariant_id, .. } => {
                        println!("  [KILLED by {invariant_id}] {} — {}", r.id, r.description);
                    }
                    MutantStatus::Equivalent { pairs_explored } => {
                        println!(
                            "  [EQUIVALENT (bisim {pairs_explored} pairs)] {} — {}",
                            r.id, r.description
                        );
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

