use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use ilvm_core::emit::lean_cluster::emit_lean_cluster;
use ilvm_core::emit::lean_cluster_param::{
    emit_lean_cluster_parameterized, emit_lean_param_raft_quorum, is_raft_majority_quorum_eligible,
};
use ilvm_core::emit::tla_cluster::emit_tla_cluster;

use ilvm_core::ast::FairnessMode;
use ilvm_core::compose::{
    CallerSide, CompositionConfig, EffectLink, JointInvariantSpec, format_composition_report_json,
};
use ilvm_core::distributed::{ClusterCheckConfig, format_cluster_report_json};
use ilvm_core::hyper::{
    HyperConfig, check_crash_transparency, check_hidden_non_interference, check_non_interference,
    check_refinement_equivalence, format_hyper_report_json,
};
use ilvm_core::compose::check_composition;
use ilvm_core::distributed::check_cluster;
use super::{compile_file_with_imports, eprint_rendered_diagnostics, read_src};

pub(crate) fn cmd_cluster_check(args: &[String]) -> ExitCode {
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
    let Ok((ir, sources)) = compile_file_with_imports(path, &src) else {
        return ExitCode::FAILURE;
    };
    let report = match check_cluster(&ir, &cfg) {
        Ok(res) => res,
        Err(d) => {
            eprint_rendered_diagnostics(&[d], Some(&src), Some(path), &sources);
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

    if json_output {
        print!("{}", format_cluster_report_json(&ir, &report));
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
    ExitCode::SUCCESS
}

pub(crate) fn cmd_compose(args: &[String]) -> ExitCode {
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
    let Ok((ir_a, src_a_map)) = compile_file_with_imports(path_a, &src_a) else {
        return ExitCode::FAILURE;
    };
    let Ok((ir_b, mut src_b_map)) = compile_file_with_imports(path_b, &src_b) else {
        return ExitCode::FAILURE;
    };
    src_b_map.extend(src_a_map);
    let report = match check_composition(&ir_a, &ir_b, &cfg) {
        Ok(r) => r,
        Err(d) => {
            eprint_rendered_diagnostics(&[d], Some(&src_a), Some(path_a), &src_b_map);
            return ExitCode::FAILURE;
        }
    };
    print_composition_result(&report, json_output)
}

pub(crate) fn parse_cli_effect_link(raw: &str) -> Option<EffectLink> {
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

pub(crate) fn print_composition_result(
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

pub(crate) fn cmd_hyper_check(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!(
            "usage: ilvm hyper-check <file.ilvm> --mode non-interference|hidden-non-interference|crash-transparency|equivalence [--obs <f1,f2>] [--high <fl1,fl2>] [--volatile <f1,f2>] [--other <opt.ilvm>] [--max-states N] [--max-u64 N] [--concurrency K] [--format text|json | --json]"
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
            "--json" => {
                json_output = true;
                i += 1;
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
        eprintln!("error: --mode is required (non-interference | hidden-non-interference | crash-transparency | equivalence)");
        return ExitCode::FAILURE;
    };
    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    let Ok((ir, _sources)) = compile_file_with_imports(path, &src) else {
        return ExitCode::FAILURE;
    };

    let report_res = match mode_str.as_str() {
        "non-interference" => check_non_interference(&ir, &obs, &high, &cfg),
        "hidden-non-interference" => check_hidden_non_interference(&ir, &high, &cfg),
        "crash-transparency" => check_crash_transparency(&ir, &obs, &volatile, &cfg),
        "equivalence" => {
            let Some(ref op) = other_path else {
                eprintln!("error: --mode equivalence requires --other <opt.ilvm>");
                return ExitCode::FAILURE;
            };
            let Ok(other_src) = read_src(op) else {
                return ExitCode::FAILURE;
            };
            let Ok((opt_ir, _opt_sources)) = compile_file_with_imports(op, &other_src) else {
                return ExitCode::FAILURE;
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

