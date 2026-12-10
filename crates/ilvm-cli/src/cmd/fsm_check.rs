use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use ilvm_core::compose::{
    CompositionConfig, JointInvariantSpec, auto_discover_pair_links, check_composition,
};
use ilvm_core::contract_diff::canonical_fingerprint;
use ilvm_core::graph_lint::{GraphLintConfig, format_graph_analysis_json};
use ilvm_core::invariant_gap::{
    InvariantGapConfig, SuggestionKind, analyze_invariant_gaps, format_adt_skeleton_for_ext,
    format_invariant_gap_json,
};
use ilvm_core::{compile_source, lint_graph_source, sync_contract_sources};
use ilvm_scan::extract::{
    extract_all_stateful_fsms_with_options, extract_fsm_from_sources_with_options,
    extract_multi_object_fsm_with_options, inject_cli_invariants,
};
use ilvm_scan::model::ScanOptions;
use ilvm_scan::replay_guide::build_control_guidance;
use ilvm_scan::repro::{
    ReproEmitOptions, ReproRunnerKind, ReproTraceInputStep, ReproViolationPlan,
    emit_replay_harness, emit_repro_harness,
};
use crate::cegar_verifier_v1;
use crate::repro_runner;
use super::cegar::{
    CliCegarPort, drive_cegar_verified, run_live_cegar_harness_with_options,
};
use super::distributed::print_composition_result;
use super::fsm_diff::{is_blocking_lint_kind, run_fsm_check_diff_mode};
use super::replay::{ReplayRunStatus, run_live_replay_harness, write_replay_jsonl_if_dir};
use super::sarif::{SarifLevel, SarifLogBuilder, SarifResult, SarifRule, rule_name_from_code};
use super::{
    env_disable_cf_fp_refinement, env_disable_diff_inferred_contracts,
    env_disable_lock_set_inference, env_disable_sync_primitive_fsm, env_disable_v06_cegar,
    env_disable_v06_extractor, env_disable_v06_frontend_lifecycle,
    env_disable_v06_go_java_precision, env_disable_v06_replay_guided, json_escape_cli,
    load_workspace_sources, read_src,
};

pub(crate) fn cmd_fsm_check(args: &[String]) -> ExitCode {
    let Some(target) = args.first() else {
        eprintln!(
            "usage: ilvm fsm-check <file_or_dir> [--type <Type>] [--audit] [--invariant <expr>] [--diff-base <ref_or_path>] [--concurrency K] [--max-reachable-states N] [--max-ghost-ratio P] [--max-states N] [--sync <contract.ilvm>] [--update-sync] [--emit-repro <dir>] [--emit-replay <dir>] [--verify-repro] [--run-replay] [--no-replay-guided] [--runner auto|standalone|vitest|pytest|cargo|go-test|junit] [--replay-seed N] [--replay-depth N] [--replay-runs N] [--replay-trials N] [--replay-steps N] [--format text|json]"
        );
        return ExitCode::FAILURE;
    };

    let mut target_type: Option<String> = None;
    let mut pair_types: Option<(String, String)> = None;
    let mut multi_types: Vec<String> = Vec::new();
    let mut multi_object = false;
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
    let mut run_replay = false;
    let mut cegar_max_iters: usize = 5;
    let mut audit_locate = false;
    let mut disable_v06_extract = env_disable_v06_extractor();
    let mut disable_v06_go_java = env_disable_v06_go_java_precision();
    let mut disable_v06_frontend = env_disable_v06_frontend_lifecycle();
    let mut disable_sync_fsm = env_disable_sync_primitive_fsm();
    let mut disable_lock_set = env_disable_lock_set_inference();
    let mut disable_cf_fp_refinement = env_disable_cf_fp_refinement();
    let mut disable_diff_inferred_contracts = env_disable_diff_inferred_contracts();
    let mut disable_v06_cegar = env_disable_v06_cegar();
    let mut disable_guided_replay = env_disable_v06_replay_guided();
    let mut replay_opts = ReproEmitOptions::default();
    let mut update_sync = false;
    let mut json_output = false;
    let mut seam_output = false;
    let mut sarif_output = false;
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
            "--types" => {
                if let Some(v) = args.get(i + 1) {
                    multi_types = v
                        .split(',')
                        .map(|s| s.trim().to_string())
                        .filter(|s| !s.is_empty())
                        .collect();
                    if multi_types.len() >= 2 {
                        multi_object = true;
                        i += 2;
                        continue;
                    }
                }
                eprintln!("error: --types requires comma-separated types (e.g. Controller,Store,Worker)");
                return ExitCode::FAILURE;
            }
            "--multi-object" => {
                multi_object = true;
                i += 1;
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
            "--run-replay" | "--verify-replay" => {
                run_replay = true;
                i += 1;
            }
            "--no-replay-guided" => {
                disable_guided_replay = true;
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
            "--no-extract-v06" => {
                disable_v06_extract = true;
                i += 1;
            }
            "--no-go-java-v06" => {
                disable_v06_go_java = true;
                i += 1;
            }
            "--no-frontend-v06" => {
                disable_v06_frontend = true;
                i += 1;
            }
            "--no-sync-fsm" => {
                disable_sync_fsm = true;
                i += 1;
            }
            "--no-lock-set" => {
                disable_lock_set = true;
                i += 1;
            }
            "--no-cf-fp-filter" => {
                disable_cf_fp_refinement = true;
                i += 1;
            }
            "--no-diff-inferred-contracts" => {
                disable_diff_inferred_contracts = true;
                i += 1;
            }
            "--no-cegar-v06" => {
                disable_v06_cegar = true;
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
            "--replay-runs" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(runs) = v.parse::<usize>()
                {
                    replay_opts.replay_max_runs = runs;
                    i += 2;
                    continue;
                }
                eprintln!("error: --replay-runs requires an integer");
                return ExitCode::FAILURE;
            }
            "--replay-trials" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(trials) = v.parse::<usize>()
                {
                    replay_opts.replay_dst_trials = trials;
                    i += 2;
                    continue;
                }
                eprintln!("error: --replay-trials requires an integer");
                return ExitCode::FAILURE;
            }
            "--replay-steps" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(steps) = v.parse::<usize>()
                {
                    replay_opts.replay_dst_steps = steps;
                    i += 2;
                    continue;
                }
                eprintln!("error: --replay-steps requires an integer");
                return ExitCode::FAILURE;
            }
            "--format" => {
                if let Some(fmt) = args.get(i + 1) {
                    match fmt.as_str() {
                        "json" => {
                            json_output = true;
                            seam_output = false;
                            sarif_output = false;
                        }
                        "text" => {
                            json_output = false;
                            seam_output = false;
                            sarif_output = false;
                        }
                        "seam" => {
                            json_output = false;
                            seam_output = true;
                            sarif_output = false;
                        }
                        "sarif" => {
                            json_output = false;
                            seam_output = false;
                            sarif_output = true;
                        }
                        other => {
                            eprintln!("error: unknown --format '{other}' (expected text, json, seam, or sarif)");
                            return ExitCode::FAILURE;
                        }
                    }
                    i += 2;
                    continue;
                }
                eprintln!("error: --format requires 'text', 'json', 'seam', or 'sarif'");
                return ExitCode::FAILURE;
            }
            other => {
                eprintln!("error: unknown fsm-check option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    replay_opts.disable_v06_cegar = disable_v06_cegar;
    replay_opts.disable_guided_replay = disable_guided_replay;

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
        disable_v06_extractor_semantics: disable_v06_extract,
        disable_v06_go_java_precision: disable_v06_go_java,
        disable_v06_frontend_lifecycle: disable_v06_frontend,
        disable_sync_primitive_fsm: disable_sync_fsm,
        disable_lock_set_inference: disable_lock_set,
        disable_cf_fp_refinement,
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

    if !cli_invariants.is_empty() && target_type.is_none() && multi_types.is_empty() {
        eprintln!("error: --invariant requires --type <Type> or --types <A,B,...>");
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
            disable_diff_inferred_contracts,
            &replay_opts,
            &cfg,
            json_output,
            seam_output,
            sarif_output,
        );
    }

    let mut fsms = if multi_object {
        let owned: Vec<String> = if !multi_types.is_empty() {
            multi_types.clone()
        } else if let Some(ref tname) = target_type {
            vec![tname.clone()]
        } else {
            eprintln!("error: --multi-object requires --type <Root> or --types <A,B,...>");
            return ExitCode::FAILURE;
        };
        let t_refs: Vec<&str> = owned.iter().map(String::as_str).collect();
        match extract_multi_object_fsm_with_options(refs, &t_refs, scan_opts) {
            Ok(f) => vec![f],
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::FAILURE;
            }
        }
    } else if let Some(ref tname) = target_type {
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
    let mut sarif_builder = SarifLogBuilder::new();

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
        // and control-plane-guided stateless-replay bridge (`--emit-replay` / `--run-replay`)
        let mut cegar_refuted_notes: Vec<String> = Vec::new();
        let mut cegar_inconclusive_notes: Vec<String> = Vec::new();
        let mut replay_notes: Vec<String> = Vec::new();
        if emit_repro_dir.is_some() || emit_replay_dir.is_some() || verify_repro || run_replay {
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

                    let has_executable_trace = pending_violations.iter().any(|v| !v.trace.is_empty());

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

                    // Structural metrics (empty trace) need no external runner invocation in v0.6+.
                    let run_res = if !disable_v06_cegar && !has_executable_trace {
                        super::cegar::CegarRunResult {
                            verdicts: Some(std::collections::BTreeMap::new()),
                            runner_desc: resolved_runner.display_name.clone(),
                            failure_reason: None,
                        }
                    } else {
                        let primary = repro_runner::run_repo_native_cegar_harness(
                            fsm.language,
                            &resolved_runner,
                            &dest,
                            &resolved_file,
                            &source_text,
                        )
                        .unwrap_or_else(|| {
                            run_live_cegar_harness_with_options(
                                fsm.language,
                                &dest,
                                &resolved_file,
                                disable_v06_cegar,
                            )
                        });
                        // v0.6 Auto-Fallback: when `--runner auto` picked a repo-native runner
                        // (e.g. Vitest whose repo config excludes the staged path) and it failed
                        // before producing any verdict, fall back cleanly to standalone runner.
                        if !disable_v06_cegar
                            && primary.verdicts.is_none()
                            && replay_opts.runner == ReproRunnerKind::Auto
                            && resolved_runner.kind != ReproRunnerKind::Standalone
                        {
                            let mut standalone_opts = per_type_opts.clone();
                            standalone_opts.runner = ReproRunnerKind::Standalone;
                            standalone_opts.import_specifier = None;
                            let standalone_harness =
                                emit_repro_harness(fsm, &plans, &standalone_opts);
                            let standalone_dest = dir.join(&standalone_harness.file_name);
                            if fs::write(&standalone_dest, &standalone_harness.content).is_ok() {
                                let fallback = run_live_cegar_harness_with_options(
                                    fsm.language,
                                    &standalone_dest,
                                    &resolved_file,
                                    disable_v06_cegar,
                                );
                                if fallback.verdicts.is_some() {
                                    last_repro_file = Some(standalone_dest);
                                    fallback
                                } else {
                                    primary
                                }
                            } else {
                                primary
                            }
                        } else {
                            primary
                        }
                    };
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
                                let lifted_opt = if disable_v06_cegar {
                                    ilvm_core::graph_lint::lift_cegar_refinement_rule(&v)
                                } else {
                                    ilvm_core::graph_lint::lift_cegar_predicate_rule(
                                        &ir,
                                        &v,
                                        (!port.observed_detail.is_empty())
                                            .then_some(port.observed_detail.as_str()),
                                    )
                                };
                                if let Some(rule) = lifted_opt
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
                            // Preserve already-confirmed violations (replacing any unconfirmed re-discovery of the same ID).
                            for (cid, cv) in &confirmed_by_id {
                                if let Some(existing) =
                                    next_analysis.violations.iter_mut().find(|x| &x.id == cid)
                                {
                                    *existing = cv.clone();
                                } else {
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

            if emit_replay_dir.is_some() || run_replay {
                per_type_opts.replay_guidance = build_control_guidance(fsm, &analysis);
                let (dir, is_temp) = if let Some(ref d) = emit_replay_dir {
                    (d.clone(), false)
                } else {
                    (
                        env::temp_dir().join(format!(
                            "ilvm_replay_{}_{}",
                            std::process::id(),
                            fsm.module_name
                        )),
                        true,
                    )
                };
                if let Err(e) = fs::create_dir_all(&dir) {
                    eprintln!("error: cannot create replay dir '{}': {e}", dir.display());
                    return ExitCode::FAILURE;
                }
                let harness = emit_replay_harness(fsm, &per_type_opts);
                let dest = dir.join(&harness.file_name);
                if let Err(e) = fs::write(&dest, &harness.content) {
                    eprintln!("error: failed to write '{}': {e}", dest.display());
                    return ExitCode::FAILURE;
                }
                if !is_temp {
                    let spec_dest = dir.join(format!("{}.ilvm", fsm.module_name));
                    let _ = fs::write(&spec_dest, &fsm.ilvm_source);
                    if !json_output {
                        println!("  emitted_stateless_replay: {}", dest.display());
                    }
                }
                if run_replay {
                    let rep = run_live_replay_harness(
                        fsm.language,
                        &dest,
                        &resolved_file,
                        disable_v06_cegar,
                    );
                    let jsonl_path = if !is_temp
                        && let Ok(ir) = compile_source(&fsm.ilvm_source)
                    {
                        write_replay_jsonl_if_dir(&dir, &fsm.module_name, &ir, &rep)
                    } else {
                        None
                    };
                    let guided_flag = if rep.guided { 1 } else { 0 };
                    match rep.status {
                        ReplayRunStatus::Violation(ref msg) => {
                            any_blocking = true;
                            let trace_note = jsonl_path
                                .as_ref()
                                .map(|p| format!(" trace_jsonl={}", p.display()))
                                .unwrap_or_default();
                            replay_notes.push(format!(
                                "[REPLAY-VIOLATION] `{}` ({}, guided={guided_flag}, seed={}, runs={}, states={}, targets={}/{}): {msg}{trace_note}",
                                fsm.type_name,
                                rep.runner_desc,
                                rep.seed,
                                rep.runs,
                                rep.concrete_states,
                                rep.covered_targets,
                                rep.target_states,
                            ));
                            for line in rep.human_trace.iter().take(16) {
                                replay_notes.push(format!("    {line}"));
                            }
                        }
                        ReplayRunStatus::Ok => {
                            let trace_note = jsonl_path
                                .as_ref()
                                .map(|p| format!(" trace_jsonl={}", p.display()))
                                .unwrap_or_default();
                            replay_notes.push(format!(
                                "[REPLAY-OK] `{}` ({}, guided={guided_flag}, seed={}, runs={}, steps={}, states={}, targets={}/{}){trace_note}",
                                fsm.type_name,
                                rep.runner_desc,
                                rep.seed,
                                rep.runs,
                                rep.steps,
                                rep.concrete_states,
                                rep.covered_targets,
                                rep.target_states,
                            ));
                        }
                        ReplayRunStatus::Error(ref err) => {
                            replay_notes.push(format!(
                                "[REPLAY-ERROR] `{}` ({}): {err}",
                                fsm.type_name, rep.runner_desc
                            ));
                        }
                    }
                }
                if is_temp {
                    let _ = fs::remove_dir_all(&dir);
                }
            }
        }

        if analysis.has_blocking_violations() {
            any_blocking = true;
        }

        if !json_output && !sarif_output {
            for note in &cegar_refuted_notes {
                println!("  [CEGAR-REFUTED] {note}");
            }
            for note in &cegar_inconclusive_notes {
                println!("  [CEGAR-INCONCLUSIVE] {note}");
            }
            for note in &replay_notes {
                println!("  {note}");
            }
        }

        if sarif_output {
            for v in &analysis.violations {
                let code = v.kind.as_str();
                let rule_id = format!("ILVM/{code}");
                let level = if is_blocking_lint_kind(v.kind) {
                    SarifLevel::Error
                } else {
                    SarifLevel::Warning
                };
                sarif_builder.ensure_rule(SarifRule {
                    id: rule_id.clone(),
                    name: rule_name_from_code(code),
                    short_description: format!("ILVM FSM formal check: {code}"),
                    full_description: v.fix_hint.clone(),
                    default_level: level,
                    tags: vec![
                        "state-machine".to_string(),
                        "formal-verification".to_string(),
                        fsm.language.as_str().to_string(),
                    ],
                });
                let fp = canonical_fingerprint(&fsm.type_name, code, &v.id);
                let trace_str = if v.trace.is_empty() {
                    String::new()
                } else {
                    let steps: Vec<String> = v
                        .trace
                        .iter()
                        .take(8)
                        .map(|s| format!("{} => {}", s.event, s.state_summary))
                        .collect();
                    format!(" Counterexample: {}", steps.join(" | "))
                };
                sarif_builder.push_result(SarifResult {
                    rule_id,
                    level,
                    message: format!(
                        "`{}` [{} | {}] {}: {} Hint: {}{trace_str}",
                        fsm.type_name,
                        code,
                        v.confidence.as_str(),
                        v.id,
                        v.message,
                        v.fix_hint
                    ),
                    uri: fsm.file.clone(),
                    start_line: fsm.line,
                    fingerprint: fp,
                });
            }
        } else if json_output {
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

    if sarif_output {
        print!("{}", sarif_builder.to_json());
    } else if json_output {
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


#[allow(clippy::too_many_arguments)]
pub(crate) fn run_fsm_check_pair_mode(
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

pub(crate) fn run_fsm_suggest_invariants_mode(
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

pub(crate) fn print_invariant_gap_text(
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
