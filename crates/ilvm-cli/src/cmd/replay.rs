//! Live 5-Language Stateless Replay Runner & `ilvm trace check`/`cov` JSONL Export Bridge (Issue #7).

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use ilvm_core::ir::IrModule;
use ilvm_core::trace_check::validate_jsonl_trace;
use ilvm_scan::model::Language;

use super::cegar::{
    cegar_timeout, discover_java_bins, discover_js_env_with_options,
    discover_python_env_with_options, extract_concise_error, find_ancestor_file,
    run_command_with_timeout,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ReplayRunStatus {
    Ok,
    Violation(String),
    Error(String),
}

#[derive(Debug, Clone)]
pub(crate) struct ReplayRunReport {
    pub status: ReplayRunStatus,
    pub runs: usize,
    pub steps: usize,
    pub concrete_states: usize,
    pub target_states: usize,
    pub covered_targets: usize,
    pub seed: u64,
    pub guided: bool,
    pub runner_desc: String,
    pub human_trace: Vec<String>,
    pub raw_step_lines: Vec<String>,
    pub raw_trace_lines: Vec<String>,
}

fn parse_replay_stdout(stdout: &str, runner_desc: String) -> Option<ReplayRunReport> {
    let mut verdict_line: Option<&str> = None;
    let mut human_trace = Vec::new();
    let mut raw_step_lines = Vec::new();
    let mut raw_trace_lines = Vec::new();

    for line in stdout.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("ILVM_REPLAY_VERDICT ") {
            verdict_line = Some(rest);
        } else if let Some(rest) = trimmed.strip_prefix("ILVM_REPLAY_TRACE_STEP ") {
            raw_step_lines.push(rest.trim().to_string());
        } else if let Some(rest) = trimmed.strip_prefix("ILVM_REPLAY_TRACE_LINE ") {
            raw_trace_lines.push(rest.trim().to_string());
        } else if line.starts_with("  ")
            && line.contains(". ")
            && line.contains("=>")
        {
            human_trace.push(trimmed.to_string());
        }
    }

    let rest = verdict_line?;
    let (head, msg) = match rest.split_once(" msg=") {
        Some((h, m)) => (h, Some(m.trim().to_string())),
        None => (rest, None),
    };

    let mut status_str = "";
    let mut runs = 0usize;
    let mut steps = 0usize;
    let mut concrete_states = 0usize;
    let mut target_states = 0usize;
    let mut covered_targets = 0usize;
    let mut seed = 0u64;
    let mut guided = true;

    for tok in head.split_whitespace() {
        if let Some(v) = tok.strip_prefix("status=") {
            status_str = v;
        } else if let Some(v) = tok.strip_prefix("runs=") {
            runs = v.parse().unwrap_or(0);
        } else if let Some(v) = tok.strip_prefix("steps=") {
            steps = v.parse().unwrap_or(0);
        } else if let Some(v) = tok.strip_prefix("states=") {
            concrete_states = v.parse().unwrap_or(0);
        } else if let Some(v) = tok.strip_prefix("target_states=") {
            target_states = v.parse().unwrap_or(0);
        } else if let Some(v) = tok.strip_prefix("covered_targets=") {
            covered_targets = v.parse().unwrap_or(0);
        } else if let Some(v) = tok.strip_prefix("seed=") {
            seed = v.parse().unwrap_or(0);
        } else if let Some(v) = tok.strip_prefix("guided=") {
            guided = v != "0";
        }
    }

    let status = match status_str {
        "VIOLATION" => ReplayRunStatus::Violation(msg.unwrap_or_else(|| "violation".to_string())),
        "OK" => ReplayRunStatus::Ok,
        other => ReplayRunStatus::Error(format!("unexpected replay status '{other}'")),
    };

    Some(ReplayRunReport {
        status,
        runs,
        steps,
        concrete_states,
        target_states,
        covered_targets,
        seed,
        guided,
        runner_desc,
        human_trace,
        raw_step_lines,
        raw_trace_lines,
    })
}

fn error_report(runner_desc: String, msg: String) -> ReplayRunReport {
    ReplayRunReport {
        status: ReplayRunStatus::Error(msg),
        runs: 0,
        steps: 0,
        concrete_states: 0,
        target_states: 0,
        covered_targets: 0,
        seed: 0,
        guided: true,
        runner_desc,
        human_trace: Vec::new(),
        raw_step_lines: Vec::new(),
        raw_trace_lines: Vec::new(),
    }
}

/// Execute an emitted stateless replay harness live across Rust, TypeScript/JS, Python, Go, or Java.
pub(crate) fn run_live_replay_harness(
    lang: Language,
    replay_file: &Path,
    source_file: &Path,
    disable_v06_cegar: bool,
) -> ReplayRunReport {
    let timeout = cegar_timeout();
    match lang {
        Language::Rust => {
            let bin = replay_file.with_extension(if cfg!(windows) {
                "exe"
            } else {
                "replay_bin"
            });
            let Some(replay_s) = replay_file.to_str() else {
                return error_report("rustc".to_string(), "non-UTF-8 replay path".to_string());
            };
            let Some(bin_s) = bin.to_str() else {
                return error_report("rustc".to_string(), "non-UTF-8 binary path".to_string());
            };
            let compiled = match Command::new("rustc")
                .args(["--edition", "2021", replay_s, "-o", bin_s])
                .output()
            {
                Ok(out) => out,
                Err(e) => {
                    return error_report("rustc".to_string(), format!("failed to invoke rustc: {e}"));
                }
            };
            if !compiled.status.success() {
                let _ = fs::remove_file(&bin);
                let err = extract_concise_error(
                    &String::from_utf8_lossy(&compiled.stderr),
                    &String::from_utf8_lossy(&compiled.stdout),
                );
                return error_report("rustc".to_string(), err);
            }
            let mut cmd = Command::new(&bin);
            let ran = run_command_with_timeout(&mut cmd, timeout);
            let _ = fs::remove_file(&bin);
            let ran = match ran {
                Ok(Some(out)) => out,
                Ok(None) => {
                    return error_report(
                        "rustc".to_string(),
                        format!("compiled Rust replay timed out after {}s", timeout.as_secs()),
                    );
                }
                Err(e) => {
                    return error_report(
                        "rustc".to_string(),
                        format!("failed to execute Rust replay binary: {e}"),
                    );
                }
            };
            let stdout = String::from_utf8_lossy(&ran.stdout);
            if let Some(rep) = parse_replay_stdout(&stdout, "rustc".to_string()) {
                rep
            } else {
                let err = extract_concise_error(&String::from_utf8_lossy(&ran.stderr), &stdout);
                error_report("rustc".to_string(), err)
            }
        }
        Language::TypeScript => {
            let (runner_bin, runner_args, node_modules, pkg_root) =
                discover_js_env_with_options(source_file, disable_v06_cegar);
            let runner_desc = if runner_args.is_empty() {
                runner_bin.display().to_string()
            } else {
                format!("{} {}", runner_bin.display(), runner_args.join(" "))
            };
            let mut cmd = Command::new(&runner_bin);
            cmd.args(&runner_args).arg(replay_file);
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
            let ran = match run_command_with_timeout(&mut cmd, timeout) {
                Ok(Some(out)) => out,
                Ok(None) => {
                    return error_report(
                        runner_desc,
                        format!("JS/TS replay timed out after {}s", timeout.as_secs()),
                    );
                }
                Err(e) => {
                    return error_report(runner_desc, format!("failed to spawn JS/TS runner: {e}"));
                }
            };
            let stdout = String::from_utf8_lossy(&ran.stdout);
            if let Some(rep) = parse_replay_stdout(&stdout, runner_desc.clone()) {
                rep
            } else {
                let err = extract_concise_error(&String::from_utf8_lossy(&ran.stderr), &stdout);
                error_report(runner_desc, err)
            }
        }
        Language::Python => {
            let (python_bin, mut py_paths) =
                discover_python_env_with_options(source_file, disable_v06_cegar);
            let runner_desc = python_bin.display().to_string();
            let mut cmd = Command::new(&python_bin);
            cmd.arg(replay_file);
            if !py_paths.is_empty() {
                if let Some(existing) = env::var_os("PYTHONPATH") {
                    py_paths.extend(env::split_paths(&existing));
                }
                if let Ok(joined) = env::join_paths(py_paths) {
                    cmd.env("PYTHONPATH", joined);
                }
            }
            let ran = match run_command_with_timeout(&mut cmd, timeout) {
                Ok(Some(out)) => out,
                Ok(None) => {
                    return error_report(
                        runner_desc,
                        format!("Python replay timed out after {}s", timeout.as_secs()),
                    );
                }
                Err(e) => {
                    return error_report(
                        runner_desc,
                        format!("failed to spawn Python interpreter: {e}"),
                    );
                }
            };
            let stdout = String::from_utf8_lossy(&ran.stdout);
            if let Some(rep) = parse_replay_stdout(&stdout, runner_desc.clone()) {
                rep
            } else {
                let err = extract_concise_error(&String::from_utf8_lossy(&ran.stderr), &stdout);
                error_report(runner_desc, err)
            }
        }
        Language::Go => {
            let go_bin = env::var("ILVM_CEGAR_GO").unwrap_or_else(|_| "go".to_string());
            let runner_desc = format!("{go_bin} test");
            let work_dir = source_file
                .parent()
                .unwrap_or_else(|| Path::new("."))
                .to_path_buf();
            let temp_test = work_dir.join(
                replay_file
                    .file_name()
                    .unwrap_or_else(|| std::ffi::OsStr::new("ilvm_replay_test.go")),
            );
            let copied = temp_test != replay_file;
            if copied && let Err(e) = fs::copy(replay_file, &temp_test) {
                return error_report(runner_desc, format!("failed to stage Go replay test: {e}"));
            }
            let staged_go_mod = if find_ancestor_file(source_file, "go.mod").is_none()
                && !work_dir.join("go.mod").exists()
            {
                let gm = work_dir.join("go.mod");
                if fs::write(&gm, "module ilvm_replay_standalone\n\ngo 1.21\n").is_ok() {
                    Some(gm)
                } else {
                    None
                }
            } else {
                None
            };
            let mut cmd = Command::new(&go_bin);
            cmd.args(["test", "-v", "-run", "TestIlvmReplay"])
                .current_dir(&work_dir);
            let ran = run_command_with_timeout(&mut cmd, timeout);
            if copied {
                let _ = fs::remove_file(&temp_test);
            }
            if let Some(gm) = staged_go_mod {
                let _ = fs::remove_file(gm);
            }
            let ran = match ran {
                Ok(Some(out)) => out,
                Ok(None) => {
                    return error_report(
                        runner_desc,
                        format!("Go replay test timed out after {}s", timeout.as_secs()),
                    );
                }
                Err(e) => {
                    return error_report(
                        runner_desc,
                        format!("failed to invoke Go toolchain (`{go_bin}`): {e}"),
                    );
                }
            };
            let stdout = String::from_utf8_lossy(&ran.stdout);
            if let Some(rep) = parse_replay_stdout(&stdout, runner_desc.clone()) {
                rep
            } else {
                let err = extract_concise_error(&String::from_utf8_lossy(&ran.stderr), &stdout);
                error_report(runner_desc, err)
            }
        }
        Language::Java => {
            let (javac_bin, java_bin) = discover_java_bins(disable_v06_cegar);
            let runner_desc = format!("{javac_bin} + {java_bin}");
            let src_clean = super::clean_tool_path(source_file);
            let replay_clean = super::clean_tool_path(replay_file);
            let out_dir = replay_clean
                .parent()
                .unwrap_or_else(|| Path::new("."))
                .join("ilvm_java_replay_classes");
            let _ = fs::create_dir_all(&out_dir);
            let compiled = match Command::new(&javac_bin)
                .args([
                    "-d",
                    out_dir.to_str().unwrap_or("."),
                    src_clean.to_str().unwrap_or_default(),
                    replay_clean.to_str().unwrap_or_default(),
                ])
                .output()
            {
                Ok(out) => out,
                Err(e) => {
                    let _ = fs::remove_dir_all(&out_dir);
                    return error_report(runner_desc, format!("failed to invoke `{javac_bin}`: {e}"));
                }
            };
            if !compiled.status.success() {
                let _ = fs::remove_dir_all(&out_dir);
                let err = extract_concise_error(
                    &String::from_utf8_lossy(&compiled.stderr),
                    &String::from_utf8_lossy(&compiled.stdout),
                );
                return error_report(runner_desc, err);
            }
            let main_cls = replay_file
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or_default();
            let mut cmd = Command::new(&java_bin);
            cmd.args(["-ea", "-cp", out_dir.to_str().unwrap_or("."), main_cls]);
            let ran = run_command_with_timeout(&mut cmd, timeout);
            let _ = fs::remove_dir_all(&out_dir);
            let ran = match ran {
                Ok(Some(out)) => out,
                Ok(None) => {
                    return error_report(
                        runner_desc,
                        format!("Java replay timed out after {}s", timeout.as_secs()),
                    );
                }
                Err(e) => {
                    return error_report(runner_desc, format!("failed to invoke `{java_bin}`: {e}"));
                }
            };
            let stdout = String::from_utf8_lossy(&ran.stdout);
            if let Some(rep) = parse_replay_stdout(&stdout, runner_desc.clone()) {
                rep
            } else {
                let err = extract_concise_error(&String::from_utf8_lossy(&ran.stderr), &stdout);
                error_report(runner_desc, err)
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Symbolic Alignment: Concrete Replay Steps -> `ilvm trace check`/`cov` JSONL
// ---------------------------------------------------------------------------

struct ParsedStep {
    flow: String,
    label: String,
    fault: bool,
    cancelled: bool,
    expect_state: BTreeMap<String, String>,
}

fn parse_step_json_line(line: &str) -> Option<ParsedStep> {
    let flow = extract_json_str_field(line, "\"flow\":\"")?;
    let label = extract_json_str_field(line, "\"label\":\"").unwrap_or_default();
    let fault = line.contains("\"fault\":true");
    let cancelled = line.contains("\"cancelled\":true");
    let mut expect_state = BTreeMap::new();
    if let Some((_, tail)) = line.split_once("\"expect_state\":{")
        && let Some((inner, _)) = tail.split_once('}')
    {
        for pair in inner.split(',') {
            let Some((k_raw, v_raw)) = pair.split_once(':') else {
                continue;
            };
            let k = k_raw.trim().trim_matches('"').to_string();
            let v = v_raw.trim().trim_matches('"').to_string();
            if !k.is_empty() {
                expect_state.insert(k, v);
            }
        }
    }
    Some(ParsedStep {
        flow,
        label,
        fault,
        cancelled,
        expect_state,
    })
}

fn extract_json_str_field(line: &str, prefix: &str) -> Option<String> {
    let start = line.find(prefix)? + prefix.len();
    let rest = &line[start..];
    let mut out = String::new();
    let mut escaped = false;
    for ch in rest.chars() {
        if escaped {
            out.push(ch);
            escaped = false;
        } else if ch == '\\' {
            escaped = true;
        } else if ch == '"' {
            return Some(out);
        } else {
            out.push(ch);
        }
    }
    None
}

fn parse_summary_fields(summary: &str) -> (BTreeMap<String, String>, Option<String>) {
    let mut fields = BTreeMap::new();
    let mut pending_effect = None;
    for part in summary.split(", ") {
        if let Some(at_val) = part.strip_prefix("at=") {
            if at_val != "Idle"
                && let Some(l) = at_val.find('(')
                && let Some(r) = at_val[l + 1..].find(')')
            {
                pending_effect = Some(at_val[l + 1..l + 1 + r].to_string());
            }
        } else if let Some((k, v)) = part.split_once('=') {
            fields.insert(k.trim().to_string(), v.trim().to_string());
        }
    }
    (fields, pending_effect)
}

fn state_match_score(spec_fields: &BTreeMap<String, String>, obs: &BTreeMap<String, String>) -> usize {
    obs.iter()
        .filter(|(k, v)| {
            spec_fields
                .get(*k)
                .is_some_and(|sv| sv.eq_ignore_ascii_case(v))
        })
        .count()
}

/// Symbolically align concrete replay steps against `ir` so the exported JSONL file is
/// strictly schema-valid for both `ilvm trace check` and `ilvm trace cov`.
pub(crate) fn align_replay_steps_to_ilvm_jsonl(
    ir: &IrModule,
    raw_step_lines: &[String],
    raw_trace_lines: &[String],
    header_comment: &str,
) -> String {
    let mut out_lines: Vec<String> = Vec::new();
    if !header_comment.is_empty() {
        out_lines.push(format!("// {header_comment}"));
    }

    let parsed: Vec<ParsedStep> = raw_step_lines
        .iter()
        .filter_map(|l| parse_step_json_line(l))
        .collect();
    if parsed.is_empty() {
        for l in raw_trace_lines {
            out_lines.push(l.clone());
        }
        return out_lines.join("\n") + "\n";
    }

    let mut accepted_events: Vec<String> = Vec::new();
    for step in &parsed {
        if step.flow.is_empty() {
            if !step.label.is_empty() {
                accepted_events.push(format!("// data-plane call: {}", step.label));
            }
            continue;
        }
        let Some(flow) = ir.flows.iter().find(|f| f.name == step.flow) else {
            if !step.label.is_empty() {
                accepted_events.push(format!("// data-plane call: {}", step.label));
            }
            continue;
        };
        let n_params = flow.params.len();
        let arg_combos: Vec<String> = if n_params == 0 {
            vec!["{}".to_string()]
        } else if n_params <= 4 {
            let mut combos = Vec::with_capacity(1usize << n_params);
            for mask in 0..(1usize << n_params) {
                let entries: Vec<String> = flow
                    .params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| {
                        let b = (mask & (1 << i)) != 0;
                        format!("\"{}\":{}", p.name, b)
                    })
                    .collect();
                combos.push(format!("{{{}}}", entries.join(",")));
            }
            combos
        } else {
            let all_false = flow
                .params
                .iter()
                .map(|p| format!("\"{}\":false", p.name))
                .collect::<Vec<_>>()
                .join(",");
            let all_true = flow
                .params
                .iter()
                .map(|p| format!("\"{}\":true", p.name))
                .collect::<Vec<_>>()
                .join(",");
            vec![format!("{{{all_false}}}"), format!("{{{all_true}}}")]
        };

        let preferred_outcomes: Vec<&str> = if step.cancelled {
            vec!["effect_ambiguous", "effect_rejected", "effect_ok"]
        } else if step.fault {
            vec!["effect_rejected", "effect_ok", "effect_ambiguous"]
        } else {
            vec!["effect_ok", "effect_rejected", "effect_ambiguous"]
        };

        let mut best_valid: Option<(usize, Vec<String>)> = None;
        let mut best_inv_violation: Option<Vec<String>> = None;

        for args_json in &arg_combos {
            for &eff_kind in &preferred_outcomes {
                let mut step_events = vec![format!(
                    "{{\"kind\":\"start\",\"flow\":\"{}\",\"args\":{args_json}}}",
                    flow.name
                )];
                let mut candidate_full = accepted_events.clone();
                candidate_full.extend(step_events.iter().cloned());

                // Drive any pending checkpoints to Idle (bounded at 8 checkpoints per flow).
                let mut guard = 0usize;
                let mut valid_step = false;
                let mut inv_viol = false;
                let mut final_fields = BTreeMap::new();
                while guard < 8 {
                    guard += 1;
                    let text = candidate_full.join("\n");
                    let Ok(rep) = validate_jsonl_trace(ir, &text) else {
                        break;
                    };
                    if let Some(err) = rep.failure {
                        if err.code == "E_TRACE_INVARIANT" {
                            inv_viol = true;
                        }
                        break;
                    }
                    let (flds, pending_eff) = parse_summary_fields(&rep.final_state_summary);
                    if let Some(eff_name) = pending_eff {
                        let eff_line = if eff_kind == "effect_ambiguous" {
                            format!(
                                "{{\"kind\":\"effect_ambiguous\",\"effect\":\"{eff_name}\",\"applied\":false}}"
                            )
                        } else {
                            format!("{{\"kind\":\"{eff_kind}\",\"effect\":\"{eff_name}\"}}")
                        };
                        step_events.push(eff_line.clone());
                        candidate_full.push(eff_line);
                    } else {
                        valid_step = true;
                        final_fields = flds;
                        break;
                    }
                }

                if valid_step {
                    let score = state_match_score(&final_fields, &step.expect_state);
                    let replace = match &best_valid {
                        None => true,
                        Some((best_score, _)) => score > *best_score,
                    };
                    if replace {
                        best_valid = Some((score, step_events));
                    }
                    if score == step.expect_state.len() && !step.expect_state.is_empty() {
                        break;
                    }
                } else if inv_viol && best_inv_violation.is_none() {
                    best_inv_violation = Some(step_events);
                }
            }
        }

        if let Some((_, chosen)) = best_valid {
            accepted_events.extend(chosen);
        } else if let Some(viol_ev) = best_inv_violation {
            accepted_events.extend(viol_ev);
            break;
        }
    }

    out_lines.extend(accepted_events);
    out_lines.join("\n") + "\n"
}

pub(crate) fn write_replay_jsonl_if_dir(
    dir: &Path,
    module_name: &str,
    ir: &IrModule,
    rep: &ReplayRunReport,
) -> Option<PathBuf> {
    let suffix = match rep.status {
        ReplayRunStatus::Violation(_) => "failing",
        _ => "trace",
    };
    let header = match &rep.status {
        ReplayRunStatus::Violation(msg) => format!(
            "ILVM Replay Counterexample: module={module_name} seed={} guided={} runs={} states={} violation={msg}",
            rep.seed,
            if rep.guided { 1 } else { 0 },
            rep.runs,
            rep.concrete_states
        ),
        _ => format!(
            "ILVM Replay Coverage Trace: module={module_name} seed={} guided={} runs={} states={}",
            rep.seed,
            if rep.guided { 1 } else { 0 },
            rep.runs,
            rep.concrete_states
        ),
    };
    let jsonl = align_replay_steps_to_ilvm_jsonl(
        ir,
        &rep.raw_step_lines,
        &rep.raw_trace_lines,
        &header,
    );
    let dest = dir.join(format!("{module_name}_{suffix}.jsonl"));
    fs::write(&dest, jsonl).ok().map(|()| dest)
}
