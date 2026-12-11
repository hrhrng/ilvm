use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use super::cegar::run_live_cegar_harness_with_options;
use super::sarif::{SarifLevel, SarifLogBuilder, SarifResult, SarifRule, rule_name_from_code};
use super::{json_escape_cli, load_workspace_sources, read_src};
use crate::diff_gate_v1;
use ilvm_core::contract_diff::{
    ContractDiffConfig, ContractDiffReport, analyze_contract_diff, canonical_fingerprint,
    format_contract_diff_json, format_seam_review_card,
};
use ilvm_core::graph_lint::{GraphLintConfig, format_graph_analysis_json};
use ilvm_core::invariant_gap::{InvariantGapConfig, find_broken_base_inferred_contracts};
use ilvm_core::ledger_ilvm::parse_and_validate_ledger;
use ilvm_core::lint_graph_source;
use ilvm_scan::detect_language;
use ilvm_scan::extract::{
    ExtractedFsm, extract_fsm_from_sources_with_options,
    extract_stateful_fsms_for_files_with_options, inject_cli_invariants,
};
use ilvm_scan::model::ScanOptions;
use ilvm_scan::repro::{
    ReproEmitOptions, ReproTraceInputStep, ReproViolationPlan, emit_repro_harness,
};

pub(crate) fn canonical_diff_violation_id(
    kind: ilvm_core::graph_lint::GraphLintKind,
    id: &str,
) -> String {
    match kind {
        ilvm_core::graph_lint::GraphLintKind::Deadlock if id.starts_with("DEADLOCK_S") => {
            "DEADLOCK".to_string()
        }
        ilvm_core::graph_lint::GraphLintKind::LivelockTrap if id.starts_with("LIVELOCK_TRAP") => {
            "LIVELOCK_TRAP".to_string()
        }
        _ => id.to_string(),
    }
}

pub(crate) fn is_blocking_lint_kind(kind: ilvm_core::graph_lint::GraphLintKind) -> bool {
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
pub(crate) struct DiffViolationEntry {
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

pub(crate) struct DiffBaseWorkspace {
    sources: Vec<(String, String)>,
    changed_files: Option<BTreeSet<String>>,
}

pub(crate) fn load_diff_base_workspace(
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
            return Err(format!("cannot resolve repo-relative path for '{target}'"));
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

fn extract_and_inject_fsms_scoped(
    loaded: &[(String, String)],
    target_type: Option<&str>,
    target_files: Option<&BTreeSet<String>>,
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
        extract_stateful_fsms_for_files_with_options(refs, target_files, scan_opts)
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

/// Drive the self-hosted `diff_gate_v1` core (`spec/diff_gate.ilvm`, `INV-ILVM-43`)
/// with Online Runtime Verification (`OnViolation::FailFast`).
pub(crate) fn drive_diff_gate_verified<P: diff_gate_v1::DiffGateStatePort>(
    machine: &mut diff_gate_v1::Machine,
    start: diff_gate_v1::Input,
    port: &mut P,
) -> Result<Option<Result<(), &'static str>>, &'static str> {
    let mut pending: Option<diff_gate_v1::Effect> = None;
    let mut fin = machine.observe(
        start,
        diff_gate_v1::OnViolation::FailFast,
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
        if steps >= 32 {
            return Err("max_steps exceeded");
        }
        steps += 1;
        let outcome = port.execute(eff, &mut machine.state);
        fin = machine.observe(
            diff_gate_v1::Input::Resume(outcome),
            diff_gate_v1::OnViolation::FailFast,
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

type DiffViolKey = (String, ilvm_core::graph_lint::GraphLintKind, String);
type DiffModelEntry = (
    ilvm_core::ir::IrModule,
    ilvm_core::graph_lint::StateGraphAnalysis,
    ExtractedFsm,
);

/// Thin Port adapter isolating impure CLI/Git/FS/CEGAR I/O from the formally verified,
/// self-hosted `crates/ilvm-cli/src/diff_gate_v1/` pure decision core (`INV-ILVM-43`).
struct CliDiffGatePort<'a> {
    target: &'a str,
    diff_base: &'a str,
    head_loaded: &'a [(String, String)],
    target_type: Option<&'a str>,
    scan_opts: ScanOptions,
    cli_invariants: &'a [String],
    ledger_path: Option<&'a str>,
    verify_repro: bool,
    disable_diff_inferred_contracts: bool,
    replay_opts: &'a ReproEmitOptions,
    cfg: &'a GraphLintConfig,
    json_output: bool,

    // Accumulated stage outputs (populated only in the strict sequence enforced by `diff_gate_v1`)
    fault_lines: Vec<String>,
    exemptions: BTreeMap<String, String>,
    base_loaded: Vec<(String, String)>,
    zero_changed_files: bool,
    head_fsms: Vec<ExtractedFsm>,
    base_viols: BTreeMap<DiffViolKey, (String, ilvm_core::graph_lint::GraphLintViolation)>,
    base_models: BTreeMap<String, DiffModelEntry>,
    head_viols: BTreeMap<DiffViolKey, (String, ilvm_core::graph_lint::GraphLintViolation)>,
    head_models: BTreeMap<String, DiffModelEntry>,
    head_json_entries: Vec<String>,
    contract_diffs: Vec<ContractDiffReport>,
    new_entries: Vec<DiffViolationEntry>,
    fixed_entries: Vec<DiffViolationEntry>,
    pre_existing_entries: Vec<DiffViolationEntry>,
    any_violation_exempted: bool,
    bidirectional_vacuous_failures: Vec<String>,
}

impl<'a> diff_gate_v1::DiffGateStatePort for CliDiffGatePort<'a> {
    fn execute(
        &mut self,
        effect: diff_gate_v1::Effect,
        state: &mut diff_gate_v1::DiffGateState,
    ) -> diff_gate_v1::EffectOutcome {
        match effect {
            diff_gate_v1::Effect::PrepareDiffContext => {
                let DiffBaseWorkspace {
                    sources: base_loaded,
                    changed_files: changed_files_opt,
                } = match load_diff_base_workspace(self.target, self.diff_base, self.head_loaded) {
                    Ok(v) => v,
                    Err(e) => {
                        self.fault_lines.push(format!("error: {e}"));
                        return diff_gate_v1::EffectOutcome::Rejected;
                    }
                };
                self.base_loaded = base_loaded;

                // In directory git-diff mode (without explicit --type), scope extraction strictly
                // to changed files before scanning/parsing the full workspace.
                let norm_changed_opt: Option<BTreeSet<String>> = if self.target_type.is_none() {
                    if let Some(ref changed) = changed_files_opt {
                        if changed.is_empty() {
                            self.zero_changed_files = true;
                            self.head_fsms.clear();
                            state.context_verified = true;
                            return diff_gate_v1::EffectOutcome::PrepareDiffContextOk;
                        }
                        Some(
                            changed
                                .iter()
                                .map(|p| p.replace('\\', "/").trim_start_matches("./").to_string())
                                .collect(),
                        )
                    } else {
                        None
                    }
                } else {
                    None
                };

                let mut head_fsms = match extract_and_inject_fsms_scoped(
                    self.head_loaded,
                    self.target_type,
                    norm_changed_opt.as_ref(),
                    self.scan_opts,
                    self.cli_invariants,
                    false,
                ) {
                    Ok(v) => v,
                    Err(e) => {
                        self.fault_lines.push(format!("error: {e}"));
                        return diff_gate_v1::EffectOutcome::Rejected;
                    }
                };
                let mut base_fsms = match extract_and_inject_fsms_scoped(
                    &self.base_loaded,
                    self.target_type,
                    norm_changed_opt.as_ref(),
                    self.scan_opts,
                    self.cli_invariants,
                    true,
                ) {
                    Ok(v) => v,
                    Err(e) => {
                        self.fault_lines.push(format!("error: {e}"));
                        return diff_gate_v1::EffectOutcome::Rejected;
                    }
                };

                if let Some(ref norm_changed) = norm_changed_opt {
                    head_fsms.retain(|f| {
                        let nf = f
                            .file
                            .replace('\\', "/")
                            .trim_start_matches("./")
                            .to_string();
                        norm_changed.contains(&nf)
                    });
                    base_fsms.retain(|f| {
                        let nf = f
                            .file
                            .replace('\\', "/")
                            .trim_start_matches("./")
                            .to_string();
                        norm_changed.contains(&nf)
                    });
                }

                for fsm in &base_fsms {
                    if let Ok((ir, analysis)) = lint_graph_source(&fsm.ilvm_source, self.cfg) {
                        for v in &analysis.violations {
                            let key = (
                                fsm.type_name.clone(),
                                v.kind,
                                canonical_diff_violation_id(v.kind, &v.id),
                            );
                            // Keep highest confidence (`Exact` > `Symbolic`) if multiple state-numbered entries collapse
                            self.base_viols
                                .entry(key)
                                .and_modify(|existing| {
                                    if matches!(
                                        v.confidence,
                                        ilvm_core::graph_lint::TraceConfidence::Exact
                                    ) {
                                        *existing = (fsm.file.clone(), v.clone());
                                    }
                                })
                                .or_insert((fsm.file.clone(), v.clone()));
                        }
                        self.base_models
                            .insert(fsm.type_name.clone(), (ir, analysis, fsm.clone()));
                    }
                }

                for fsm in &head_fsms {
                    match lint_graph_source(&fsm.ilvm_source, self.cfg) {
                        Ok((ir, analysis)) => {
                            if self.json_output {
                                self.head_json_entries
                                    .push(format_graph_analysis_json(&analysis));
                            }
                            for v in &analysis.violations {
                                let key = (
                                    fsm.type_name.clone(),
                                    v.kind,
                                    canonical_diff_violation_id(v.kind, &v.id),
                                );
                                self.head_viols
                                    .entry(key)
                                    .and_modify(|existing| {
                                        if matches!(
                                            v.confidence,
                                            ilvm_core::graph_lint::TraceConfidence::Exact
                                        ) {
                                            *existing = (fsm.file.clone(), v.clone());
                                        }
                                    })
                                    .or_insert((fsm.file.clone(), v.clone()));
                            }
                            self.head_models
                                .insert(fsm.type_name.clone(), (ir, analysis, fsm.clone()));
                        }
                        Err(diags) => {
                            let joined = diags
                                .iter()
                                .map(|d| d.to_string())
                                .collect::<Vec<_>>()
                                .join("; ");
                            if self.target_type.is_some()
                                && (!self.cli_invariants.is_empty()
                                    || !fsm.user_invariants.is_empty())
                            {
                                self.fault_lines.push(format!(
                                    "error: extracted `.ilvm` for `{}` failed validation: {joined}",
                                    fsm.type_name
                                ));
                                return diff_gate_v1::EffectOutcome::Rejected;
                            }
                        }
                    }
                }

                self.head_fsms = head_fsms;
                state.context_verified = true;
                diff_gate_v1::EffectOutcome::PrepareDiffContextOk
            }
            diff_gate_v1::Effect::ValidateExemptionLedger => {
                if let Some(lp) = self.ledger_path {
                    let Ok(lsrc) = read_src(lp) else {
                        return diff_gate_v1::EffectOutcome::Rejected;
                    };
                    match parse_and_validate_ledger(&lsrc, &[]) {
                        Ok(ledger) => {
                            self.exemptions = ledger.exemption_map();
                        }
                        Err(diags) => {
                            for d in diags {
                                self.fault_lines.push(format!("{d}"));
                            }
                            return diff_gate_v1::EffectOutcome::Rejected;
                        }
                    }
                } else {
                    self.exemptions.clear();
                }
                state.ledger_verified = true;
                diff_gate_v1::EffectOutcome::ValidateExemptionLedgerOk
            }
            diff_gate_v1::Effect::SealContractAnalysis => {
                // Formal Contract Monotonicity, Vacuity & Abstraction-Precision Analysis (`INV-ILVM-34`)
                let cdiff_cfg = ContractDiffConfig {
                    exemptions: self.exemptions.clone(),
                    ..ContractDiffConfig::default()
                };
                for (tname, (head_ir, head_analysis, _)) in &self.head_models {
                    if let Some((base_ir, base_analysis, _)) = self.base_models.get(tname) {
                        match analyze_contract_diff(
                            tname,
                            base_ir,
                            head_ir,
                            base_analysis,
                            head_analysis,
                            &cdiff_cfg,
                        ) {
                            Ok(rep) => self.contract_diffs.push(rep),
                            Err(diag) => {
                                self.fault_lines.push(format!(
                                    "error: contract monotonicity analysis failed for `{tname}`: {diag}"
                                ));
                                return diff_gate_v1::EffectOutcome::Ambiguous;
                            }
                        }
                    }
                }
                state.contracts_verified = true;
                diff_gate_v1::EffectOutcome::SealContractAnalysisOk
            }
            diff_gate_v1::Effect::ReadContractOutcome => {
                use ilvm_core::contract_diff::GuardRegressionKind;
                let mut has_weakening = false;
                let mut has_coverage = false;
                let mut has_exempted = false;
                for cd in &self.contract_diffs {
                    for g in &cd.regressions {
                        if g.exempted_by.is_some() {
                            has_exempted = true;
                            continue;
                        }
                        match g.kind {
                            GuardRegressionKind::ContractWeakened
                            | GuardRegressionKind::LivenessContractWeakened => {
                                has_weakening = true;
                            }
                            GuardRegressionKind::MutationScoreRegressed
                            | GuardRegressionKind::ExactToSymbolicPrecisionLoss
                            | GuardRegressionKind::TrackedFieldDropped
                            | GuardRegressionKind::FlowMadeUnreachable
                            | GuardRegressionKind::EffectCheckpointDropped => {
                                has_coverage = true;
                            }
                        }
                    }
                }
                let audit = if has_weakening {
                    diff_gate_v1::ContractAudit::ContractWeakened
                } else if has_coverage {
                    diff_gate_v1::ContractAudit::CoverageRegressed
                } else if has_exempted {
                    diff_gate_v1::ContractAudit::Exempted
                } else {
                    diff_gate_v1::ContractAudit::Preserved
                };
                diff_gate_v1::EffectOutcome::ReadContractOutcomeOk(audit)
            }
            diff_gate_v1::Effect::SealViolationAnalysis => {
                for (key, (file, hv)) in &self.head_viols {
                    let fp = canonical_fingerprint(&key.0, key.1.as_str(), &key.2);
                    let is_exempt = self.exemptions.contains_key(&fp);
                    let kind_blocking = is_blocking_lint_kind(hv.kind);
                    let is_blocking = kind_blocking && !is_exempt;
                    match self.base_viols.get(key) {
                        None => {
                            if kind_blocking && is_exempt {
                                self.any_violation_exempted = true;
                            }
                            self.new_entries.push(DiffViolationEntry {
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
                                    if kind_blocking && is_exempt {
                                        self.any_violation_exempted = true;
                                    }
                                    self.new_entries.push(DiffViolationEntry {
                                        type_name: key.0.clone(),
                                        file: file.clone(),
                                        kind: key.1,
                                        id: key.2.clone(),
                                        is_blocking,
                                        base_confidence: Some(Symbolic),
                                        head_confidence: Some(Exact),
                                        message: format!(
                                            "{} (upgraded SYMBOLIC -> EXACT)",
                                            hv.message
                                        ),
                                        fix_hint: hv.fix_hint.clone(),
                                        trace: hv.trace.clone(),
                                    });
                                }
                                (Exact, Symbolic) => {
                                    // `INV-ILVM-34`: EXACT -> SYMBOLIC is abstraction-precision loss, NEVER FIXED!
                                    // Tracked as blocking `VERIFICATION_COVERAGE_REGRESSED` inside `contract_diffs`.
                                    self.pre_existing_entries.push(DiffViolationEntry {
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
                                    self.pre_existing_entries.push(DiffViolationEntry {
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

                for (key, (file, bv)) in &self.base_viols {
                    if !self.head_viols.contains_key(key) {
                        self.fixed_entries.push(DiffViolationEntry {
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

                // Differential Base-Contract Regression Oracle (Issue #24):
                // Mine implicit relational safety contracts holding on 100% of reachable `base`
                // states and flag `head` whenever it strictly expands the 2-field projection
                // (`Proj(base) ⊂ Proj(head)`) along pre-existing reachable flows.
                if !self.disable_diff_inferred_contracts {
                    let gap_cfg = InvariantGapConfig {
                        max_states: self.cfg.max_states.min(4_096),
                        max_u64_bound: self.cfg.max_u64_bound,
                        max_concurrent_frames: self.cfg.max_concurrent_frames,
                        check_mutation_score: false,
                        ..InvariantGapConfig::default()
                    };
                    for (tname, (head_ir, _, head_fsm)) in &self.head_models {
                        let Some((base_ir, _, _)) = self.base_models.get(tname) else {
                            continue;
                        };
                        let Ok(broken) =
                            find_broken_base_inferred_contracts(base_ir, head_ir, &gap_cfg)
                        else {
                            continue;
                        };
                        for b in broken {
                            let id = format!("DIFF_BASE_INVARIANT({})", b.expr);
                            let fp = canonical_fingerprint(
                                tname,
                                ilvm_core::graph_lint::GraphLintKind::ContractDrift.as_str(),
                                &id,
                            );
                            let is_exempt = self.exemptions.contains_key(&fp);
                            if is_exempt {
                                self.any_violation_exempted = true;
                            }
                            let conf = if b.is_exact {
                                ilvm_core::graph_lint::TraceConfidence::Exact
                            } else {
                                ilvm_core::graph_lint::TraceConfidence::Symbolic
                            };
                            let extra = if b.co_broken_exprs.is_empty() {
                                String::new()
                            } else {
                                format!(" (also broke: {})", b.co_broken_exprs.join("; "))
                            };
                            self.new_entries.push(DiffViolationEntry {
                                type_name: tname.clone(),
                                file: head_fsm.file.clone(),
                                kind: ilvm_core::graph_lint::GraphLintKind::ContractDrift,
                                id,
                                is_blocking: !is_exempt,
                                base_confidence: None,
                                head_confidence: Some(conf),
                                message: format!(
                                    "head broke implicit base contract `{}`{extra}: {}",
                                    b.expr, b.rationale
                                ),
                                fix_hint: format!(
                                    "Preserve the base relational coupling `{}` across all paths (or lock it explicitly with `// @ilvm-invariant: {}`).",
                                    b.expr, b.expr
                                ),
                                trace: b.violating_trace,
                            });
                        }
                    }
                }

                // Bidirectional Non-Vacuous CEGAR Verification (`--verify-repro` paired with `--diff-base`):
                // For any concretizable FIXED violation, verify `base` reproduces CONFIRMED_REAL_BUG
                // (`M_base |/= phi`) and `head` passes (`M_head |= phi`).
                if self.verify_repro && !self.fixed_entries.is_empty() {
                    let base_src_map: BTreeMap<String, String> = self
                        .base_loaded
                        .iter()
                        .map(|(p, c)| (p.clone(), c.clone()))
                        .collect();
                    let head_src_map: BTreeMap<String, String> = self
                        .head_loaded
                        .iter()
                        .map(|(p, c)| (p.clone(), c.clone()))
                        .collect();
                    for fe in &self.fixed_entries {
                        if fe.trace.is_empty() {
                            continue;
                        }
                        let concretizable = if self.replay_opts.disable_v06_cegar {
                            matches!(
                                fe.kind,
                                ilvm_core::graph_lint::GraphLintKind::TerminalResurrection
                            ) || (matches!(
                                fe.kind,
                                ilvm_core::graph_lint::GraphLintKind::InvariantViolation
                            ) && (fe.id == "INV_TEARDOWN_CLEAN"
                                || fe.id.starts_with("INV_CANCEL_SAFE_")))
                        } else {
                            matches!(
                                fe.kind,
                                ilvm_core::graph_lint::GraphLintKind::TerminalResurrection
                                    | ilvm_core::graph_lint::GraphLintKind::InvariantViolation
                                    | ilvm_core::graph_lint::GraphLintKind::FaultBrokenInvariant
                            )
                        };
                        if !concretizable {
                            continue;
                        }
                        let (Some((_, _, base_fsm)), Some((_, _, head_fsm))) = (
                            self.base_models.get(&fe.type_name),
                            self.head_models.get(&fe.type_name),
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
                        if fs::write(&base_tmp, base_code).is_ok()
                            && fs::write(&head_tmp, head_code).is_ok()
                        {
                            let mut b_opts = self.replay_opts.clone();
                            b_opts.source_path = base_tmp.to_string_lossy().to_string();
                            b_opts.source_text = base_code.clone();
                            let mut h_opts = self.replay_opts.clone();
                            h_opts.source_path = head_tmp.to_string_lossy().to_string();
                            h_opts.source_text = head_code.clone();

                            let b_harness =
                                emit_repro_harness(base_fsm, std::slice::from_ref(&plan), &b_opts);
                            let h_harness =
                                emit_repro_harness(head_fsm, std::slice::from_ref(&plan), &h_opts);
                            let b_repro = tmp_dir.join(format!("base_{}", b_harness.file_name));
                            let h_repro = tmp_dir.join(format!("head_{}", h_harness.file_name));
                            if fs::write(&b_repro, &b_harness.content).is_ok()
                                && fs::write(&h_repro, &h_harness.content).is_ok()
                            {
                                let b_run = run_live_cegar_harness_with_options(
                                    base_fsm.language,
                                    &b_repro,
                                    &base_tmp,
                                    self.replay_opts.disable_v06_cegar,
                                );
                                let h_run = run_live_cegar_harness_with_options(
                                    head_fsm.language,
                                    &h_repro,
                                    &head_tmp,
                                    self.replay_opts.disable_v06_cegar,
                                );
                                if let (Some(bv), Some(hv)) = (b_run.verdicts, h_run.verdicts) {
                                    let base_verdict = bv.get(&fe.id).map(|(v, _)| v.as_str());
                                    let head_verdict = hv.get(&fe.id).map(|(v, _)| v.as_str());
                                    if base_verdict != Some("CONFIRMED_REAL_BUG") {
                                        self.bidirectional_vacuous_failures.push(format!(
                                            "VACUOUS_REGRESSION_TEST: `{}` `{}` did not reproduce CONFIRMED_REAL_BUG on base (got {:?})",
                                            fe.type_name, fe.id, base_verdict
                                        ));
                                    } else if head_verdict == Some("CONFIRMED_REAL_BUG") {
                                        self.bidirectional_vacuous_failures.push(format!(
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

                state.violations_verified = true;
                diff_gate_v1::EffectOutcome::SealViolationAnalysisOk
            }
            diff_gate_v1::Effect::ReadViolationOutcome => {
                let audit = if !self.bidirectional_vacuous_failures.is_empty() {
                    diff_gate_v1::ViolationAudit::BidirCegarFailed
                } else if self.new_entries.iter().any(|e| e.is_blocking) {
                    diff_gate_v1::ViolationAudit::NewBlocking
                } else if !self.fixed_entries.is_empty() {
                    diff_gate_v1::ViolationAudit::VerifiedFix
                } else if self.any_violation_exempted {
                    diff_gate_v1::ViolationAudit::ExemptedOnly
                } else {
                    diff_gate_v1::ViolationAudit::Clean
                };
                diff_gate_v1::EffectOutcome::ReadViolationOutcomeOk(audit)
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_fsm_check_diff_mode(
    target: &str,
    diff_base: &str,
    head_loaded: &[(String, String)],
    target_type: Option<&str>,
    scan_opts: ScanOptions,
    cli_invariants: &[String],
    ledger_path: Option<&str>,
    verify_repro: bool,
    disable_diff_inferred_contracts: bool,
    replay_opts: &ReproEmitOptions,
    cfg: &GraphLintConfig,
    json_output: bool,
    seam_output: bool,
    sarif_output: bool,
) -> ExitCode {
    let mut port = CliDiffGatePort {
        target,
        diff_base,
        head_loaded,
        target_type,
        scan_opts,
        cli_invariants,
        ledger_path,
        verify_repro,
        disable_diff_inferred_contracts,
        replay_opts,
        cfg,
        json_output,
        fault_lines: Vec::new(),
        exemptions: BTreeMap::new(),
        base_loaded: Vec::new(),
        zero_changed_files: false,
        head_fsms: Vec::new(),
        base_viols: BTreeMap::new(),
        base_models: BTreeMap::new(),
        head_viols: BTreeMap::new(),
        head_models: BTreeMap::new(),
        head_json_entries: Vec::new(),
        contract_diffs: Vec::new(),
        new_entries: Vec::new(),
        fixed_entries: Vec::new(),
        pre_existing_entries: Vec::new(),
        any_violation_exempted: false,
        bidirectional_vacuous_failures: Vec::new(),
    };

    // Drive the self-hosted, formally verified Fail-Closed `diff_gate_v1` core
    // with Online Runtime Verification (`OnViolation::FailFast`, `INV-ILVM-43`).
    let mut gate_machine = diff_gate_v1::Machine::new();
    let gate_res = drive_diff_gate_verified(
        &mut gate_machine,
        diff_gate_v1::Input::StartEvaluateDiffGate {
            use_ledger: ledger_path.is_some(),
        },
        &mut port,
    );
    if let Err(rv_err) = gate_res {
        eprintln!("error: self-hosted diff_gate_v1 fail-fast RV violation: {rv_err}");
        return ExitCode::FAILURE;
    }

    if gate_machine.state.phase == diff_gate_v1::GatePhase::FailClosedError {
        for line in &port.fault_lines {
            eprintln!("{line}");
        }
        return ExitCode::FAILURE;
    }

    if port.zero_changed_files && gate_machine.state.phase == diff_gate_v1::GatePhase::Pass {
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

    let head_fsms = port.head_fsms;
    let head_json_entries = port.head_json_entries;
    let contract_diffs = port.contract_diffs;
    let new_entries = port.new_entries;
    let fixed_entries = port.fixed_entries;
    let pre_existing_entries = port.pre_existing_entries;
    let bidirectional_vacuous_failures = port.bidirectional_vacuous_failures;

    let blocking_guard_regressions = contract_diffs.iter().any(|r| r.has_blocking_regressions())
        || !bidirectional_vacuous_failures.is_empty();
    let blocking_regressions = match gate_machine.state.phase {
        diff_gate_v1::GatePhase::Pass | diff_gate_v1::GatePhase::Fixed => false,
        diff_gate_v1::GatePhase::Blocked | diff_gate_v1::GatePhase::FailClosedError => true,
        // Unreachable by `LIVE_DIFF_CONTEXT_DECIDES`, fail closed defensively
        _ => true,
    };

    if sarif_output {
        let mut sarif = SarifLogBuilder::new();
        let line_by_type: BTreeMap<&str, (&str, usize)> = head_fsms
            .iter()
            .map(|f| (f.type_name.as_str(), (f.file.as_str(), f.line)))
            .collect();
        for cd in &contract_diffs {
            for g in &cd.regressions {
                if g.exempted_by.is_some() {
                    continue;
                }
                let code = g.kind.code();
                let rule_id = format!("ILVM/{code}");
                sarif.ensure_rule(SarifRule {
                    id: rule_id.clone(),
                    name: rule_name_from_code(code),
                    short_description: format!("ILVM contract monotonicity regression: {code}"),
                    full_description: "PR introduced a blocking behavioral contract regression against the diff base.".to_string(),
                    default_level: SarifLevel::Error,
                    tags: vec![
                        "state-machine".to_string(),
                        "contract-diff".to_string(),
                        "pr-gate".to_string(),
                    ],
                });
                let (uri, line) = line_by_type
                    .get(g.type_name.as_str())
                    .copied()
                    .unwrap_or((target, 1));
                sarif.push_result(SarifResult {
                    rule_id,
                    level: SarifLevel::Error,
                    message: format!(
                        "[GUARD | {}] `{}`: {}",
                        g.kind.category(),
                        g.type_name,
                        g.message
                    ),
                    uri: uri.to_string(),
                    start_line: line,
                    fingerprint: g.fingerprint.clone(),
                });
            }
        }
        for bvf in &bidirectional_vacuous_failures {
            let rule_id = "ILVM/BIDIRECTIONAL_CEGAR_FAILURE".to_string();
            sarif.ensure_rule(SarifRule {
                id: rule_id.clone(),
                name: "BidirectionalCegarFailure".to_string(),
                short_description: "Bidirectional CEGAR concrete regression check failed"
                    .to_string(),
                full_description:
                    "A claimed fix failed bidirectional red->green concrete execution verification."
                        .to_string(),
                default_level: SarifLevel::Error,
                tags: vec!["cegar".to_string(), "pr-gate".to_string()],
            });
            sarif.push_result(SarifResult {
                rule_id,
                level: SarifLevel::Error,
                message: bvf.clone(),
                uri: target.to_string(),
                start_line: 1,
                fingerprint: canonical_fingerprint(target, "BIDIRECTIONAL_CEGAR_FAILURE", bvf),
            });
        }
        for e in &new_entries {
            let code = e.kind.as_str();
            let rule_id = format!("ILVM/{code}");
            let level = if e.is_blocking {
                SarifLevel::Error
            } else {
                SarifLevel::Warning
            };
            sarif.ensure_rule(SarifRule {
                id: rule_id.clone(),
                name: rule_name_from_code(code),
                short_description: format!("ILVM PR diff regression: {code}"),
                full_description: e.fix_hint.clone(),
                default_level: level,
                tags: vec![
                    "state-machine".to_string(),
                    "formal-verification".to_string(),
                    "pr-gate".to_string(),
                ],
            });
            let fp = canonical_fingerprint(&e.type_name, code, &e.id);
            let (_, line) = line_by_type
                .get(e.type_name.as_str())
                .copied()
                .unwrap_or((e.file.as_str(), 1));
            let conf = e.head_confidence.map(|c| c.as_str()).unwrap_or("EXACT");
            let trace_str = if e.trace.is_empty() {
                String::new()
            } else {
                let steps: Vec<String> = e
                    .trace
                    .iter()
                    .take(8)
                    .map(|s| format!("{} => {}", s.event, s.state_summary))
                    .collect();
                format!(" Counterexample: {}", steps.join(" | "))
            };
            sarif.push_result(SarifResult {
                rule_id,
                level,
                message: format!(
                    "[NEW | {code} | {conf}] `{}` {}: {} Hint: {}{trace_str}",
                    e.type_name, e.id, e.message, e.fix_hint
                ),
                uri: e.file.clone(),
                start_line: line,
                fingerprint: fp,
            });
        }
        print!("{}", sarif.to_json());
    } else if seam_output {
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
        if !new_entries.is_empty() {
            println!("\n### New Violations\n");
            for e in &new_entries {
                let fp = canonical_fingerprint(&e.type_name, e.kind.as_str(), &e.id);
                let conf = e.head_confidence.map(|c| c.as_str()).unwrap_or("EXACT");
                println!(
                    "- **[NEW | {} | {}]** `{}` (`{}`) `{}` (`{}`): {}",
                    e.kind.as_str(),
                    conf,
                    e.type_name,
                    e.file,
                    e.id,
                    fp,
                    e.message
                );
            }
        }
        if !fixed_entries.is_empty() {
            println!("\n### Fixed Violations\n");
            for e in &fixed_entries {
                let fp = canonical_fingerprint(&e.type_name, e.kind.as_str(), &e.id);
                println!(
                    "- **[FIXED | {}]** `{}` (`{}`) `{}` (`{}`): {}",
                    e.kind.as_str(),
                    e.type_name,
                    e.file,
                    e.id,
                    fp,
                    e.message
                );
            }
        }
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
        let banner = match gate_machine.state.phase {
            diff_gate_v1::GatePhase::Blocked | diff_gate_v1::GatePhase::FailClosedError => {
                "DIFF-REGRESSION"
            }
            diff_gate_v1::GatePhase::Fixed => "DIFF-FIXED",
            diff_gate_v1::GatePhase::Pass => "DIFF-PASS",
            _ => "DIFF-REGRESSION",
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
