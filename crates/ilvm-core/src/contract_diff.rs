//! Pure, zero-I/O Formal Contract Monotonicity, Vacuity & Abstraction-Precision Diff Analyzer (`INV-ILVM-34`).
//!
//! Formally verifies that a code/spec evolution `base -> head` does not:
//! 1. **Weaken Contracts (`CONTRACT_WEAKENED`)**: checks semantic logical entailment
//!    `Phi_head |= Phi_base` over the finite abstract state domain `D`, producing an exact
//!    counterexample witness state `s*` whenever `Phi_head(s*) && !Phi_base(s*)`, and checks
//!    liveness obligation preservation & fairness strictness (`None > Weak > Strong`).
//! 2. **Regress Anti-Vacuity Mutation Kill-Sets (`MUTATION_SCORE_REGRESSED`)**: checks that
//!    `head` kills at least as many protocol mutants as `base`.
//! 3. **Game the Verifier via Precision / Coverage Loss (`VERIFICATION_COVERAGE_REGRESSED`)**:
//!    flags `EXACT -> SYMBOLIC` precision downgrades (never misclassified as `FIXED`), dropped
//!    tracked state variables, flows turned unreachable, and omitted external `perform` effect
//!    checkpoints (catching hardcoded stub shortcuts).
//! 4. **Produces Canonical Line-Independent Diagnostic Fingerprints & Human-at-the-Seam PR Cards**.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::ast::{Diagnostic, Expr, FairnessMode, TypeExpr};
use crate::checker::{CheckConfig, Value, build_initial_state, eval_expr, json_esc};
use crate::graph_lint::{GraphLintKind, GraphLintViolation, StateGraphAnalysis, TraceConfidence};
use crate::ir::IrModule;
use crate::mutate::mutate_module;

/// Compute a canonical, line-number-independent structural fingerprint ID for any diagnostic.
///
/// Format: `fp:<scope>::<kind>::<canonical_id>`
pub fn canonical_fingerprint(scope: &str, kind: &str, canonical_id: &str) -> String {
    let norm_scope = sanitize_fp_segment(scope);
    let norm_kind = sanitize_fp_segment(kind);
    let norm_id = sanitize_fp_segment(canonical_id);
    format!("fp:{norm_scope}::{norm_kind}::{norm_id}")
}

/// Deterministic FNV-1a 64-bit hex digest (pure, zero-dependency, platform-independent).
pub fn fnv1a_hex(input: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for b in input.as_bytes() {
        hash ^= u64::from(*b);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    format!("{hash:016x}")
}

fn sanitize_fp_segment(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() || matches!(ch, '_' | '-' | '.' | '/' | ':' | '>' | '!') {
            out.push(ch);
        } else if ch.is_whitespace() {
            out.push('_');
        }
    }
    if out.is_empty() {
        "_".to_string()
    } else {
        out
    }
}

/// Canonicalize a `GraphLintViolation` ID so state-numbering shifts across edits
/// do not alter its fingerprint.
pub fn canonical_lint_violation_id(kind: GraphLintKind, raw_id: &str) -> String {
    match kind {
        GraphLintKind::Deadlock => "DEADLOCK".to_string(),
        GraphLintKind::LivelockTrap => "LIVELOCK_TRAP".to_string(),
        GraphLintKind::StateSpaceExplosion => "STATE_SPACE_EXPLOSION".to_string(),
        GraphLintKind::GhostStateRatio => "GHOST_STATE_RATIO".to_string(),
        _ => raw_id.to_string(),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContractStrengthDelta {
    Strengthened,
    Unchanged,
    Weakened,
}

impl ContractStrengthDelta {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Strengthened => "STRENGTHENED",
            Self::Unchanged => "UNCHANGED",
            Self::Weakened => "CONTRACT_WEAKENED",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum GuardRegressionKind {
    ContractWeakened,
    LivenessContractWeakened,
    MutationScoreRegressed,
    ExactToSymbolicPrecisionLoss,
    TrackedFieldDropped,
    FlowMadeUnreachable,
    EffectCheckpointDropped,
}

impl GuardRegressionKind {
    pub fn category(self) -> &'static str {
        match self {
            Self::ContractWeakened | Self::LivenessContractWeakened => "CONTRACT_WEAKENED",
            Self::MutationScoreRegressed => "MUTATION_SCORE_REGRESSED",
            Self::ExactToSymbolicPrecisionLoss
            | Self::TrackedFieldDropped
            | Self::FlowMadeUnreachable
            | Self::EffectCheckpointDropped => "VERIFICATION_COVERAGE_REGRESSED",
        }
    }

    pub fn code(self) -> &'static str {
        match self {
            Self::ContractWeakened => "CONTRACT_WEAKENED",
            Self::LivenessContractWeakened => "LIVENESS_CONTRACT_WEAKENED",
            Self::MutationScoreRegressed => "MUTATION_SCORE_REGRESSED",
            Self::ExactToSymbolicPrecisionLoss => "EXACT_TO_SYMBOLIC_PRECISION_LOSS",
            Self::TrackedFieldDropped => "TRACKED_FIELD_DROPPED",
            Self::FlowMadeUnreachable => "FLOW_MADE_UNREACHABLE",
            Self::EffectCheckpointDropped => "EFFECT_CHECKPOINT_DROPPED",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GuardRegression {
    pub kind: GuardRegressionKind,
    pub fingerprint: String,
    pub type_name: String,
    pub subject: String,
    pub message: String,
    /// For `ContractWeakened`, concrete abstract witness state `s*` satisfying
    /// `Phi_head(s*) && !Phi_base(s*)`.
    pub witness_state: Option<BTreeMap<String, String>>,
    /// True if matched against a declared audited exemption in a formal ledger.
    pub exempted_by: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MutationDelta {
    pub base_killed: usize,
    pub base_total: usize,
    pub base_score_pct: usize,
    pub head_killed: usize,
    pub head_total: usize,
    pub head_score_pct: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeamBehaviorDelta {
    pub type_name: String,
    pub base_reachable_states: usize,
    pub head_reachable_states: usize,
    pub base_fields: BTreeSet<String>,
    pub head_fields: BTreeSet<String>,
    pub added_fields: Vec<String>,
    pub dropped_fields: Vec<String>,
    pub added_flows: Vec<String>,
    pub removed_flows: Vec<String>,
    pub added_effects: Vec<String>,
    pub dropped_effects: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContractDiffConfig {
    pub max_domain_states: usize,
    pub max_u64_bound: u64,
    pub check_mutation: bool,
    pub mutation_max_states: usize,
    /// Map `fingerprint -> exemption_label` from a compiled ledger / known-issues registry.
    pub exemptions: BTreeMap<String, String>,
}

impl Default for ContractDiffConfig {
    fn default() -> Self {
        Self {
            max_domain_states: 4_096,
            max_u64_bound: 3,
            check_mutation: true,
            mutation_max_states: 1_024,
            exemptions: BTreeMap::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContractDiffReport {
    pub type_name: String,
    pub contract_strength: ContractStrengthDelta,
    pub entailment_states_checked: usize,
    pub entailment_truncated: bool,
    pub mutation_delta: Option<MutationDelta>,
    pub behavior_delta: SeamBehaviorDelta,
    pub regressions: Vec<GuardRegression>,
}

impl ContractDiffReport {
    pub fn has_blocking_regressions(&self) -> bool {
        self.regressions.iter().any(|r| r.exempted_by.is_none())
    }
}

/// Formally analyze `base_ir -> head_ir` for contract monotonicity, vacuity/mutation
/// preservation, and abstraction-precision / effect-alphabet soundness.
pub fn analyze_contract_diff(
    type_name: &str,
    base_ir: &IrModule,
    head_ir: &IrModule,
    base_analysis: &StateGraphAnalysis,
    head_analysis: &StateGraphAnalysis,
    cfg: &ContractDiffConfig,
) -> Result<ContractDiffReport, Diagnostic> {
    let mut regressions = Vec::new();

    // 1. Structural behavior delta
    let base_fields: BTreeSet<String> = base_ir.fields.iter().map(|f| f.name.clone()).collect();
    let head_fields: BTreeSet<String> = head_ir.fields.iter().map(|f| f.name.clone()).collect();
    let added_fields: Vec<String> = head_fields.difference(&base_fields).cloned().collect();
    let dropped_fields: Vec<String> = base_fields.difference(&head_fields).cloned().collect();

    let base_flows: BTreeSet<String> = base_ir.flows.iter().map(|f| f.name.clone()).collect();
    let head_flows: BTreeSet<String> = head_ir.flows.iter().map(|f| f.name.clone()).collect();
    let added_flows: Vec<String> = head_flows.difference(&base_flows).cloned().collect();
    let removed_flows: Vec<String> = base_flows.difference(&head_flows).cloned().collect();

    let base_eff_set = collect_observable_effect_sites(base_ir);
    let head_eff_set = collect_observable_effect_sites(head_ir);
    let added_effects: Vec<String> = head_eff_set.difference(&base_eff_set).cloned().collect();
    let dropped_effects: Vec<String> = base_eff_set.difference(&head_eff_set).cloned().collect();

    let behavior_delta = SeamBehaviorDelta {
        type_name: type_name.to_string(),
        base_reachable_states: base_analysis.reachable_idle_states,
        head_reachable_states: head_analysis.reachable_idle_states,
        base_fields: base_fields.clone(),
        head_fields: head_fields.clone(),
        added_fields,
        dropped_fields: dropped_fields.clone(),
        added_flows,
        removed_flows,
        added_effects,
        dropped_effects,
    };

    // 2. Semantic Invariant Entailment: check `Phi_head |= Phi_base` over finite domain `D`.
    let (contract_strength, entailment_states_checked, entailment_truncated) =
        check_semantic_entailment(type_name, base_ir, head_ir, cfg, &mut regressions)?;

    // 3. Liveness Monotonicity (property preservation & fairness strictness: None > Weak > Strong)
    check_liveness_monotonicity(type_name, base_ir, head_ir, cfg, &mut regressions);

    // 4. Mutant Kill-Set Monotonicity (anti-vacuity).
    // Only compare mutation kill-sets when `base` has explicit (non-synthetic) contracts and
    // satisfies its invariants; otherwise mutants on a broken `base` die vacuously and
    // zero-annotation brownfield structs only have auto-synthesized `INV_TEARDOWN_CLEAN`.
    let base_has_explicit_inv = base_ir
        .invariants
        .iter()
        .any(|inv| !is_synthetic_auto_invariant(&inv.id));
    let base_has_inv_violation = base_analysis
        .violations
        .iter()
        .any(|v| v.kind == GraphLintKind::InvariantViolation);
    let mutation_delta = if cfg.check_mutation
        && base_has_explicit_inv
        && !base_has_inv_violation
    {
        let mut_cfg = CheckConfig {
            max_states: cfg.mutation_max_states,
            max_u64_bound: cfg.max_u64_bound,
            ..CheckConfig::default()
        };
        if let (Ok(bm), Ok(hm)) = (
            mutate_module(base_ir, &mut_cfg),
            mutate_module(head_ir, &mut_cfg),
        ) {
            let delta = MutationDelta {
                base_killed: bm.killed,
                base_total: bm.effective_mutants(),
                base_score_pct: bm.mutation_score_pct(),
                head_killed: hm.killed,
                head_total: hm.effective_mutants(),
                head_score_pct: hm.mutation_score_pct(),
            };
            if bm.effective_mutants() > 0
                && bm.killed > 0
                && hm.killed < bm.killed
                && hm.mutation_score_pct() < bm.mutation_score_pct()
            {
                let fp = canonical_fingerprint(type_name, "MUTATION_SCORE_REGRESSED", "spec");
                let exempted_by = cfg.exemptions.get(&fp).cloned();
                regressions.push(GuardRegression {
                    kind: GuardRegressionKind::MutationScoreRegressed,
                    fingerprint: fp,
                    type_name: type_name.to_string(),
                    subject: "mutation_kill_set".to_string(),
                    message: format!(
                        "anti-vacuity mutation kill-set regressed: base {}/{} ({}%) -> head {}/{} ({}%)",
                        bm.killed,
                        bm.effective_mutants(),
                        bm.mutation_score_pct(),
                        hm.killed,
                        hm.effective_mutants(),
                        hm.mutation_score_pct()
                    ),
                    witness_state: None,
                    exempted_by,
                });
            }
            Some(delta)
        } else {
            None
        }
    } else {
        None
    };

    // 5. Abstraction-Precision Monotonicity: on explicit contracts (`@ilvm-invariant` /
    // `@ilvm-eventually` / `.ilvm` invariants & liveness), `EXACT -> SYMBOLIC` is precision loss,
    // NEVER `FIXED`. Zero-spec heuristic lints (`TERMINAL_RESURRECTION`, `FAULT_BROKEN_INVARIANT`,
    // `INV_TEARDOWN_CLEAN`) are excluded here because adding ordinary control-flow branches or
    // error-handling paths legitimately introduces boolean branch parameters in extracted models.
    let base_vmap = index_violations(base_analysis);
    let head_vmap = index_violations(head_analysis);
    for (key, bv) in &base_vmap {
        if !is_explicit_contract_violation(key.0, &key.1) {
            continue;
        }
        if let Some(hv) = head_vmap.get(key)
            && bv.confidence == TraceConfidence::Exact
            && hv.confidence == TraceConfidence::Symbolic
        {
            let subject = format!("{}:{}", key.0.as_str(), key.1);
            let fp =
                canonical_fingerprint(type_name, "EXACT_TO_SYMBOLIC_PRECISION_LOSS", &subject);
            let exempted_by = cfg.exemptions.get(&fp).cloned();
            regressions.push(GuardRegression {
                kind: GuardRegressionKind::ExactToSymbolicPrecisionLoss,
                fingerprint: fp,
                type_name: type_name.to_string(),
                subject,
                message: format!(
                    "violation `{}` downgraded from EXACT to SYMBOLIC (abstraction precision loss, not a verified fix)",
                    key.1
                ),
                witness_state: None,
                exempted_by,
            });
        }
    }

    // 6. Tracked State Variable Drops (only when explicit user/spec contracts depended on the dropped field)
    if !dropped_fields.is_empty() {
        let mut contract_referenced = BTreeSet::new();
        for inv in &base_ir.invariants {
            if !is_synthetic_auto_invariant(&inv.id) {
                collect_expr_idents(&inv.expr, &mut contract_referenced);
            }
        }
        for live in &base_ir.liveness {
            if !is_synthetic_auto_liveness(&live.id) {
                if let Some(trig) = &live.trigger {
                    collect_expr_idents(trig, &mut contract_referenced);
                }
                collect_expr_idents(&live.goal, &mut contract_referenced);
            }
        }
        for df in &dropped_fields {
            if contract_referenced.contains(df) {
                let fp = canonical_fingerprint(type_name, "TRACKED_FIELD_DROPPED", df);
                let exempted_by = cfg.exemptions.get(&fp).cloned();
                regressions.push(GuardRegression {
                    kind: GuardRegressionKind::TrackedFieldDropped,
                    fingerprint: fp,
                    type_name: type_name.to_string(),
                    subject: df.clone(),
                    message: format!(
                        "tracked state field `{df}` disappeared in head (referenced by an explicit base contract); verify via `ilvm diff --mode refine` if this is an intentional ADT refactor"
                    ),
                    witness_state: None,
                    exempted_by,
                });
            }
        }
    }

    // 7. Flows turned unreachable in head (previously reachable in base)
    let base_unreach: BTreeSet<String> = base_analysis
        .violations
        .iter()
        .filter(|v| v.kind == GraphLintKind::UnreachableFlow)
        .map(|v| v.id.clone())
        .collect();
    for hv in &head_analysis.violations {
        if hv.kind == GraphLintKind::UnreachableFlow && !base_unreach.contains(&hv.id) {
            let fp = canonical_fingerprint(type_name, "FLOW_MADE_UNREACHABLE", &hv.id);
            let exempted_by = cfg.exemptions.get(&fp).cloned();
            regressions.push(GuardRegression {
                kind: GuardRegressionKind::FlowMadeUnreachable,
                fingerprint: fp,
                type_name: type_name.to_string(),
                subject: hv.id.clone(),
                message: format!(
                    "previously reachable flow `{}` became unreachable in head (possible vacuous fix / dead branch)",
                    hv.id
                ),
                witness_state: None,
                exempted_by,
            });
        }
    }

    // 8. Observable Effect-Alphabet Monotonicity (detect dropped/bypassed external `perform` checkpoints)
    check_effect_alphabet_monotonicity(type_name, base_ir, head_ir, cfg, &mut regressions);

    Ok(ContractDiffReport {
        type_name: type_name.to_string(),
        contract_strength,
        entailment_states_checked,
        entailment_truncated,
        mutation_delta,
        behavior_delta,
        regressions,
    })
}

fn check_semantic_entailment(
    type_name: &str,
    base_ir: &IrModule,
    head_ir: &IrModule,
    cfg: &ContractDiffConfig,
    regressions: &mut Vec<GuardRegression>,
) -> Result<(ContractStrengthDelta, usize, bool), Diagnostic> {
    // Only compare explicit/user-authored invariants (`@ilvm-invariant` or `.ilvm` `invariant`).
    // Auto-synthesized invariants (`INV_TEARDOWN_CLEAN`, `INV_CANCEL_SAFE_*`) are deterministically
    // regenerated over each version's extracted field set; comparing them across field additions
    // falsely drops `head`'s stronger formula from `common_fields` and misreports weakening.
    let base_explicit_invs: Vec<_> = base_ir
        .invariants
        .iter()
        .filter(|inv| !is_synthetic_auto_invariant(&inv.id))
        .collect();
    let head_explicit_invs: Vec<_> = head_ir
        .invariants
        .iter()
        .filter(|inv| !is_synthetic_auto_invariant(&inv.id))
        .collect();
    if base_explicit_invs.is_empty() && head_explicit_invs.is_empty() {
        return Ok((ContractStrengthDelta::Unchanged, 0, false));
    }

    // Partition explicit base invariants into those evaluable on common compatible fields vs.
    // un-evaluable (e.g., referencing a field removed or incompatibly retyped in head).
    let head_field_types: BTreeMap<&str, &TypeExpr> = head_ir
        .fields
        .iter()
        .map(|f| (f.name.as_str(), &f.ty))
        .collect();
    let base_field_types: BTreeMap<&str, &TypeExpr> = base_ir
        .fields
        .iter()
        .map(|f| (f.name.as_str(), &f.ty))
        .collect();

    let mut common_fields: BTreeSet<String> = BTreeSet::new();
    for (fname, bty) in &base_field_types {
        if let Some(hty) = head_field_types.get(fname)
            && types_domain_compatible(bty, hty, base_ir, head_ir)
        {
            common_fields.insert((*fname).to_string());
        }
    }

    let mut evaluable_base_invs = Vec::new();
    let mut dropped_non_auto_base_invs = Vec::new();
    for inv in &base_explicit_invs {
        let mut idents = BTreeSet::new();
        collect_expr_idents(&inv.expr, &mut idents);
        let state_refs: Vec<String> = idents
            .into_iter()
            .filter(|id| base_field_types.contains_key(id.as_str()))
            .collect();
        if state_refs.iter().all(|f| common_fields.contains(f)) {
            evaluable_base_invs.push(*inv);
        } else {
            dropped_non_auto_base_invs.push(*inv);
        }
    }

    let mut weakened_any = false;
    for inv in dropped_non_auto_base_invs {
        weakened_any = true;
        let fp = canonical_fingerprint(type_name, "CONTRACT_WEAKENED", &inv.id);
        let exempted_by = cfg.exemptions.get(&fp).cloned();
        regressions.push(GuardRegression {
            kind: GuardRegressionKind::ContractWeakened,
            fingerprint: fp,
            type_name: type_name.to_string(),
            subject: inv.id.clone(),
            message: format!(
                "base invariant `{}` ({}) can no longer be evaluated on head (referenced state field removed or retyped)",
                inv.id, inv.description
            ),
            witness_state: None,
            exempted_by,
        });
    }

    // Collect relevant fields referenced by either evaluable base invariants or evaluable head invariants.
    let mut evaluable_head_invs = Vec::new();
    for inv in &head_explicit_invs {
        let mut idents = BTreeSet::new();
        collect_expr_idents(&inv.expr, &mut idents);
        let state_refs: Vec<String> = idents
            .into_iter()
            .filter(|id| head_field_types.contains_key(id.as_str()))
            .collect();
        if state_refs.iter().all(|f| common_fields.contains(f)) {
            evaluable_head_invs.push(*inv);
        }
    }

    let mut domain_fields: BTreeSet<String> = BTreeSet::new();
    for inv in &evaluable_base_invs {
        let mut idents = BTreeSet::new();
        collect_expr_idents(&inv.expr, &mut idents);
        for id in idents {
            if common_fields.contains(&id) {
                domain_fields.insert(id);
            }
        }
    }
    for inv in &evaluable_head_invs {
        let mut idents = BTreeSet::new();
        collect_expr_idents(&inv.expr, &mut idents);
        for id in idents {
            if common_fields.contains(&id) {
                domain_fields.insert(id);
            }
        }
    }

    let base_init = build_initial_state(base_ir)?.fields;
    let head_init = build_initial_state(head_ir)?.fields;

    // Enumerate finite abstract domain D over `domain_fields` (keeping non-referenced fields at Init).
    let (assignments, truncated) = enumerate_domain_assignments(
        base_ir,
        &domain_fields,
        &base_init,
        cfg.max_u64_bound,
        cfg.max_domain_states,
    );

    let empty_locals = BTreeMap::new();
    let mut states_checked = 0usize;
    let mut strengthened_witness = false;
    let mut weakening_by_inv: BTreeMap<String, (String, BTreeMap<String, String>)> =
        BTreeMap::new();

    for assign in &assignments {
        states_checked += 1;

        let mut base_env = base_init.clone();
        let mut head_env = head_init.clone();
        for (k, v) in assign {
            base_env.insert(k.clone(), v.clone());
            head_env.insert(k.clone(), v.clone());
        }

        // Evaluate Phi_head(s)
        let mut head_ok = true;
        for inv in &evaluable_head_invs {
            if eval_expr(
                &inv.expr,
                head_ir,
                &head_env,
                &empty_locals,
                Some(&TypeExpr::Bool),
            )? != Value::Bool(true)
            {
                head_ok = false;
                break;
            }
        }

        // Evaluate each base invariant on s
        let mut failed_base: Vec<(&str, &str)> = Vec::new();
        for inv in &evaluable_base_invs {
            if eval_expr(
                &inv.expr,
                base_ir,
                &base_env,
                &empty_locals,
                Some(&TypeExpr::Bool),
            )? != Value::Bool(true)
            {
                failed_base.push((inv.id.as_str(), inv.description.as_str()));
            }
        }
        let base_ok = failed_base.is_empty();

        if head_ok && !base_ok {
            for (inv_id, desc) in failed_base {
                weakening_by_inv.entry(inv_id.to_string()).or_insert_with(|| {
                    let witness: BTreeMap<String, String> = domain_fields
                        .iter()
                        .filter_map(|f| assign.get(f).map(|v| (f.clone(), v.to_string())))
                        .collect();
                    (desc.to_string(), witness)
                });
            }
        } else if base_ok && !head_ok {
            strengthened_witness = true;
        }
    }

    for (inv_id, (desc, witness)) in weakening_by_inv {
        weakened_any = true;
        let fp = canonical_fingerprint(type_name, "CONTRACT_WEAKENED", &inv_id);
        let exempted_by = cfg.exemptions.get(&fp).cloned();
        let witness_fmt = format_witness_inline(&witness);
        regressions.push(GuardRegression {
            kind: GuardRegressionKind::ContractWeakened,
            fingerprint: fp,
            type_name: type_name.to_string(),
            subject: inv_id.clone(),
            message: format!(
                "semantic contract weakening: Phi_head |= Phi_base failed for base invariant `{inv_id}` ({desc}); witness state s* = {{{witness_fmt}}} satisfies Phi_head(s*) but violates `{inv_id}`"
            ),
            witness_state: Some(witness),
            exempted_by,
        });
    }

    let delta = if weakened_any {
        ContractStrengthDelta::Weakened
    } else if strengthened_witness || head_explicit_invs.len() > base_explicit_invs.len() {
        ContractStrengthDelta::Strengthened
    } else {
        ContractStrengthDelta::Unchanged
    };

    Ok((delta, states_checked, truncated))
}

fn check_liveness_monotonicity(
    type_name: &str,
    base_ir: &IrModule,
    head_ir: &IrModule,
    cfg: &ContractDiffConfig,
    regressions: &mut Vec<GuardRegression>,
) {
    let head_by_id: BTreeMap<&str, &crate::ast::LivenessDecl> = head_ir
        .liveness
        .iter()
        .map(|l| (l.id.as_str(), l))
        .collect();

    for bl in &base_ir.liveness {
        // Auto-synthesized cancel recovery obligations are tied to specific async cancel checkpoints
        // and are re-synthesized per code structure; explicit/user liveness obligations must never weaken.
        if is_synthetic_auto_liveness(&bl.id) {
            continue;
        }
        let matched = head_by_id.get(bl.id.as_str()).copied().or_else(|| {
            head_ir
                .liveness
                .iter()
                .find(|hl| hl.trigger == bl.trigger && hl.goal == bl.goal)
        });
        match matched {
            None => {
                let fp = canonical_fingerprint(type_name, "LIVENESS_CONTRACT_WEAKENED", &bl.id);
                let exempted_by = cfg.exemptions.get(&fp).cloned();
                regressions.push(GuardRegression {
                    kind: GuardRegressionKind::LivenessContractWeakened,
                    fingerprint: fp,
                    type_name: type_name.to_string(),
                    subject: bl.id.clone(),
                    message: format!(
                        "liveness obligation `{}` ({}) present in base was removed in head",
                        bl.id, bl.description
                    ),
                    witness_state: None,
                    exempted_by,
                });
            }
            Some(hl) => {
                let base_strict = fairness_strictness(bl.fairness.unwrap_or(FairnessMode::Strong));
                let head_strict = fairness_strictness(hl.fairness.unwrap_or(FairnessMode::Strong));
                if head_strict < base_strict {
                    let fp =
                        canonical_fingerprint(type_name, "LIVENESS_CONTRACT_WEAKENED", &bl.id);
                    let exempted_by = cfg.exemptions.get(&fp).cloned();
                    regressions.push(GuardRegression {
                        kind: GuardRegressionKind::LivenessContractWeakened,
                        fingerprint: fp,
                        type_name: type_name.to_string(),
                        subject: bl.id.clone(),
                        message: format!(
                            "liveness obligation `{}` weakened scheduler assumption from {:?} to {:?}",
                            bl.id,
                            bl.fairness.unwrap_or(FairnessMode::Strong),
                            hl.fairness.unwrap_or(FairnessMode::Strong)
                        ),
                        witness_state: None,
                        exempted_by,
                    });
                }
            }
        }
    }
}

/// Higher value = stricter verification requirement (fewer scheduler assumptions).
/// `None` (unfair) > `Weak` (WF) > `Strong` (SF).
fn fairness_strictness(mode: FairnessMode) -> u8 {
    match mode {
        FairnessMode::None => 3,
        FairnessMode::Weak => 2,
        FairnessMode::Strong => 1,
    }
}

fn check_effect_alphabet_monotonicity(
    type_name: &str,
    base_ir: &IrModule,
    head_ir: &IrModule,
    cfg: &ContractDiffConfig,
    regressions: &mut Vec<GuardRegression>,
) {
    let head_flows: BTreeMap<&str, &crate::ir::IrFlow> = head_ir
        .flows
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();

    for bf in &base_ir.flows {
        let Some(hf) = head_flows.get(bf.name.as_str()) else {
            continue;
        };
        let base_effs = flow_effect_names(bf);
        let head_effs = flow_effect_names(hf);
        if base_effs.is_empty() {
            continue;
        }
        // Check 1: Named non-generic effects dropped from an existing flow (e.g. hardcoded stub replacing service call)
        let named_base: BTreeSet<&String> = base_effs
            .iter()
            .filter(|e| e.as_str() != "io_step")
            .collect();
        for ne in named_base {
            if !head_effs.contains(ne) {
                let subject = format!("{}::{}", bf.name, ne);
                let fp = canonical_fingerprint(type_name, "EFFECT_CHECKPOINT_DROPPED", &subject);
                let exempted_by = cfg.exemptions.get(&fp).cloned();
                regressions.push(GuardRegression {
                    kind: GuardRegressionKind::EffectCheckpointDropped,
                    fingerprint: fp,
                    type_name: type_name.to_string(),
                    subject,
                    message: format!(
                        "flow `{}` dropped external effect `{ne}` present in base (check for hardcoded stub / bypassed I/O shortcut)",
                        bf.name
                    ),
                    witness_state: None,
                    exempted_by,
                });
            }
        }
        // Check 2: Flow previously performed >=1 impure I/O checkpoint (`io_step` or named) and dropped ALL of them
        if head_effs.is_empty() {
            let subject = format!("{}::all_io", bf.name);
            let fp = canonical_fingerprint(type_name, "EFFECT_CHECKPOINT_DROPPED", &subject);
            let exempted_by = cfg.exemptions.get(&fp).cloned();
            regressions.push(GuardRegression {
                kind: GuardRegressionKind::EffectCheckpointDropped,
                fingerprint: fp,
                type_name: type_name.to_string(),
                subject,
                message: format!(
                    "flow `{}` dropped all {} observable effect checkpoint(s) present in base (possible verifier-gaming stub)",
                    bf.name,
                    bf.checkpoints.len()
                ),
                witness_state: None,
                exempted_by,
            });
        }
    }
}

fn flow_effect_names(flow: &crate::ir::IrFlow) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for cp in &flow.checkpoints {
        if let Some(q) = &cp.quorum {
            for b in &q.branches {
                if b.effect != "sync_step" {
                    out.insert(b.effect.clone());
                }
            }
        } else if cp.effect != "sync_step" {
            out.insert(cp.effect.clone());
        }
    }
    out
}

fn collect_observable_effect_sites(ir: &IrModule) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for flow in &ir.flows {
        for eff in flow_effect_names(flow) {
            out.insert(format!("{}::{eff}", flow.name));
        }
    }
    out
}

fn is_synthetic_auto_invariant(id: &str) -> bool {
    let base_id = id.strip_prefix("CONCURRENT_").unwrap_or(id);
    base_id == "INV_TEARDOWN_CLEAN"
        || base_id.starts_with("INV_CANCEL_SAFE_")
        || base_id.starts_with("INV_SYNC_")
}

fn is_synthetic_auto_liveness(id: &str) -> bool {
    id.starts_with("LIVE_CANCEL_RECOVERY_")
}

fn is_explicit_contract_violation(kind: GraphLintKind, id: &str) -> bool {
    match kind {
        GraphLintKind::InvariantViolation => !is_synthetic_auto_invariant(id),
        GraphLintKind::LivenessViolation => !is_synthetic_auto_liveness(id),
        _ => false,
    }
}

fn index_violations(
    analysis: &StateGraphAnalysis,
) -> BTreeMap<(GraphLintKind, String), &GraphLintViolation> {
    let mut map: BTreeMap<(GraphLintKind, String), &GraphLintViolation> = BTreeMap::new();
    for v in &analysis.violations {
        let key = (v.kind, canonical_lint_violation_id(v.kind, &v.id));
        map.entry(key)
            .and_modify(|existing| {
                if v.confidence == TraceConfidence::Exact {
                    *existing = v;
                }
            })
            .or_insert(v);
    }
    map
}

fn types_domain_compatible(
    a: &TypeExpr,
    b: &TypeExpr,
    base_ir: &IrModule,
    head_ir: &IrModule,
) -> bool {
    if a == b {
        if let TypeExpr::Named(en) = a
            && let (Some(bv), Some(hv)) = (base_ir.enums.get(en), head_ir.enums.get(en))
        {
            return bv == hv;
        }
        return true;
    }
    false
}

fn enumerate_domain_assignments(
    ir: &IrModule,
    fields: &BTreeSet<String>,
    init: &BTreeMap<String, Value>,
    max_u64_bound: u64,
    max_states: usize,
) -> (Vec<BTreeMap<String, Value>>, bool) {
    let field_map: BTreeMap<&str, &TypeExpr> = ir
        .fields
        .iter()
        .map(|f| (f.name.as_str(), &f.ty))
        .collect();

    let mut assignments: Vec<BTreeMap<String, Value>> = vec![BTreeMap::new()];
    let mut truncated = false;

    for fname in fields {
        let Some(ty) = field_map.get(fname.as_str()) else {
            continue;
        };
        let vals = finite_domain_values(ty, ir, init.get(fname), max_u64_bound);
        let mut next = Vec::new();
        for base in &assignments {
            for val in &vals {
                if next.len() >= max_states {
                    truncated = true;
                    break;
                }
                let mut m = base.clone();
                m.insert(fname.clone(), val.clone());
                next.push(m);
            }
            if truncated {
                break;
            }
        }
        assignments = next;
    }
    (assignments, truncated)
}

fn finite_domain_values(
    ty: &TypeExpr,
    ir: &IrModule,
    init_val: Option<&Value>,
    max_u64_bound: u64,
) -> Vec<Value> {
    match ty {
        TypeExpr::Bool => vec![Value::Bool(false), Value::Bool(true)],
        TypeExpr::U64 => (0..=max_u64_bound).map(Value::U64).collect(),
        TypeExpr::String => {
            let mut v = vec![Value::Str(String::new()), Value::Str("x".to_string())];
            if let Some(iv) = init_val
                && !v.contains(iv)
            {
                v.push(iv.clone());
            }
            v
        }
        TypeExpr::Unit => vec![Value::Unit],
        TypeExpr::Option(inner) => {
            let mut out = vec![Value::None];
            for iv in finite_domain_values(inner, ir, None, max_u64_bound.min(1)) {
                out.push(Value::Some(Box::new(iv)));
            }
            out
        }
        TypeExpr::Secret(inner) => finite_domain_values(inner, ir, None, max_u64_bound.min(1))
            .into_iter()
            .map(|v| Value::Secret(Box::new(v)))
            .collect(),
        TypeExpr::Named(name) => {
            if let Some(variants) = ir.enums.get(name) {
                variants
                    .iter()
                    .map(|v| Value::Enum {
                        enum_name: name.clone(),
                        variant: v.clone(),
                    })
                    .collect()
            } else if ir.opaques.contains(name) {
                vec![Value::Opaque(name.clone())]
            } else if let Some(iv) = init_val {
                vec![iv.clone()]
            } else {
                vec![Value::Unit]
            }
        }
        TypeExpr::Set(elem) => {
            let mut out = vec![Value::Set(BTreeSet::new())];
            let elems = finite_domain_values(elem, ir, None, max_u64_bound.min(1));
            for e in elems.into_iter().take(2) {
                let mut s = BTreeSet::new();
                s.insert(e);
                out.push(Value::Set(s));
            }
            out
        }
        TypeExpr::Map(_, _) => {
            let mut out = vec![Value::Map(BTreeMap::new())];
            if let Some(iv) = init_val
                && !out.contains(iv)
            {
                out.push(iv.clone());
            }
            out
        }
    }
}

pub(crate) fn collect_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(name) => {
            out.insert(name.clone());
        }
        Expr::Unary { expr, .. } => collect_expr_idents(expr, out),
        Expr::Binary { left, right, .. } => {
            collect_expr_idents(left, out);
            collect_expr_idents(right, out);
        }
        Expr::FieldAccess { receiver, .. } => collect_expr_idents(receiver, out),
        Expr::FnCall { args, .. } => {
            for a in args {
                collect_expr_idents(a, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_expr_idents(receiver, out);
            for a in args {
                collect_expr_idents(a, out);
            }
        }
        Expr::Some(inner) | Expr::Secret(inner) => collect_expr_idents(inner, out),
        Expr::SetLit(elems) => {
            for e in elems {
                collect_expr_idents(e, out);
            }
        }
        Expr::MapLit(entries) => {
            for (k, v) in entries {
                collect_expr_idents(k, out);
                collect_expr_idents(v, out);
            }
        }
        Expr::StructLit { fields, .. } => {
            for (_, v) in fields {
                collect_expr_idents(v, out);
            }
        }
        Expr::Quantifier { body, domain, .. } => {
            collect_expr_idents(body, out);
            if let crate::ast::QuantifierDomain::Expr(e) = domain {
                collect_expr_idents(e, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_idents(cond, out);
            collect_expr_idents(then_expr, out);
            collect_expr_idents(else_expr, out);
        }
        Expr::Bool(_)
        | Expr::U64(_)
        | Expr::Str(_)
        | Expr::Unit
        | Expr::None
        | Expr::Opaque(_)
        | Expr::EnumVariant { .. } => {}
    }
}

fn format_witness_inline(w: &BTreeMap<String, String>) -> String {
    w.iter()
        .map(|(k, v)| format!("{k}={v}"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Format a `ContractDiffReport` as machine-readable JSON.
pub fn format_contract_diff_json(report: &ContractDiffReport) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    let _ = writeln!(out, "  \"type_name\": \"{}\",", json_esc(&report.type_name));
    let _ = writeln!(
        out,
        "  \"contract_strength\": \"{}\",",
        report.contract_strength.as_str()
    );
    let _ = writeln!(
        out,
        "  \"blocking_guard_regressions\": {},",
        report.has_blocking_regressions()
    );
    let _ = writeln!(
        out,
        "  \"entailment_states_checked\": {},",
        report.entailment_states_checked
    );
    let _ = writeln!(
        out,
        "  \"entailment_truncated\": {},",
        report.entailment_truncated
    );
    if let Some(m) = &report.mutation_delta {
        let _ = writeln!(
            out,
            "  \"mutation_delta\": {{\"base_killed\": {}, \"base_total\": {}, \"base_score_pct\": {}, \"head_killed\": {}, \"head_total\": {}, \"head_score_pct\": {}}},",
            m.base_killed,
            m.base_total,
            m.base_score_pct,
            m.head_killed,
            m.head_total,
            m.head_score_pct
        );
    } else {
        out.push_str("  \"mutation_delta\": null,\n");
    }
    let _ = writeln!(
        out,
        "  \"reachable_states\": {{\"base\": {}, \"head\": {}}},",
        report.behavior_delta.base_reachable_states, report.behavior_delta.head_reachable_states
    );
    out.push_str("  \"guard_regressions\": [");
    for (idx, r) in report.regressions.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let witness_json = match &r.witness_state {
            Some(w) => {
                let pairs: Vec<String> = w
                    .iter()
                    .map(|(k, v)| format!("\"{}\": \"{}\"", json_esc(k), json_esc(v)))
                    .collect();
                format!("{{{}}}", pairs.join(", "))
            }
            None => "null".to_string(),
        };
        let exempt_json = match &r.exempted_by {
            Some(e) => format!("\"{}\"", json_esc(e)),
            None => "null".to_string(),
        };
        let _ = write!(
            out,
            "\n    {{\"category\": \"{}\", \"code\": \"{}\", \"fingerprint\": \"{}\", \"subject\": \"{}\", \"message\": \"{}\", \"witness_state\": {}, \"exempted_by\": {}}}",
            r.kind.category(),
            r.kind.code(),
            json_esc(&r.fingerprint),
            json_esc(&r.subject),
            json_esc(&r.message),
            witness_json,
            exempt_json
        );
    }
    if !report.regressions.is_empty() {
        out.push('\n');
        out.push_str("  ");
    }
    out.push_str("]\n}\n");
    out
}

/// Render a compact 1-screen Human-at-the-Seam PR Review Card (Markdown + Mermaid).
pub fn format_seam_review_card(
    diff_base: &str,
    reports: &[ContractDiffReport],
    new_count: usize,
    fixed_count: usize,
    pre_existing_count: usize,
) -> String {
    let mut out = String::new();
    let has_blocking_guards = reports.iter().any(|r| r.has_blocking_regressions());
    let overall = if new_count > 0 || has_blocking_guards {
        "BLOCKED — HUMAN SEAM REVIEW REQUIRED"
    } else {
        "PASS — VERIFIED SAFE DELTA"
    };

    let _ = writeln!(out, "# ILVM Seam Review Card (`base: {diff_base}`)");
    let _ = writeln!(out);
    let _ = writeln!(out, "**Verdict**: `{overall}`  ");
    let _ = writeln!(
        out,
        "**Violations**: `+{new_count} NEW` · `-{fixed_count} FIXED` · `{pre_existing_count} PRE-EXISTING`  "
    );
    let guard_block_total: usize = reports
        .iter()
        .flat_map(|r| r.regressions.iter())
        .filter(|g| g.exempted_by.is_none())
        .count();
    let _ = writeln!(
        out,
        "**Contract / Precision Guards**: `{guard_block_total} blocking`"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "| Type | Reachable States (`base -> head`) | Contract Strength | Mutation Delta | Dropped Fields / Effects | Guard Regressions |"
    );
    let _ = writeln!(out, "| :--- | :--- | :--- | :--- | :--- | :--- |");
    for r in reports {
        let mut_cell = match &r.mutation_delta {
            Some(m) => format!(
                "{}/{} ({}%) -> {}/{} ({}%)",
                m.base_killed,
                m.base_total,
                m.base_score_pct,
                m.head_killed,
                m.head_total,
                m.head_score_pct
            ),
            None => "—".to_string(),
        };
        let mut dropped_parts = Vec::new();
        if !r.behavior_delta.dropped_fields.is_empty() {
            dropped_parts.push(format!("fields: {}", r.behavior_delta.dropped_fields.join(",")));
        }
        if !r.behavior_delta.dropped_effects.is_empty() {
            dropped_parts.push(format!(
                "effects: {}",
                r.behavior_delta.dropped_effects.join(",")
            ));
        }
        let dropped_cell = if dropped_parts.is_empty() {
            "none".to_string()
        } else {
            dropped_parts.join("; ")
        };
        let guard_count = r
            .regressions
            .iter()
            .filter(|g| g.exempted_by.is_none())
            .count();
        let _ = writeln!(
            out,
            "| `{}` | `{} -> {}` | `{}` | `{}` | `{}` | `{}` |",
            r.type_name,
            r.behavior_delta.base_reachable_states,
            r.behavior_delta.head_reachable_states,
            r.contract_strength.as_str(),
            mut_cell,
            dropped_cell,
            guard_count
        );
    }

    let all_guards: Vec<&GuardRegression> =
        reports.iter().flat_map(|r| r.regressions.iter()).collect();
    if !all_guards.is_empty() {
        let _ = writeln!(out);
        let _ = writeln!(out, "## Anti-Weakening & Anti-Gaming Findings");
        for g in all_guards {
            let status = match &g.exempted_by {
                Some(ex) => format!("EXEMPTED by `{ex}`"),
                None => "BLOCKING".to_string(),
            };
            let _ = writeln!(
                out,
                "- **[{} | {}]** `{}` (`{}`): {}",
                status,
                g.kind.category(),
                g.type_name,
                g.fingerprint,
                g.message
            );
        }
    }

    // Compact Mermaid summary of state/effect delta across reviewed types
    if !reports.is_empty() {
        let _ = writeln!(out);
        let _ = writeln!(out, "```mermaid");
        let _ = writeln!(out, "flowchart LR");
        for (i, r) in reports.iter().enumerate() {
            let status_style = if r.has_blocking_regressions() {
                "BLOCK"
            } else {
                "OK"
            };
            let _ = writeln!(
                out,
                "  B{i}[\"{} base: {} states\"] -->|\"{} | {}\"| H{i}[\"{} head: {} states\"]",
                r.type_name,
                r.behavior_delta.base_reachable_states,
                r.contract_strength.as_str(),
                status_style,
                r.type_name,
                r.behavior_delta.head_reachable_states
            );
        }
        let _ = writeln!(out, "```");
    }

    out
}
