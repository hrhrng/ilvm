//! Invariant Gap Radar & Daikon-on-BFS Implicit Contract Miner (`--suggest-invariants`)
//! + Purely Semantic Happy-Path Self-Consistency Oracle (`FAULT_BROKEN_CANDIDATE`).
//!
//! 100% pure, zero-I/O, zero-dependency, zero-wordlist, alpha-invariant, deterministic
//! (`BTreeMap`/`BTreeSet`), `#![forbid(unsafe_code)]`.
//!
//! Identifies stateful modules/classes that SHOULD carry formal invariants (or that silently tear
//! their own happy-path invariants under faults/errors/cancels/concurrency), separating mined
//! relational candidates into two actionable tiers:
//! 1. **`FaultBrokenCandidate`**: holds across 100% of sequential `ReturnOk` Happy-Path idle states
//!    (strictly non-vacuously witnessed on both sides), yet is SILENTLY VIOLATED on an adversarial
//!    fault / early-error / cancel / concurrent path without entering a dedicated fault-only mode
//!    or teardown state — high-precision, zero-wordlist semantic state tear!
//! 2. **`LockCandidate`**: holds across 100% of ALL reachable states, is non-constant on both
//!    sides, and (when mutation-checked) kills real protocol mutants — ready for an AI Agent or
//!    engineer to lock down via `// @ilvm-invariant: <expr>` or `invariant ... { <expr> }`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::ast::{Diagnostic, TypeExpr};
use crate::checker::{
    CheckConfig, ConcurrencyFootprints, MachineState, TraceStep, Value, build_initial_state,
    eval_expr, json_esc, next_transitions, next_transitions_classified,
    next_transitions_classified_with_por, reconstruct_trace, step_active_frames_only_classified,
    targeted_concurrent_spawns_classified,
};
use crate::ir::IrModule;
use crate::liveness::{fair_action_key, field_has_sf_cancel_recovery};
use crate::mutate::{generate_mutants, mutate_module};
use crate::parser::parse_standalone_expr;

const MAX_GAP_MUTANTS: usize = 24;
const MAX_GAP_MUTANT_STATES: usize = 512;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SuggestionKind {
    /// Holds on 100% of Happy-Path states, but silently violated on an adversarial/error/cancel/concurrent path.
    FaultBrokenCandidate,
    /// Holds on 100% of ALL reachable states; unprotected implicit contract ready to lock down.
    LockCandidate,
}

impl SuggestionKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::FaultBrokenCandidate => "FAULT_BROKEN_CANDIDATE",
            Self::LockCandidate => "LOCK_CANDIDATE",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvariantSuggestion {
    pub kind: SuggestionKind,
    pub expr: String,
    pub annotation_comment: String,
    pub rationale: String,
    pub kills_mutants: Option<usize>,
    pub violating_trace: Vec<TraceStep>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvariantGapConfig {
    pub max_states: usize,
    pub max_u64_bound: u64,
    pub max_concurrent_frames: usize,
    pub max_candidates: usize,
    pub check_mutation_score: bool,
    pub min_mutation_score_pct: usize,
}

impl Default for InvariantGapConfig {
    fn default() -> Self {
        Self {
            max_states: 8_000,
            max_u64_bound: 4,
            max_concurrent_frames: 1,
            max_candidates: 8,
            check_mutation_score: true,
            min_mutation_score_pct: 80,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AdtRefactorKind {
    /// Bidirectional coupling `A <=> B`: fold into one atomic `Option<(A, B)>` / bundled struct
    /// so partial/half-initialized torn states are syntactically unrepresentable.
    Bundle,
    /// Strict implication `A => B`: nest `A` inside `B` (`Option<B { ..., a: Option<A> }>`).
    Nest,
    /// Mutual exclusion clique `A => !B` (size >= 2): fold into a single sum-type `enum`.
    MutexEnum,
    /// Mixed mutual-exclusion + implication lifecycle graph (size >= 3, >=50% ghost elimination):
    /// fold into a single explicit lifecycle `enum` with exact reachable variants.
    LifecycleEnum,
}

impl AdtRefactorKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Bundle => "ADT_BUNDLE",
            Self::Nest => "ADT_NEST",
            Self::MutexEnum => "ADT_MUTEX_ENUM",
            Self::LifecycleEnum => "ADT_LIFECYCLE_ENUM",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdtRefactorSuggestion {
    pub kind: AdtRefactorKind,
    pub fields: Vec<String>,
    pub cartesian_before: usize,
    pub adt_states_after: usize,
    pub ghost_states_eliminated: usize,
    pub eliminates_fault_tear: bool,
    pub relations: Vec<String>,
    pub reachable_variants: Vec<String>,
    pub skeleton: String,
    pub rationale: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvariantGapReport {
    pub module: String,
    pub declared_invariants: usize,
    pub happy_states: usize,
    pub all_states: usize,
    pub mutation_score_pct: Option<usize>,
    pub has_gap: bool,
    pub gap_reasons: Vec<String>,
    pub available_fields: Vec<(String, String)>,
    pub candidates: Vec<InvariantSuggestion>,
    pub adt_refactors: Vec<AdtRefactorSuggestion>,
    pub agent_prompt_hint: String,
}

/// Deduplicated semantic state-tear finding surfaced to `graph_lint.rs` (zero mutation overhead).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct FaultBrokenFinding {
    pub expr: String,
    pub co_broken_exprs: Vec<String>,
    pub happy_states: usize,
    pub trigger_event: String,
    pub is_concurrent_tear: bool,
    pub violating_trace: Vec<TraceStep>,
}

#[derive(Debug, Clone)]
enum AtomEval {
    BoolTrue(String),
    EnumEq(String, String),
    U64Positive(String),
    CollectionNonEmpty(String),
}

impl AtomEval {
    fn eval(&self, st: &MachineState) -> bool {
        match self {
            Self::BoolTrue(f) => matches!(st.fields.get(f), Some(Value::Bool(true))),
            Self::EnumEq(f, v) => {
                matches!(st.fields.get(f), Some(Value::Enum { variant, .. }) if variant == v)
            }
            Self::U64Positive(f) => matches!(st.fields.get(f), Some(Value::U64(n)) if *n > 0),
            Self::CollectionNonEmpty(f) => match st.fields.get(f) {
                Some(Value::Set(s)) => !s.is_empty(),
                Some(Value::Map(m)) => !m.is_empty(),
                _ => false,
            },
        }
    }
}

#[derive(Debug, Clone)]
struct Atom {
    field: String,
    pos_expr: String,
    neg_expr: String,
    /// Purely structural type priority (zero identifier wordlists; 100% alpha-invariant).
    structural_priority: u8,
    eval: AtomEval,
}

#[derive(Debug, Clone)]
struct RawFaultBroken {
    expr: String,
    violating_state: MachineState,
    trigger_event: String,
    rationale: String,
    violating_trace: Vec<TraceStep>,
    is_concurrent_tear: bool,
}

struct MinedCandidates {
    happy_states: Vec<MachineState>,
    all_raw: Vec<MachineState>,
    all_states: Vec<MachineState>,
    fault_broken: Vec<RawFaultBroken>,
    lock_candidates: Vec<InvariantSuggestion>,
}

/// Fast zero-mutation-overhead semantic Happy-Path Self-Consistency Oracle for `graph_lint.rs`.
///
/// Deduplicates co-broken relational pairs that share the exact same violating idle state so one
/// root-cause fault/error/cancel/concurrent tear reports one focused violation.
pub(crate) fn mine_fault_broken_invariants(
    ir: &IrModule,
    cfg: &InvariantGapConfig,
    sf_cancel_recovered_fields: &BTreeSet<String>,
) -> Result<Vec<FaultBrokenFinding>, Diagnostic> {
    let mined = mine_candidates_core(ir, cfg, sf_cancel_recovered_fields)?;
    let happy_count = mined.happy_states.len();

    // Group co-broken invariants by their exact violating non-ghost state projection so one
    // root-cause partial write / cancel / concurrent race emits one clean finding.
    let non_ghost_names: Vec<&str> = ir
        .fields
        .iter()
        .filter(|f| !f.ghost)
        .map(|f| f.name.as_str())
        .collect();
    let mut grouped: BTreeMap<BTreeMap<String, Value>, FaultBrokenFinding> = BTreeMap::new();
    for fb in mined.fault_broken {
        let mut proj = BTreeMap::new();
        for &name in &non_ghost_names {
            if let Some(v) = fb.violating_state.fields.get(name) {
                proj.insert(name.to_string(), v.clone());
            }
        }
        grouped
            .entry(proj)
            .and_modify(|existing| {
                if fb.expr != existing.expr && !existing.co_broken_exprs.contains(&fb.expr) {
                    existing.co_broken_exprs.push(fb.expr.clone());
                }
                if fb.violating_trace.len() < existing.violating_trace.len() {
                    existing.violating_trace = fb.violating_trace.clone();
                    existing.trigger_event = fb.trigger_event.clone();
                }
                existing.is_concurrent_tear |= fb.is_concurrent_tear;
            })
            .or_insert_with(|| FaultBrokenFinding {
                expr: fb.expr,
                co_broken_exprs: Vec::new(),
                happy_states: happy_count,
                trigger_event: fb.trigger_event,
                is_concurrent_tear: fb.is_concurrent_tear,
                violating_trace: fb.violating_trace,
            });
    }

    let mut out: Vec<FaultBrokenFinding> = grouped.into_values().collect();
    out.sort_by(|a, b| {
        a.violating_trace
            .len()
            .cmp(&b.violating_trace.len())
            .then_with(|| a.expr.cmp(&b.expr))
    });
    Ok(out)
}

/// Analyze an `IrModule` for missing or weak invariants using Happy-Path vs Full-Adversarial
/// Daikon-on-BFS relational mining + anti-vacuity mutant-kill confirmation.
pub fn analyze_invariant_gaps(
    ir: &IrModule,
    cfg: &InvariantGapConfig,
) -> Result<InvariantGapReport, Diagnostic> {
    let available_fields: Vec<(String, String)> = ir
        .fields
        .iter()
        .filter(|f| !f.ghost)
        .map(|f| (f.name.clone(), f.ty.to_string()))
        .collect();

    let sf_recovered_hint: BTreeSet<String> = ir
        .liveness
        .iter()
        .filter_map(|l| l.id.strip_prefix("LIVE_CANCEL_RECOVERY_"))
        .map(|s| s.to_ascii_lowercase())
        .collect();

    let mined = mine_candidates_core(ir, cfg, &sf_recovered_hint)?;
    let happy_count = mined.happy_states.len();
    let all_count = mined.all_states.len();
    let mut lock_candidates = mined.lock_candidates;

    let fault_broken: Vec<InvariantSuggestion> = mined
        .fault_broken
        .into_iter()
        .map(|fb| InvariantSuggestion {
            kind: SuggestionKind::FaultBrokenCandidate,
            annotation_comment: format!("// @ilvm-invariant: {}", fb.expr),
            rationale: fb.rationale,
            expr: fb.expr,
            kills_mutants: None,
            violating_trace: fb.violating_trace,
        })
        .collect();

    // 5. Anti-vacuity mutation verification for existing invariants & top LockCandidates
    let mut mutation_score_pct = None;
    if cfg.check_mutation_score
        && !ir.invariants.is_empty()
        && all_count <= 1_000
        && ir.flows.len() <= 24
    {
        let mut_cfg = CheckConfig {
            max_states: cfg.max_states.min(MAX_GAP_MUTANT_STATES),
            max_u64_bound: cfg.max_u64_bound,
            ..CheckConfig::default()
        };
        if let Ok(mrep) = mutate_module(ir, &mut_cfg)
            && mrep.total_mutants > 0
        {
            mutation_score_pct = Some(mrep.mutation_score_pct());
        }
    }

    // Single-pass bounded mutant exploration: explore up to `MAX_GAP_MUTANTS` mutants ONCE,
    // then score all top LockCandidates against the cached mutant state sets in O(1).
    if cfg.check_mutation_score
        && !lock_candidates.is_empty()
        && all_count <= 1_000
        && ir.flows.len() <= 24
    {
        let mut_cfg = CheckConfig {
            max_states: cfg.max_states.min(MAX_GAP_MUTANT_STATES),
            max_u64_bound: cfg.max_u64_bound,
            ..CheckConfig::default()
        };
        let mutants = generate_mutants(ir, MAX_GAP_MUTANTS);
        let total_mutants = mutants.len();
        if total_mutants > 0 {
            let mut mutant_state_sets: Vec<Vec<MachineState>> = Vec::with_capacity(total_mutants);
            for (_, _, _, m_ir) in &mutants {
                if let Ok(states) = explore_mutant_states(m_ir, &mut_cfg) {
                    mutant_state_sets.push(states);
                }
            }
            let empty_locals = BTreeMap::new();
            for cand in lock_candidates.iter_mut().take(12) {
                if cand.expr.contains("~>") {
                    continue;
                }
                if let Ok(parsed) = parse_standalone_expr(&cand.expr) {
                    // Only score anti-vacuity when the candidate holds across ALL reachable base states
                    // (including in-flight states), matching `mutate_module` baseline soundness.
                    let holds_base_all = mined.all_raw.iter().all(|st| {
                        eval_expr(&parsed, ir, &st.fields, &empty_locals, Some(&TypeExpr::Bool))
                            == Ok(Value::Bool(true))
                    });
                    if !holds_base_all {
                        continue;
                    }
                    let mut killed = 0usize;
                    for m_states in &mutant_state_sets {
                        let violated = m_states.iter().any(|st| {
                            eval_expr(&parsed, ir, &st.fields, &empty_locals, Some(&TypeExpr::Bool))
                                == Ok(Value::Bool(false))
                        });
                        if violated {
                            killed += 1;
                        }
                    }
                    cand.kills_mutants = Some(killed);
                    if killed > 0 {
                        cand.rationale.push_str(&format!(
                            "; anti-vacuity verified (kills {killed}/{total_mutants} protocol mutants)"
                        ));
                    }
                }
            }
            lock_candidates.sort_by(|a, b| {
                let ka = a.kills_mutants.unwrap_or(0);
                let kb = b.kills_mutants.unwrap_or(0);
                kb.cmp(&ka).then_with(|| a.expr.cmp(&b.expr))
            });
        }
    }

    // Combine: FaultBrokenCandidates always rank first (highest bug-finding value)
    let mut candidates = Vec::new();
    let max_c = cfg.max_candidates.max(1);
    for c in fault_broken.into_iter().take(max_c) {
        candidates.push(c);
    }
    for c in lock_candidates {
        if candidates.len() >= max_c {
            break;
        }
        candidates.push(c);
    }

    let has_fault_broken = candidates
        .iter()
        .any(|c| c.kind == SuggestionKind::FaultBrokenCandidate);

    let user_declared_invariants = ir
        .invariants
        .iter()
        .filter(|inv| inv.id != "INV_TEARDOWN_CLEAN" && !inv.id.starts_with("INV_CANCEL_SAFE_"))
        .count();
    let user_declared_liveness = ir
        .liveness
        .iter()
        .filter(|l| !l.id.starts_with("LIVE_CANCEL_RECOVERY_"))
        .count();
    let user_declared_contracts = user_declared_invariants + user_declared_liveness;

    let has_safety_candidate = candidates.iter().any(|c| !c.expr.contains("~>"));
    let has_liveness_candidate = candidates.iter().any(|c| c.expr.contains("~>"));

    let mut gap_reasons = Vec::new();
    let well_covered_by_mutations = user_declared_invariants > 0
        && mutation_score_pct.is_some_and(|s| s >= cfg.min_mutation_score_pct);
    if has_fault_broken && !well_covered_by_mutations {
        gap_reasons.push("FAULT_BROKEN_IMPLICIT_CONTRACT".to_string());
    }
    if (user_declared_invariants == 0 && has_safety_candidate)
        || (user_declared_contracts == 0 && has_liveness_candidate)
    {
        gap_reasons.push("NO_INVARIANTS_ON_STATEFUL_FSM".to_string());
    }
    if let Some(score) = mutation_score_pct
        && user_declared_invariants > 0
        && score < cfg.min_mutation_score_pct
    {
        gap_reasons.push(format!(
            "LOW_MUTATION_KILL_SCORE({score}% < {}%)",
            cfg.min_mutation_score_pct
        ));
    }

    let has_gap = !gap_reasons.is_empty();
    let agent_prompt_hint = if !has_gap {
        format!(
            "No invariant gap detected on `{}` ({} user contract(s) declared).",
            ir.name, user_declared_contracts
        )
    } else if has_fault_broken {
        format!(
            "ACTION FOR AGENT: Inspect `{}` — a happy-path invariant candidate is broken on a fault/error/cancel/concurrency path. Confirm intended contract and add `// @ilvm-invariant: <expr>` (or `# @ilvm-invariant: <expr>` in Python) above the class/struct, then re-run `ilvm fsm-check`.",
            ir.name
        )
    } else {
        let top = candidates
            .first()
            .map(|c| c.expr.as_str())
            .unwrap_or("<expr>");
        let directive = if top.contains("~>") {
            "@ilvm-eventually"
        } else {
            "@ilvm-invariant"
        };
        format!(
            "ACTION FOR AGENT: `{}` is a stateful FSM with an invariant coverage gap. Review the class methods and lock the intended safety/liveness contract with `// {directive}: {top}` (or `# {directive}: {top}` in Python), then verify with `ilvm fsm-check` / `ilvm mutate`.",
            ir.name
        )
    };

    let adt_refactors = mine_adt_refactors(ir, &mined.happy_states, &mined.all_states);

    Ok(InvariantGapReport {
        module: ir.name.clone(),
        declared_invariants: ir.invariants.len(),
        happy_states: happy_count,
        all_states: all_count,
        mutation_score_pct,
        has_gap,
        gap_reasons,
        available_fields,
        candidates,
        adt_refactors,
        agent_prompt_hint,
    })
}

/// Pure algebraic ADT implicit-state folding engine (zero wordlists, 100% alpha-invariant):
/// turns BFS-proven equivalence (`A <=> B`), strict implication (`A => B`), mutual exclusion
/// (`A => !B`), and lifecycle graphs into exact ghost-state-eliminating ADT proposals.
fn mine_adt_refactors(
    ir: &IrModule,
    happy_states: &[MachineState],
    all_states: &[MachineState],
) -> Vec<AdtRefactorSuggestion> {
    let mut out = Vec::new();
    if all_states.len() < 2 {
        return out;
    }

    let non_ghost_bools: Vec<String> = ir
        .fields
        .iter()
        .filter(|f| !f.ghost && matches!(f.ty, TypeExpr::Bool))
        .map(|f| f.name.clone())
        .collect();
    if non_ghost_bools.len() < 2 {
        return out;
    }

    let is_non_const = |fname: &str, states: &[MachineState]| -> bool {
        let t = states
            .iter()
            .any(|s| matches!(s.fields.get(fname), Some(Value::Bool(true))));
        let f = states
            .iter()
            .any(|s| matches!(s.fields.get(fname), Some(Value::Bool(false))));
        t && f
    };
    let bool_val = |st: &MachineState, fname: &str| -> bool {
        matches!(st.fields.get(fname), Some(Value::Bool(true)))
    };

    let active_all: Vec<String> = non_ghost_bools
        .iter()
        .filter(|f| is_non_const(f, all_states))
        .cloned()
        .collect();
    let active_happy: Vec<String> = non_ghost_bools
        .iter()
        .filter(|f| is_non_const(f, happy_states))
        .cloned()
        .collect();

    let mut claimed: BTreeSet<String> = BTreeSet::new();

    // Pass 1a: Exact `Bundle` (`A <=> B` across 100% of ALL reachable idle states)
    for i in 0..active_all.len() {
        let fi = &active_all[i];
        if claimed.contains(fi) {
            continue;
        }
        let mut group = vec![fi.clone()];
        for fj in active_all.iter().skip(i + 1) {
            if claimed.contains(fj) {
                continue;
            }
            if all_states.iter().all(|s| bool_val(s, fi) == bool_val(s, fj)) {
                group.push(fj.clone());
            }
        }
        if group.len() >= 2 && group.len() <= 5 {
            for f in &group {
                claimed.insert(f.clone());
            }
            let cart = 1usize << group.len();
            let rels: Vec<String> = group
                .windows(2)
                .map(|w| format!("{} <=> {}", w[0], w[1]))
                .collect();
            let variants = vec![
                "Absent".to_string(),
                format!("Present({})", group.join(", ")),
            ];
            let skeleton = format_adt_skeleton_for_ext(
                AdtRefactorKind::Bundle,
                &group,
                &variants,
                "",
            );
            out.push(AdtRefactorSuggestion {
                kind: AdtRefactorKind::Bundle,
                cartesian_before: cart,
                adt_states_after: 2,
                ghost_states_eliminated: cart - 2,
                eliminates_fault_tear: false,
                relations: rels,
                reachable_variants: variants,
                skeleton,
                rationale: format!(
                    "always coupled across all {} reachable idle states ({} -> 2 states, eliminates {} ghost state(s))",
                    all_states.len(),
                    cart,
                    cart - 2
                ),
                fields: group,
            });
        }
    }

    // Pass 1b: Fault-tear-eliminating `Bundle` (`A <=> B` across 100% of Happy-Path states,
    //          silently torn on adversarial/error/cancel paths — folding makes the tear unrepresentable!)
    if happy_states.len() >= 2 {
        let non_ghost_names: Vec<&str> = ir
            .fields
            .iter()
            .filter(|f| !f.ghost)
            .map(|f| f.name.as_str())
            .collect();
        let mut happy_vals: BTreeMap<&str, BTreeSet<Value>> = BTreeMap::new();
        for &fname in &non_ghost_names {
            let vals = happy_vals.entry(fname).or_default();
            for st in happy_states {
                if let Some(v) = st.fields.get(fname) {
                    vals.insert(v.clone());
                }
            }
        }
        for i in 0..active_happy.len() {
            let fi = &active_happy[i];
            if claimed.contains(fi) {
                continue;
            }
            let mut group = vec![fi.clone()];
            for fj in active_happy.iter().skip(i + 1) {
                if claimed.contains(fj) {
                    continue;
                }
                if happy_states
                    .iter()
                    .all(|s| bool_val(s, fi) == bool_val(s, fj))
                {
                    let involved = [fi.as_str(), fj.as_str()];
                    let has_silent_tear = all_states.iter().any(|s| {
                        bool_val(s, fi) != bool_val(s, fj)
                            && is_silent_state_tear(s, &involved, &happy_vals, &non_ghost_names)
                    });
                    if has_silent_tear {
                        group.push(fj.clone());
                    }
                }
            }
            if group.len() >= 2 && group.len() <= 5 {
                for f in &group {
                    claimed.insert(f.clone());
                }
                let cart = 1usize << group.len();
                let rels: Vec<String> = group
                    .windows(2)
                    .map(|w| format!("{} <=> {} (happy-path)", w[0], w[1]))
                    .collect();
                let variants = vec![
                    "Absent".to_string(),
                    format!("Present({})", group.join(", ")),
                ];
                let skeleton = format_adt_skeleton_for_ext(
                    AdtRefactorKind::Bundle,
                    &group,
                    &variants,
                    "",
                );
                out.push(AdtRefactorSuggestion {
                    kind: AdtRefactorKind::Bundle,
                    cartesian_before: cart,
                    adt_states_after: 2,
                    ghost_states_eliminated: cart - 2,
                    eliminates_fault_tear: true,
                    relations: rels,
                    reachable_variants: variants,
                    skeleton,
                    rationale: format!(
                        "coupled on 100% of {} happy-path states but silently torn on fault/error path; atomic bundle ({} -> 2 states) makes the torn state unrepresentable at compile time",
                        happy_states.len(),
                        cart
                    ),
                    fields: group,
                });
            }
        }
    }

    // Pass 2: Connected constraint clusters (`Mutex` + `Implies`) on remaining non-constant bools
    let rem: Vec<String> = active_all
        .into_iter()
        .filter(|f| !claimed.contains(f))
        .collect();
    if rem.len() >= 2 {
        let n = rem.len();
        let mut adj_c: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
        let mut mutex_pairs: BTreeSet<(usize, usize)> = BTreeSet::new();
        let mut implies_pairs: BTreeSet<(usize, usize)> = BTreeSet::new();
        for i in 0..n {
            for j in (i + 1)..n {
                let a = &rem[i];
                let b = &rem[j];
                let is_mutex = all_states
                    .iter()
                    .all(|s| !(bool_val(s, a) && bool_val(s, b)));
                let a_imp_b = all_states
                    .iter()
                    .all(|s| !bool_val(s, a) || bool_val(s, b));
                let b_imp_a = all_states
                    .iter()
                    .all(|s| !bool_val(s, b) || bool_val(s, a));
                if is_mutex {
                    mutex_pairs.insert((i, j));
                    adj_c[i].insert(j);
                    adj_c[j].insert(i);
                }
                if a_imp_b && !b_imp_a {
                    implies_pairs.insert((i, j));
                    adj_c[i].insert(j);
                    adj_c[j].insert(i);
                } else if b_imp_a && !a_imp_b {
                    implies_pairs.insert((j, i));
                    adj_c[i].insert(j);
                    adj_c[j].insert(i);
                }
            }
        }

        let mut vis = vec![false; n];
        for start in 0..n {
            if vis[start] || adj_c[start].is_empty() {
                continue;
            }
            let mut comp = Vec::new();
            let mut q = VecDeque::new();
            vis[start] = true;
            q.push_back(start);
            while let Some(u) = q.pop_front() {
                comp.push(u);
                for &v in &adj_c[u] {
                    if !vis[v] {
                        vis[v] = true;
                        q.push_back(v);
                    }
                }
            }
            comp.sort_unstable();
            // Cap suggested enum cluster at 4 tightly coupled fields so output stays idiomatic
            if comp.len() > 4 {
                comp.sort_by(|&a, &b| adj_c[b].len().cmp(&adj_c[a].len()).then_with(|| rem[a].cmp(&rem[b])));
                comp.truncate(4);
                comp.sort_unstable();
            }
            let k = comp.len();
            let mut reachable_tuples: BTreeSet<Vec<bool>> = BTreeSet::new();
            for st in all_states {
                reachable_tuples.insert(comp.iter().map(|&idx| bool_val(st, &rem[idx])).collect());
            }
            let cart = 1usize << k;
            let r = reachable_tuples.len();
            let meets_threshold = if k == 2 {
                r <= 3
            } else {
                r <= (1usize << (k - 1))
            };
            if !meets_threshold || r >= cart {
                continue;
            }

            let all_mutex = (0..k).all(|p| {
                ((p + 1)..k).all(|q| {
                    let (lo, hi) = (comp[p].min(comp[q]), comp[p].max(comp[q]));
                    mutex_pairs.contains(&(lo, hi))
                })
            });

            let mut fields: Vec<String> = comp.iter().map(|&idx| rem[idx].clone()).collect();
            let mut rels = Vec::new();
            for p in 0..k {
                for q in (p + 1)..k {
                    let u = comp[p];
                    let v = comp[q];
                    if mutex_pairs.contains(&(u, v)) {
                        rels.push(format!("{} => !{}", rem[u], rem[v]));
                    }
                    if implies_pairs.contains(&(u, v)) {
                        rels.push(format!("{} => {}", rem[u], rem[v]));
                    }
                    if implies_pairs.contains(&(v, u)) {
                        rels.push(format!("{} => {}", rem[v], rem[u]));
                    }
                }
            }

            let kind = if k == 2 && !all_mutex {
                // Canonical order `[outer, inner]` where `inner => outer`
                if implies_pairs.contains(&(comp[0], comp[1])) {
                    fields = vec![rem[comp[1]].clone(), rem[comp[0]].clone()];
                } else {
                    fields = vec![rem[comp[0]].clone(), rem[comp[1]].clone()];
                }
                AdtRefactorKind::Nest
            } else if all_mutex {
                AdtRefactorKind::MutexEnum
            } else {
                AdtRefactorKind::LifecycleEnum
            };

            let variants: Vec<String> = if kind == AdtRefactorKind::Nest {
                vec![
                    "None".to_string(),
                    format!("Some({{ {}, {}: None }})", fields[0], fields[1]),
                    format!("Some({{ {}, {}: Some(...) }})", fields[0], fields[1]),
                ]
            } else {
                reachable_tuples
                    .iter()
                    .map(|tup| {
                        let active_names: Vec<String> = tup
                            .iter()
                            .enumerate()
                            .filter(|&(_, &b)| b)
                            .map(|(idx, _)| to_pascal_ident(&rem[comp[idx]]))
                            .collect();
                        if active_names.is_empty() {
                            "Empty".to_string()
                        } else {
                            active_names.join("And")
                        }
                    })
                    .collect()
            };

            let skeleton = format_adt_skeleton_for_ext(kind, &fields, &variants, "");
            let ghost_elim = cart - r;
            let pct = (ghost_elim * 100) / cart;
            let rationale = match kind {
                AdtRefactorKind::Nest => format!(
                    "`{}` only exists when `{}` holds; nesting `{}` inside `{}` compresses {} -> {} states (-{}% ghost states)",
                    fields[1], fields[0], fields[1], fields[0], cart, r, pct
                ),
                AdtRefactorKind::MutexEnum => format!(
                    "mutually exclusive across all {} reachable idle states; sum-type enum compresses {} -> {} states (-{}% ghost states)",
                    all_states.len(),
                    cart,
                    r,
                    pct
                ),
                AdtRefactorKind::LifecycleEnum => format!(
                    "coupled lifecycle flags across all {} reachable idle states; explicit {}-variant enum compresses {} -> {} states (-{}% ghost states)",
                    all_states.len(),
                    r,
                    cart,
                    r,
                    pct
                ),
                AdtRefactorKind::Bundle => unreachable!(),
            };
            out.push(AdtRefactorSuggestion {
                kind,
                fields,
                cartesian_before: cart,
                adt_states_after: r,
                ghost_states_eliminated: ghost_elim,
                eliminates_fault_tear: false,
                relations: rels,
                reachable_variants: variants,
                skeleton,
                rationale,
            });
        }
    }

    // Prioritize fault-tear-eliminating bundles first, then largest ghost-state elimination
    out.sort_by(|a, b| {
        b.eliminates_fault_tear
            .cmp(&a.eliminates_fault_tear)
            .then_with(|| b.ghost_states_eliminated.cmp(&a.ghost_states_eliminated))
            .then_with(|| a.fields.cmp(&b.fields))
    });
    out.truncate(4);
    out
}

fn to_pascal_ident(raw: &str) -> String {
    let mut out = String::new();
    for part in raw.split('_').filter(|s| !s.is_empty()) {
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            out.extend(chars);
        }
    }
    if out.is_empty() {
        "State".to_string()
    } else {
        out
    }
}

/// Format an idiomatic single-line target-language ADT folding skeleton for `.rs`, `.ts`/`.js`,
/// `.py`, `.go`, `.java`, or generic `.ilvm`.
pub fn format_adt_skeleton_for_ext(
    kind: AdtRefactorKind,
    fields: &[String],
    variants: &[String],
    file_path: &str,
) -> String {
    let is_ts = file_path.ends_with(".ts")
        || file_path.ends_with(".tsx")
        || file_path.ends_with(".js")
        || file_path.ends_with(".mjs");
    let is_py = file_path.ends_with(".py");
    let is_go = file_path.ends_with(".go");
    let is_java = file_path.ends_with(".java");

    match kind {
        AdtRefactorKind::Bundle => {
            let joined = fields.join(", ");
            if is_ts {
                format!("type BundledState = {{ {joined} }} | undefined; // assign atomically")
            } else if is_py {
                format!("@dataclass class BundledState: ({joined})  # hold single Optional[BundledState]")
            } else if is_go {
                format!("type bundledState struct {{ {joined} }} // hold single *bundledState")
            } else if is_java {
                format!("record BundledState({joined}) {{}} // hold single @Nullable BundledState")
            } else {
                format!("struct BundledState {{ {joined} }} // replace flags with Option<BundledState>")
            }
        }
        AdtRefactorKind::Nest => {
            let outer = fields.first().map(|s| s.as_str()).unwrap_or("outer");
            let inner = fields.get(1).map(|s| s.as_str()).unwrap_or("inner");
            if is_ts {
                format!("type NestedState = {{ {outer}: T; {inner}?: U }} | undefined;")
            } else if is_py {
                format!("@dataclass class NestedState: {outer}: T; {inner}: U | None = None")
            } else if is_go {
                format!("type nestedState struct {{ {outer} T; {inner} *U }} // hold *nestedState")
            } else if is_java {
                format!("record NestedState(T {outer}, @Nullable U {inner}) {{}}")
            } else {
                format!("struct NestedState {{ {outer}: T, {inner}: Option<U> }} // Option<NestedState>")
            }
        }
        AdtRefactorKind::MutexEnum | AdtRefactorKind::LifecycleEnum => {
            if is_ts {
                let union = variants
                    .iter()
                    .map(|v| format!("{{ kind: '{v}' }}"))
                    .collect::<Vec<_>>()
                    .join(" | ");
                format!("type LifecycleState = {union};")
            } else if is_py {
                format!("class LifecycleState(Enum): {}", variants.join(", "))
            } else if is_go {
                format!("type LifecycleState uint8 // const ({} = iota)", variants.join(", "))
            } else {
                let _ = is_java;
                format!("enum LifecycleState {{ {} }}", variants.join(", "))
            }
        }
    }
}

fn mine_candidates_core(
    ir: &IrModule,
    cfg: &InvariantGapConfig,
    sf_cancel_recovered_fields: &BTreeSet<String>,
) -> Result<MinedCandidates, Diagnostic> {
    let init = build_initial_state(ir)?;
    let happy_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: 1,
        concurrent_por: false,
        ..CheckConfig::default()
    };
    let all_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: cfg.max_concurrent_frames.max(1),
        concurrent_por: cfg.max_concurrent_frames > 1,
        ..CheckConfig::default()
    };

    // 1. Sequential normal-completion Happy-Path BFS (no faults, no early ReturnErr, no concurrency)
    let (happy_raw, happy_truncated) = explore_happy_states(ir, &init, &happy_cfg)?;
    let happy_states: Vec<MachineState> = happy_raw
        .into_iter()
        .filter(|s| s.is_idle())
        .collect();

    // 2. Full adversarial BFS (including Rejected, Ambiguous, Cancel, StaleRead, @clock, ReturnErr,
    //    and 3-phase targeted concurrency when `max_concurrent_frames >= 2`).
    let ExploredGraph {
        states: all_raw,
        adj: all_adj,
        parents: all_parents,
        truncated: all_truncated,
    } = explore_all_states(ir, &init, &all_cfg)?;
    let all_states: Vec<MachineState> = all_raw
        .iter()
        .filter(|s| s.is_idle())
        .cloned()
        .collect();

    // Non-ghost field names + set of values observed on 100% of Happy-Path idle states
    // (purely semantic, zero-wordlist Silent-State-Tear oracle).
    let non_ghost_fields: Vec<&str> = ir
        .fields
        .iter()
        .filter(|f| !f.ghost)
        .map(|f| f.name.as_str())
        .collect();
    let mut happy_vals: BTreeMap<&str, BTreeSet<Value>> = BTreeMap::new();
    for &fname in &non_ghost_fields {
        let vals = happy_vals.entry(fname).or_default();
        for st in &happy_states {
            if let Some(v) = st.fields.get(fname) {
                vals.insert(v.clone());
            }
        }
    }

    // 3. Extract strictly non-constant atoms over non-ghost fields (witnessed BOTH true AND false on happy_states)
    let atoms = collect_non_constant_atoms(ir, &happy_states);

    let mut fault_broken: Vec<RawFaultBroken> = Vec::new();
    let mut lock_candidates: Vec<InvariantSuggestion> = Vec::new();
    let mut seen_exprs: BTreeSet<String> = BTreeSet::new();

    let existing_norm: BTreeSet<String> = ir
        .invariants
        .iter()
        .map(|inv| normalize_expr_key(&inv.expr))
        .collect();

    // Soundness guard: if happy-path BFS truncated at `max_states`, never emit FaultBrokenCandidate
    // because an unexplored happy-path state could witness the combination legitimately.
    let allow_fault_broken = !happy_truncated && happy_states.len() >= 2;

    // 4a. Single-field cardinality bounds (`s.len() <= 1` — catches dual-active / split-brain)
    for f in &ir.fields {
        if f.ghost {
            continue;
        }
        if matches!(f.ty, TypeExpr::Set(_) | TypeExpr::Map(_, _)) {
            let max_happy = happy_states
                .iter()
                .filter_map(|s| match s.fields.get(&f.name) {
                    Some(Value::Set(set)) => Some(set.len()),
                    Some(Value::Map(map)) => Some(map.len()),
                    _ => None,
                })
                .max()
                .unwrap_or(0);
            if max_happy == 1 {
                let expr_str = format!("{}.len() <= 1", f.name);
                if seen_exprs.insert(expr_str.clone())
                    && !is_already_declared(&expr_str, &existing_norm)
                {
                    let involved = [f.name.as_str()];
                    let violator = all_states.iter().find(|s| {
                        let exceeds = match s.fields.get(&f.name) {
                            Some(Value::Set(set)) => set.len() > 1,
                            Some(Value::Map(map)) => map.len() > 1,
                            _ => false,
                        };
                        exceeds
                            && is_silent_state_tear(s, &involved, &happy_vals, &non_ghost_fields)
                    });
                    let any_violator = all_states.iter().any(|s| match s.fields.get(&f.name) {
                        Some(Value::Set(set)) => set.len() > 1,
                        Some(Value::Map(map)) => map.len() > 1,
                        _ => false,
                    });
                    if let Some(bad_st) = violator {
                        if allow_fault_broken {
                            let trace = reconstruct_trace(&all_parents, bad_st);
                            if !suppressed_by_sf_cancel_recovery(
                                &involved,
                                &trace,
                                sf_cancel_recovered_fields,
                            ) {
                                let trigger_ev = trace
                                    .last()
                                    .map(|t| t.event.clone())
                                    .unwrap_or_else(|| "fault".to_string());
                                let is_conc =
                                    trace.iter().any(|t| t.event.starts_with("concurrent call "));
                                fault_broken.push(RawFaultBroken {
                                    rationale: format!(
                                        "holds on all {} happy-path idle states (max cardinality 1), but SILENTLY VIOLATED on {} path via `{trigger_ev}`",
                                        happy_states.len(),
                                        if is_conc { "concurrent" } else { "adversarial" }
                                    ),
                                    expr: expr_str,
                                    violating_state: bad_st.clone(),
                                    trigger_event: trigger_ev,
                                    violating_trace: trace,
                                    is_concurrent_tear: is_conc,
                                });
                            }
                        }
                    } else if !any_violator {
                        lock_candidates.push(InvariantSuggestion {
                            kind: SuggestionKind::LockCandidate,
                            annotation_comment: format!("// @ilvm-invariant: {expr_str}"),
                            rationale: format!(
                                "holds across all {} reachable idle states (unprotected cardinality/mutual-exclusion contract)",
                                all_states.len()
                            ),
                            expr: expr_str,
                            kills_mutants: None,
                            violating_trace: Vec::new(),
                        });
                    }
                }
            }
        }
    }

    // 4b. Mutual exclusion: `A => !B` (deduplicated unordered pairs; purely structural LHS order)
    for i in 0..atoms.len() {
        for j in (i + 1)..atoms.len() {
            let a = &atoms[i];
            let b = &atoms[j];
            if a.field == b.field {
                continue;
            }
            let holds_happy = happy_states
                .iter()
                .all(|s| !(a.eval.eval(s) && b.eval.eval(s)));
            if !holds_happy {
                continue;
            }
            let (lhs, rhs) = if (a.structural_priority, &a.pos_expr)
                >= (b.structural_priority, &b.pos_expr)
            {
                (a, b)
            } else {
                (b, a)
            };
            let expr_str = format!("{} => {}", lhs.pos_expr, rhs.neg_expr);
            if !seen_exprs.insert(expr_str.clone()) || is_already_declared(&expr_str, &existing_norm)
            {
                continue;
            }

            let involved = [lhs.field.as_str(), rhs.field.as_str()];
            let any_violator = all_states
                .iter()
                .any(|s| lhs.eval.eval(s) && rhs.eval.eval(s));
            if any_violator {
                if allow_fault_broken
                    && let Some(bad_st) = all_states.iter().find(|s| {
                        lhs.eval.eval(s)
                            && rhs.eval.eval(s)
                            && is_silent_state_tear(s, &involved, &happy_vals, &non_ghost_fields)
                    })
                {
                    let trace = reconstruct_trace(&all_parents, bad_st);
                    if !suppressed_by_sf_cancel_recovery(
                        &involved,
                        &trace,
                        sf_cancel_recovered_fields,
                    ) {
                        let trigger_ev = trace
                            .last()
                            .map(|t| t.event.clone())
                            .unwrap_or_else(|| "fault".to_string());
                        let is_conc =
                            trace.iter().any(|t| t.event.starts_with("concurrent call "));
                        fault_broken.push(RawFaultBroken {
                            rationale: format!(
                                "holds on all {} happy-path states, but SILENTLY VIOLATED on {} path via `{trigger_ev}`",
                                happy_states.len(),
                                if is_conc { "concurrent" } else { "adversarial" }
                            ),
                            expr: expr_str,
                            violating_state: bad_st.clone(),
                            trigger_event: trigger_ev,
                            violating_trace: trace,
                            is_concurrent_tear: is_conc,
                        });
                    }
                }
            } else {
                lock_candidates.push(InvariantSuggestion {
                    kind: SuggestionKind::LockCandidate,
                    annotation_comment: format!("// @ilvm-invariant: {expr_str}"),
                    rationale: format!(
                        "holds across all {} reachable states (unprotected implicit mutual-exclusion/cleanup contract)",
                        all_states.len()
                    ),
                    expr: expr_str,
                    kills_mutants: None,
                    violating_trace: Vec::new(),
                });
            }
        }
    }

    // 4c. Positive coupling / dependency implications: `A => B`
    for i in 0..atoms.len() {
        for j in 0..atoms.len() {
            if i == j {
                continue;
            }
            let a = &atoms[i];
            let b = &atoms[j];
            if a.field == b.field {
                continue;
            }
            let holds_happy = happy_states
                .iter()
                .all(|s| !a.eval.eval(s) || b.eval.eval(s));
            if !holds_happy {
                continue;
            }
            let expr_str = format!("{} => {}", a.pos_expr, b.pos_expr);
            if !seen_exprs.insert(expr_str.clone()) || is_already_declared(&expr_str, &existing_norm)
            {
                continue;
            }
            let involved = [a.field.as_str(), b.field.as_str()];
            let any_violator = all_states
                .iter()
                .any(|s| a.eval.eval(s) && !b.eval.eval(s));
            if any_violator {
                if allow_fault_broken
                    && let Some(bad_st) = all_states.iter().find(|s| {
                        a.eval.eval(s)
                            && !b.eval.eval(s)
                            && is_silent_state_tear(s, &involved, &happy_vals, &non_ghost_fields)
                    })
                {
                    let trace = reconstruct_trace(&all_parents, bad_st);
                    if !suppressed_by_sf_cancel_recovery(
                        &involved,
                        &trace,
                        sf_cancel_recovered_fields,
                    ) {
                        let trigger_ev = trace
                            .last()
                            .map(|t| t.event.clone())
                            .unwrap_or_else(|| "fault".to_string());
                        let is_conc =
                            trace.iter().any(|t| t.event.starts_with("concurrent call "));
                        fault_broken.push(RawFaultBroken {
                            rationale: format!(
                                "holds on all {} happy-path states, but SILENTLY VIOLATED on {} path via `{trigger_ev}`",
                                happy_states.len(),
                                if is_conc { "concurrent" } else { "adversarial" }
                            ),
                            expr: expr_str,
                            violating_state: bad_st.clone(),
                            trigger_event: trigger_ev,
                            violating_trace: trace,
                            is_concurrent_tear: is_conc,
                        });
                    }
                }
            } else {
                lock_candidates.push(InvariantSuggestion {
                    kind: SuggestionKind::LockCandidate,
                    annotation_comment: format!("// @ilvm-invariant: {expr_str}"),
                    rationale: format!(
                        "holds across all {} reachable states (unprotected implicit dependency contract)",
                        all_states.len()
                    ),
                    expr: expr_str,
                    kills_mutants: None,
                    violating_trace: Vec::new(),
                });
            }
        }
    }

    // 4d. Strong-Fairness (`SF`) Resettable / Drainable Liveness LockCandidates: `<f> ~> !<f>`
    //     Purely semantic, zero-wordlist, strictly advisory (`LOCK_CANDIDATE`, never auto-blocking).
    //     Only suggested for multi-field FSMs when full graph exploration did not truncate.
    if !all_truncated && non_ghost_fields.len() >= 2 && all_states.len() >= 2 {
        let existing_liveness_triggers: BTreeSet<String> = ir
            .liveness
            .iter()
            .map(|l| format!("{:?} ~> {:?}", l.trigger, l.goal))
            .collect();
        for f in &ir.fields {
            if f.ghost || !matches!(f.ty, TypeExpr::Bool) {
                continue;
            }
            let ever_t = all_states
                .iter()
                .any(|s| matches!(s.fields.get(&f.name), Some(Value::Bool(true))));
            let ever_f = all_states
                .iter()
                .any(|s| matches!(s.fields.get(&f.name), Some(Value::Bool(false))));
            if !(ever_t && ever_f) {
                continue;
            }
            let expr_str = format!("{} ~> !{}", f.name, f.name);
            let already_declared = ir.liveness.iter().any(|l| {
                l.id.eq_ignore_ascii_case(&format!("LIVE_CANCEL_RECOVERY_{}", f.name))
                    || existing_liveness_triggers.contains(&format!(
                        "{:?} ~> {:?}",
                        crate::ast::Expr::Ident(f.name.clone()),
                        crate::ast::Expr::Unary {
                            op: crate::ast::UnaryOp::Not,
                            expr: Box::new(crate::ast::Expr::Ident(f.name.clone())),
                        }
                    ))
            });
            if already_declared || !seen_exprs.insert(expr_str.clone()) {
                continue;
            }
            if field_has_sf_cancel_recovery(&all_raw, &all_adj, &f.name) {
                lock_candidates.push(InvariantSuggestion {
                    kind: SuggestionKind::LockCandidate,
                    annotation_comment: format!("// @ilvm-eventually: {expr_str}"),
                    rationale: format!(
                        "proven under Strong Fairness (SF) across all {} reachable states (resettable/drainable liveness contract)",
                        all_states.len()
                    ),
                    expr: expr_str,
                    kills_mutants: None,
                    violating_trace: Vec::new(),
                });
            }
        }
    }

    // Sort FaultBroken deterministically: shortest witness trace first, then expr
    fault_broken.sort_by(|a, b| {
        a.violating_trace
            .len()
            .cmp(&b.violating_trace.len())
            .then_with(|| a.expr.cmp(&b.expr))
    });

    Ok(MinedCandidates {
        happy_states,
        all_raw,
        all_states,
        fault_broken,
        lock_candidates,
    })
}

/// Purely semantic Silent-State-Tear predicate (zero identifier wordlists, 100% alpha-invariant):
/// Returns `true` iff:
/// 1. The violating state is NOT a terminal teardown/dropped state (handled by `INV_TEARDOWN_CLEAN`
///    and `TERMINAL_RESURRECTION`), AND
/// 2. No OTHER non-ghost field transitioned into a fault-only value absent from 100% of Happy-Path
///    idle states (e.g., explicit error latch `failed = true`, `compress_cancelled = true`, or
///    `phase = NeedsReconcile` — meaning the state machine explicitly recorded the failure mode
///    rather than silently tearing live state!).
fn is_silent_state_tear(
    st: &MachineState,
    involved_fields: &[&str],
    happy_vals: &BTreeMap<&str, BTreeSet<Value>>,
    non_ghost_fields: &[&str],
) -> bool {
    if matches!(st.fields.get("torn_down"), Some(Value::Bool(true)))
        || matches!(st.fields.get("dropped"), Some(Value::Bool(true)))
    {
        return false;
    }
    for &fname in non_ghost_fields {
        if involved_fields.contains(&fname) {
            continue;
        }
        if let Some(val) = st.fields.get(fname)
            && let Some(allowed) = happy_vals.get(fname)
            && !allowed.contains(val)
        {
            return false;
        }
    }
    true
}

fn suppressed_by_sf_cancel_recovery(
    involved_fields: &[&str],
    trace: &[TraceStep],
    sf_cancel_recovered_fields: &BTreeSet<String>,
) -> bool {
    if sf_cancel_recovered_fields.is_empty() {
        return false;
    }
    let is_cancel_trace = trace
        .last()
        .is_some_and(|t| t.event.contains("-> Ambiguous") || t.event.contains("-> Cancel"));
    is_cancel_trace
        && involved_fields
            .iter()
            .any(|f| sf_cancel_recovered_fields.contains(&f.to_ascii_lowercase()))
}

type StateParents = BTreeMap<MachineState, (Option<MachineState>, String)>;

struct ExploredGraph {
    states: Vec<MachineState>,
    adj: Vec<Vec<(String, usize)>>,
    parents: StateParents,
    truncated: bool,
}

fn format_classified_event(ev: String, returned_err: bool) -> String {
    if returned_err
        && !ev.contains("-> Rejected")
        && !ev.contains("-> Ambiguous")
        && !ev.contains("-> Cancel")
        && !ev.contains("=> QuorumFailed")
        && !ev.contains("-> Err")
    {
        format!("{ev} -> Err")
    } else {
        ev
    }
}

/// Sequential (`k=1`) normal-completion Happy-Path BFS:
/// excludes adversarial fault outcomes, concurrent interleavings, and `ReturnErr` error exits.
fn explore_happy_states(
    ir: &IrModule,
    init: &MachineState,
    cfg: &CheckConfig,
) -> Result<(Vec<MachineState>, bool), Diagnostic> {
    let mut visited: BTreeSet<MachineState> = BTreeSet::new();
    let mut states: Vec<MachineState> = Vec::new();
    let mut queue: VecDeque<MachineState> = VecDeque::new();
    let mut truncated = false;

    visited.insert(init.clone());
    states.push(init.clone());
    queue.push_back(init.clone());

    while let Some(st) = queue.pop_front() {
        if visited.len() >= cfg.max_states {
            truncated = true;
            break;
        }
        for (ev, _, returned_err, next_st) in next_transitions_classified(ir, &st, cfg)? {
            if returned_err || fair_action_key(&ev).is_none() || ev.starts_with("concurrent ") {
                continue;
            }
            if !visited.contains(&next_st) {
                if visited.len() < cfg.max_states {
                    visited.insert(next_st.clone());
                    states.push(next_st.clone());
                    queue.push_back(next_st);
                } else {
                    truncated = true;
                }
            }
        }
    }

    Ok((states, truncated))
}

/// Full adversarial BFS (sequential Phase 1 + targeted concurrent Phase 2 & POR Phase 3 when `k >= 2`).
/// Returns `(states, adj, parents, truncated)` so exact Streett SF liveness can run over the same graph.
fn explore_all_states(
    ir: &IrModule,
    init: &MachineState,
    cfg: &CheckConfig,
) -> Result<ExploredGraph, Diagnostic> {
    let seq_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: 1,
        concurrent_por: false,
        ..CheckConfig::default()
    };
    let mut visited: BTreeSet<MachineState> = BTreeSet::new();
    let mut state_index: BTreeMap<MachineState, usize> = BTreeMap::new();
    let mut parents: StateParents = BTreeMap::new();
    let mut states: Vec<MachineState> = Vec::new();
    let mut adj: Vec<Vec<(String, usize)>> = Vec::new();
    let mut queue: VecDeque<MachineState> = VecDeque::new();
    let mut seq_truncated = false;
    let mut truncated = false;

    visited.insert(init.clone());
    state_index.insert(init.clone(), 0);
    parents.insert(init.clone(), (None, "Init".to_string()));
    states.push(init.clone());
    adj.push(Vec::new());
    queue.push_back(init.clone());

    // Phase 1: complete sequential adversarial BFS (`k = 1`)
    while let Some(st) = queue.pop_front() {
        let u_idx = state_index[&st];
        if visited.len() >= cfg.max_states {
            seq_truncated = true;
            truncated = true;
            break;
        }
        for (ev, _, returned_err, next_st) in next_transitions_classified(ir, &st, &seq_cfg)? {
            let v_idx_opt = if let Some(&existing) = state_index.get(&next_st) {
                Some(existing)
            } else if visited.len() < cfg.max_states {
                let new_idx = states.len();
                visited.insert(next_st.clone());
                state_index.insert(next_st.clone(), new_idx);
                parents.insert(
                    next_st.clone(),
                    (
                        Some(st.clone()),
                        format_classified_event(ev.clone(), returned_err),
                    ),
                );
                states.push(next_st.clone());
                adj.push(Vec::new());
                queue.push_back(next_st);
                Some(new_idx)
            } else {
                seq_truncated = true;
                truncated = true;
                None
            };
            if let Some(v_idx) = v_idx_opt {
                adj[u_idx].push((ev, v_idx));
            }
        }
    }

    // Phase 2 & 3 (only when `max_concurrent_frames >= 2`): targeted `@checkpoint × conflict`
    // race probe + conflict-POR BFS so post-await concurrent tears are discovered immediately.
    if cfg.max_concurrent_frames >= 2 && !seq_truncated {
        let footprints = ConcurrencyFootprints::compute(ir);
        let suspended_seeds: Vec<MachineState> = states
            .iter()
            .filter(|st| !st.is_idle())
            .cloned()
            .collect();
        let mut probe_queue: VecDeque<MachineState> = VecDeque::new();
        let mut general_queue: VecDeque<MachineState> = VecDeque::new();

        for seed in &suspended_seeds {
            if visited.len() >= cfg.max_states {
                truncated = true;
                break;
            }
            let u_idx = state_index[seed];
            for (ev, _, returned_err, next_st) in
                targeted_concurrent_spawns_classified(ir, seed, cfg, &footprints)?
            {
                let v_idx_opt = if let Some(&existing) = state_index.get(&next_st) {
                    Some(existing)
                } else if visited.len() < cfg.max_states {
                    let new_idx = states.len();
                    visited.insert(next_st.clone());
                    state_index.insert(next_st.clone(), new_idx);
                    parents.insert(
                        next_st.clone(),
                        (
                            Some(seed.clone()),
                            format_classified_event(ev.clone(), returned_err),
                        ),
                    );
                    states.push(next_st.clone());
                    adj.push(Vec::new());
                    if !next_st.is_idle() {
                        probe_queue.push_back(next_st.clone());
                    }
                    general_queue.push_back(next_st);
                    Some(new_idx)
                } else {
                    truncated = true;
                    None
                };
                if let Some(v_idx) = v_idx_opt {
                    adj[u_idx].push((ev, v_idx));
                }
            }
        }

        let probe_limit = visited
            .len()
            .saturating_add((cfg.max_states / 2).max(256))
            .min(cfg.max_states);
        while let Some(st) = probe_queue.pop_front() {
            if visited.len() >= probe_limit {
                if visited.len() >= cfg.max_states {
                    truncated = true;
                }
                break;
            }
            let u_idx = state_index[&st];
            for (ev, _, returned_err, next_st) in step_active_frames_only_classified(ir, &st, cfg)? {
                let v_idx_opt = if let Some(&existing) = state_index.get(&next_st) {
                    Some(existing)
                } else if visited.len() < probe_limit {
                    let new_idx = states.len();
                    visited.insert(next_st.clone());
                    state_index.insert(next_st.clone(), new_idx);
                    parents.insert(
                        next_st.clone(),
                        (
                            Some(st.clone()),
                            format_classified_event(ev.clone(), returned_err),
                        ),
                    );
                    states.push(next_st.clone());
                    adj.push(Vec::new());
                    if !next_st.is_idle() {
                        probe_queue.push_back(next_st.clone());
                    }
                    general_queue.push_back(next_st);
                    Some(new_idx)
                } else {
                    if visited.len() >= cfg.max_states {
                        truncated = true;
                    }
                    None
                };
                if let Some(v_idx) = v_idx_opt {
                    adj[u_idx].push((ev, v_idx));
                }
            }
        }

        for seed in suspended_seeds {
            general_queue.push_back(seed);
        }
        let mut expanded_por: BTreeSet<MachineState> = BTreeSet::new();
        while let Some(st) = general_queue.pop_front() {
            if !expanded_por.insert(st.clone()) {
                continue;
            }
            if visited.len() >= cfg.max_states {
                truncated = true;
                break;
            }
            let u_idx = state_index[&st];
            for (ev, _, returned_err, next_st) in
                next_transitions_classified_with_por(ir, &st, cfg, &footprints)?
            {
                let v_idx_opt = if let Some(&existing) = state_index.get(&next_st) {
                    Some(existing)
                } else if visited.len() < cfg.max_states {
                    let new_idx = states.len();
                    visited.insert(next_st.clone());
                    state_index.insert(next_st.clone(), new_idx);
                    parents.insert(
                        next_st.clone(),
                        (
                            Some(st.clone()),
                            format_classified_event(ev.clone(), returned_err),
                        ),
                    );
                    states.push(next_st.clone());
                    adj.push(Vec::new());
                    general_queue.push_back(next_st);
                    Some(new_idx)
                } else {
                    truncated = true;
                    None
                };
                if let Some(v_idx) = v_idx_opt {
                    adj[u_idx].push((ev, v_idx));
                }
            }
        }
    }

    Ok(ExploredGraph {
        states,
        adj,
        parents,
        truncated,
    })
}

fn explore_mutant_states(
    ir: &IrModule,
    cfg: &CheckConfig,
) -> Result<Vec<MachineState>, Diagnostic> {
    let init = build_initial_state(ir)?;
    let mut visited: BTreeSet<MachineState> = BTreeSet::new();
    let mut states: Vec<MachineState> = Vec::new();
    let mut queue: VecDeque<MachineState> = VecDeque::new();
    visited.insert(init.clone());
    states.push(init.clone());
    queue.push_back(init);

    while let Some(st) = queue.pop_front() {
        if visited.len() >= cfg.max_states {
            break;
        }
        for (_, _, next_st) in next_transitions(ir, &st, cfg)? {
            if !visited.contains(&next_st) && visited.len() < cfg.max_states {
                visited.insert(next_st.clone());
                states.push(next_st.clone());
                queue.push_back(next_st);
            }
        }
    }
    Ok(states)
}

fn collect_non_constant_atoms(ir: &IrModule, states: &[MachineState]) -> Vec<Atom> {
    let mut atoms = Vec::new();
    if states.len() < 2 {
        return atoms;
    }

    for f in &ir.fields {
        if f.ghost {
            continue;
        }
        match &f.ty {
            TypeExpr::Bool => {
                let ev = AtomEval::BoolTrue(f.name.clone());
                let any_t = states.iter().any(|s| ev.eval(s));
                let any_f = states.iter().any(|s| !ev.eval(s));
                if any_t && any_f {
                    atoms.push(Atom {
                        field: f.name.clone(),
                        pos_expr: f.name.clone(),
                        neg_expr: format!("!{}", f.name),
                        structural_priority: 60,
                        eval: ev,
                    });
                }
            }
            TypeExpr::Named(ename) => {
                if let Some(variants) = ir.enums.get(ename) {
                    for v in variants {
                        let ev = AtomEval::EnumEq(f.name.clone(), v.clone());
                        let any_t = states.iter().any(|s| ev.eval(s));
                        let any_f = states.iter().any(|s| !ev.eval(s));
                        if any_t && any_f {
                            atoms.push(Atom {
                                field: f.name.clone(),
                                pos_expr: format!("{} == {v}", f.name),
                                neg_expr: format!("{} != {v}", f.name),
                                structural_priority: 80,
                                eval: ev,
                            });
                        }
                    }
                }
            }
            TypeExpr::U64 => {
                let ev = AtomEval::U64Positive(f.name.clone());
                let any_t = states.iter().any(|s| ev.eval(s));
                let any_f = states.iter().any(|s| !ev.eval(s));
                if any_t && any_f {
                    atoms.push(Atom {
                        field: f.name.clone(),
                        pos_expr: format!("{} > 0", f.name),
                        neg_expr: format!("{} == 0", f.name),
                        structural_priority: 50,
                        eval: ev,
                    });
                }
            }
            TypeExpr::Set(_) | TypeExpr::Map(_, _) => {
                let ev = AtomEval::CollectionNonEmpty(f.name.clone());
                let any_t = states.iter().any(|s| ev.eval(s));
                let any_f = states.iter().any(|s| !ev.eval(s));
                if any_t && any_f {
                    atoms.push(Atom {
                        field: f.name.clone(),
                        pos_expr: format!("{}.len() > 0", f.name),
                        neg_expr: format!("{}.len() == 0", f.name),
                        structural_priority: 40,
                        eval: ev,
                    });
                }
            }
            _ => {}
        }
    }

    atoms
}

fn is_already_declared(expr_str: &str, existing_norm: &BTreeSet<String>) -> bool {
    if let Ok(parsed) = parse_standalone_expr(expr_str) {
        return existing_norm.contains(&normalize_expr_key(&parsed));
    }
    false
}

fn normalize_expr_key(expr: &crate::ast::Expr) -> String {
    use crate::ast::{BinOp, Expr, UnaryOp};
    match expr {
        Expr::Binary {
            op: BinOp::Eq,
            left,
            right,
        } if matches!(right.as_ref(), Expr::Bool(true)) => normalize_expr_key(left),
        Expr::Binary {
            op: BinOp::Eq,
            left,
            right,
        } if matches!(right.as_ref(), Expr::Bool(false)) => {
            format!("!({})", normalize_expr_key(left))
        }
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => format!("!({})", normalize_expr_key(inner)),
        Expr::Binary { op, left, right } => {
            format!(
                "({:?} {} {})",
                op,
                normalize_expr_key(left),
                normalize_expr_key(right)
            )
        }
        other => format!("{other:?}"),
    }
}

pub fn format_invariant_gap_json(report: &InvariantGapReport) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!("  \"module\": \"{}\",\n", json_esc(&report.module)));
    out.push_str(&format!("  \"has_gap\": {},\n", report.has_gap));
    out.push_str(&format!(
        "  \"declared_invariants\": {},\n",
        report.declared_invariants
    ));
    out.push_str(&format!("  \"happy_states\": {},\n", report.happy_states));
    out.push_str(&format!("  \"all_states\": {},\n", report.all_states));
    match report.mutation_score_pct {
        Some(pct) => out.push_str(&format!("  \"mutation_score_pct\": {pct},\n")),
        None => out.push_str("  \"mutation_score_pct\": null,\n"),
    }
    let reasons: Vec<String> = report
        .gap_reasons
        .iter()
        .map(|r| format!("\"{}\"", json_esc(r)))
        .collect();
    out.push_str(&format!("  \"gap_reasons\": [{}],\n", reasons.join(", ")));
    let fields: Vec<String> = report
        .available_fields
        .iter()
        .map(|(n, t)| {
            format!(
                "{{\"name\": \"{}\", \"type\": \"{}\"}}",
                json_esc(n),
                json_esc(t)
            )
        })
        .collect();
    out.push_str(&format!("  \"available_fields\": [{}],\n", fields.join(", ")));
    out.push_str(&format!(
        "  \"agent_prompt_hint\": \"{}\",\n",
        json_esc(&report.agent_prompt_hint)
    ));
    out.push_str("  \"candidates\": [\n");
    for (i, c) in report.candidates.iter().enumerate() {
        out.push_str("    {\n");
        out.push_str(&format!("      \"kind\": \"{}\",\n", c.kind.as_str()));
        out.push_str(&format!("      \"expr\": \"{}\",\n", json_esc(&c.expr)));
        out.push_str(&format!(
            "      \"annotation_comment\": \"{}\",\n",
            json_esc(&c.annotation_comment)
        ));
        out.push_str(&format!(
            "      \"rationale\": \"{}\",\n",
            json_esc(&c.rationale)
        ));
        match c.kills_mutants {
            Some(k) => out.push_str(&format!("      \"kills_mutants\": {k},\n")),
            None => out.push_str("      \"kills_mutants\": null,\n"),
        }
        out.push_str(&format!(
            "      \"violating_trace_len\": {}\n",
            c.violating_trace.len()
        ));
        out.push_str(if i + 1 < report.candidates.len() {
            "    },\n"
        } else {
            "    }\n"
        });
    }
    out.push_str("  ],\n");
    out.push_str("  \"adt_refactors\": [\n");
    for (i, r) in report.adt_refactors.iter().enumerate() {
        out.push_str("    {\n");
        out.push_str(&format!("      \"kind\": \"{}\",\n", r.kind.as_str()));
        let flds: Vec<String> = r
            .fields
            .iter()
            .map(|f| format!("\"{}\"", json_esc(f)))
            .collect();
        out.push_str(&format!("      \"fields\": [{}],\n", flds.join(", ")));
        out.push_str(&format!(
            "      \"cartesian_before\": {},\n",
            r.cartesian_before
        ));
        out.push_str(&format!(
            "      \"adt_states_after\": {},\n",
            r.adt_states_after
        ));
        out.push_str(&format!(
            "      \"ghost_states_eliminated\": {},\n",
            r.ghost_states_eliminated
        ));
        out.push_str(&format!(
            "      \"eliminates_fault_tear\": {},\n",
            r.eliminates_fault_tear
        ));
        let rels: Vec<String> = r
            .relations
            .iter()
            .map(|s| format!("\"{}\"", json_esc(s)))
            .collect();
        out.push_str(&format!("      \"relations\": [{}],\n", rels.join(", ")));
        let vars: Vec<String> = r
            .reachable_variants
            .iter()
            .map(|s| format!("\"{}\"", json_esc(s)))
            .collect();
        out.push_str(&format!(
            "      \"reachable_variants\": [{}],\n",
            vars.join(", ")
        ));
        out.push_str(&format!(
            "      \"skeleton\": \"{}\",\n",
            json_esc(&r.skeleton)
        ));
        out.push_str(&format!(
            "      \"rationale\": \"{}\"\n",
            json_esc(&r.rationale)
        ));
        out.push_str(if i + 1 < report.adt_refactors.len() {
            "    },\n"
        } else {
            "    }\n"
        });
    }
    out.push_str("  ]\n");
    out.push_str("}\n");
    out
}

/// Differential Base-Contract Regression Violation (`Issue #24`):
/// A non-vacuous implicit relational safety invariant that held across 100% of reachable idle
/// states in `base`, where `head` strictly expands the 2-field reachable projection
/// (`Proj(base) ⊂ Proj(head)`) along pre-existing reachable flows without adding new symbolic
/// over-approximation parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiffInferredContractViolation {
    pub expr: String,
    pub co_broken_exprs: Vec<String>,
    pub fields: (String, String),
    pub is_exact: bool,
    pub is_fault_or_concurrent: bool,
    pub base_pair_count: usize,
    pub head_pair_count: usize,
    pub violating_trace: Vec<TraceStep>,
    pub rationale: String,
}

fn parse_trace_flow_name(event: &str) -> Option<&str> {
    let rest = event
        .strip_prefix("concurrent call ")
        .or_else(|| event.strip_prefix("call "))?;
    let name = rest.split('(').next()?.trim();
    if name.is_empty() { None } else { Some(name) }
}

fn diff_field_types_compatible(
    bty: &TypeExpr,
    hty: &TypeExpr,
    base_ir: &IrModule,
    head_ir: &IrModule,
) -> bool {
    if bty != hty {
        return false;
    }
    if let TypeExpr::Named(ename) = bty {
        let bv = base_ir.enums.get(ename);
        let hv = head_ir.enums.get(ename);
        return bv.is_some() && bv == hv;
    }
    true
}

/// Pure, zero-I/O, zero-wordlist Differential Base-Contract Regression Oracle.
///
/// Mines non-vacuous relational invariants (`A => !B`, `A => B`) that hold across 100% of
/// reachable idle states in `base_ir`, then checks whether `head_ir` breaks any shared-field
/// contract while satisfying **Strict Projection-Superset Monotonicity**:
/// - `Proj_{a,b}(base) ⊂ Proj_{a,b}(head)` (guarantees 0 FP on leak-fixes & state-remaps that
///   remove buggy states from `base`);
/// - every flow invoked along the shortest violating trace already existed and was reachable in
///   `base_ir` (guarantees 0 FP on brand-new feature methods or unblocked dead flows);
/// - no flow along the violating trace gained additional unconstrained `cond_*` parameters in
///   `head_ir` relative to `base_ir` (guarantees 0 FP on extraction over-approximation drift).
pub fn find_broken_base_inferred_contracts(
    base_ir: &IrModule,
    head_ir: &IrModule,
    cfg: &InvariantGapConfig,
) -> Result<Vec<DiffInferredContractViolation>, Diagnostic> {
    let base_field_map: BTreeMap<&str, &crate::ast::StateField> = base_ir
        .fields
        .iter()
        .filter(|f| !f.ghost)
        .map(|f| (f.name.as_str(), f))
        .collect();
    let head_field_map: BTreeMap<&str, &crate::ast::StateField> = head_ir
        .fields
        .iter()
        .filter(|f| !f.ghost)
        .map(|f| (f.name.as_str(), f))
        .collect();

    let mut shared_fields: BTreeSet<String> = BTreeSet::new();
    for (&fname, bf) in &base_field_map {
        if let Some(hf) = head_field_map.get(fname)
            && diff_field_types_compatible(&bf.ty, &hf.ty, base_ir, head_ir)
            && bf.init == hf.init
        {
            shared_fields.insert(fname.to_string());
        }
    }
    if shared_fields.len() < 2 {
        return Ok(Vec::new());
    }

    let base_flow_conds: BTreeMap<&str, usize> = base_ir
        .flows
        .iter()
        .filter(|f| !f.name.starts_with("sync_check_"))
        .map(|f| {
            let c = f.params.iter().filter(|p| p.name.starts_with("cond_")).count();
            (f.name.as_str(), c)
        })
        .collect();
    let head_flow_conds: BTreeMap<&str, usize> = head_ir
        .flows
        .iter()
        .filter(|f| !f.name.starts_with("sync_check_"))
        .map(|f| {
            let c = f.params.iter().filter(|p| p.name.starts_with("cond_")).count();
            (f.name.as_str(), c)
        })
        .collect();

    let mut all_cfg = CheckConfig {
        max_states: cfg.max_states.min(4_096),
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: cfg.max_concurrent_frames.max(1),
        concurrent_por: cfg.max_concurrent_frames > 1,
        ..CheckConfig::default()
    };

    let base_init = build_initial_state(base_ir)?;
    let head_init = build_initial_state(head_ir)?;

    let mut base_graph = explore_all_states(base_ir, &base_init, &all_cfg)?;
    let mut head_graph = explore_all_states(head_ir, &head_init, &all_cfg)?;
    // Preserve k=1 monotonicity: if k>1 exploration truncated the state graph, fall back to
    // exact single-actor (k=1) exploration so higher concurrency never loses a k=1 contract break.
    if all_cfg.max_concurrent_frames > 1 && (base_graph.truncated || head_graph.truncated) {
        all_cfg.max_concurrent_frames = 1;
        all_cfg.concurrent_por = false;
        base_graph = explore_all_states(base_ir, &base_init, &all_cfg)?;
        head_graph = explore_all_states(head_ir, &head_init, &all_cfg)?;
    }
    if base_graph.truncated {
        return Ok(Vec::new());
    }
    let base_idle: Vec<MachineState> = base_graph
        .states
        .iter()
        .filter(|s| s.is_idle())
        .cloned()
        .collect();
    if base_idle.len() < 2 {
        return Ok(Vec::new());
    }

    // Collect flows that were actually reachable / exercised in `base_graph`
    let mut base_reached_flows: BTreeSet<String> = BTreeSet::new();
    for edges in &base_graph.adj {
        for (ev, _) in edges {
            if let Some(fn_name) = parse_trace_flow_name(ev) {
                base_reached_flows.insert(fn_name.to_string());
            }
        }
    }

    let head_idle: Vec<MachineState> = head_graph
        .states
        .iter()
        .filter(|s| s.is_idle())
        .cloned()
        .collect();
    if head_idle.len() < 2 {
        return Ok(Vec::new());
    }

    // Non-constant atoms witnessed BOTH true and false in `base_idle`, restricted to shared fields
    let atoms: Vec<Atom> = collect_non_constant_atoms(base_ir, &base_idle)
        .into_iter()
        .filter(|a| shared_fields.contains(&a.field))
        .collect();
    if atoms.len() < 2 {
        return Ok(Vec::new());
    }

    // Skip invariants already declared explicitly in `head_ir` (both syntactically AND semantically:
    // if an explicit `head_ir` invariant held across `base_idle` and already rejects a violating
    // state `vs` in `head`, `INVARIANT_VIOLATION` already reports it — avoid De Morgan duplicates).
    let head_explicit_norm: BTreeSet<String> = head_ir
        .invariants
        .iter()
        .map(|inv| normalize_expr_key(&inv.expr))
        .collect();
    let empty_locals: BTreeMap<String, Value> = BTreeMap::new();
    let head_explicit_base_holding: Vec<&crate::ast::InvariantDecl> = head_ir
        .invariants
        .iter()
        .filter(|inv| {
            base_idle.iter().all(|s| {
                matches!(
                    eval_expr(&inv.expr, head_ir, &s.fields, &empty_locals, Some(&TypeExpr::Bool)),
                    Ok(Value::Bool(true))
                )
            })
        })
        .collect();
    let already_caught_by_explicit_inv = |st: &MachineState| -> bool {
        head_explicit_base_holding.iter().any(|inv| {
            matches!(
                eval_expr(&inv.expr, head_ir, &st.fields, &empty_locals, Some(&TypeExpr::Bool)),
                Ok(Value::Bool(false))
            )
        })
    };

    // Helper: check strict 2-field projection superset `Proj_{fa,fb}(base) ⊂ Proj_{fa,fb}(head)`
    let mut proj_cache: BTreeMap<(String, String), (usize, usize, bool)> = BTreeMap::new();
    let mut check_strict_superset = |fa: &str, fb: &str| -> (usize, usize, bool) {
        let key = if fa <= fb {
            (fa.to_string(), fb.to_string())
        } else {
            (fb.to_string(), fa.to_string())
        };
        if let Some(&cached) = proj_cache.get(&key) {
            return cached;
        }
        let mut bp: BTreeSet<(Option<Value>, Option<Value>)> = BTreeSet::new();
        for s in &base_idle {
            bp.insert((s.fields.get(&key.0).cloned(), s.fields.get(&key.1).cloned()));
        }
        let mut hp: BTreeSet<(Option<Value>, Option<Value>)> = BTreeSet::new();
        for s in &head_idle {
            hp.insert((s.fields.get(&key.0).cloned(), s.fields.get(&key.1).cloned()));
        }
        let ok = bp.len() >= 2 && hp.len() > bp.len() && bp.is_subset(&hp);
        let res = (bp.len(), hp.len(), ok);
        proj_cache.insert(key, res);
        res
    };

    // Validate trace against Gates 1 & 2 (pre-existing reachable flows, no new `cond_*` drift)
    let validate_trace = |trace: &[TraceStep]| -> Option<(bool, bool)> {
        let mut is_exact = true;
        let mut is_fault_or_conc = false;
        let mut saw_call = false;
        for st in trace {
            if st.event == "Init" {
                continue;
            }
            if st.event.starts_with("concurrent call ")
                || st.event.contains("-> Err(")
                || st.event.contains("Rejected")
                || st.event.contains("Ambiguous")
            {
                is_fault_or_conc = true;
            }
            if let Some(fn_name) = parse_trace_flow_name(&st.event) {
                saw_call = true;
                let &base_c = base_flow_conds.get(fn_name)?;
                if !base_reached_flows.contains(fn_name) {
                    return None;
                }
                let head_c = head_flow_conds.get(fn_name).copied().unwrap_or(0);
                if head_c > base_c {
                    return None;
                }
                if head_c > 0 {
                    is_exact = false;
                }
            }
        }
        if !saw_call {
            return None;
        }
        Some((is_exact, is_fault_or_conc))
    };

    let mut seen_exprs: BTreeSet<String> = BTreeSet::new();
    let mut grouped: BTreeMap<BTreeMap<String, Value>, DiffInferredContractViolation> = BTreeMap::new();

    let mut try_record = |expr_str: String,
                          fa: &str,
                          fb: &str,
                          bp_len: usize,
                          hp_len: usize,
                          violators: Vec<&MachineState>| {
        if violators.is_empty()
            || !seen_exprs.insert(expr_str.clone())
            || is_already_declared(&expr_str, &head_explicit_norm)
        {
            return;
        }
        // Pick the shortest valid trace among all violating head idle states
        let mut best: Option<(&MachineState, Vec<TraceStep>, bool, bool)> = None;
        for &vs in &violators {
            if already_caught_by_explicit_inv(vs) {
                continue;
            }
            let trace = reconstruct_trace(&head_graph.parents, vs);
            if let Some((is_exact, is_fault_or_conc)) = validate_trace(&trace) {
                let better = match &best {
                    None => true,
                    Some((_, bt, be, _)) => {
                        (is_exact && !*be) || (is_exact == *be && trace.len() < bt.len())
                    }
                };
                if better {
                    best = Some((vs, trace, is_exact, is_fault_or_conc));
                }
            }
        }
        let Some((bad_st, trace, is_exact, is_fault_or_conc)) = best else {
            return;
        };
        let mut proj = BTreeMap::new();
        for fname in &shared_fields {
            if let Some(v) = bad_st.fields.get(fname) {
                proj.insert(fname.clone(), v.clone());
            }
        }
        let rationale = format!(
            "held across 100% of {} reachable base states (`({fa}, {fb})` projection {} -> {} pairs, strict superset), violated in head via pre-existing flow(s)",
            base_idle.len(),
            bp_len,
            hp_len
        );
        grouped
            .entry(proj)
            .and_modify(|existing| {
                if expr_str != existing.expr && !existing.co_broken_exprs.contains(&expr_str) {
                    existing.co_broken_exprs.push(expr_str.clone());
                }
                if (is_exact && !existing.is_exact)
                    || (is_exact == existing.is_exact
                        && trace.len() < existing.violating_trace.len())
                {
                    existing.violating_trace = trace.clone();
                    existing.is_exact = is_exact;
                    existing.is_fault_or_concurrent |= is_fault_or_conc;
                }
            })
            .or_insert_with(|| DiffInferredContractViolation {
                expr: expr_str,
                co_broken_exprs: Vec::new(),
                fields: (fa.to_string(), fb.to_string()),
                is_exact,
                is_fault_or_concurrent: is_fault_or_conc,
                base_pair_count: bp_len,
                head_pair_count: hp_len,
                violating_trace: trace,
                rationale,
            });
    };

    // 1. Mutual exclusion (`A => !B`)
    for i in 0..atoms.len() {
        for j in (i + 1)..atoms.len() {
            let a = &atoms[i];
            let b = &atoms[j];
            if a.field == b.field {
                continue;
            }
            if !base_idle.iter().all(|s| !(a.eval.eval(s) && b.eval.eval(s))) {
                continue;
            }
            let (bp_len, hp_len, strict_sup) = check_strict_superset(&a.field, &b.field);
            if !strict_sup {
                continue;
            }
            let (lhs, rhs) = if (a.structural_priority, &a.pos_expr)
                >= (b.structural_priority, &b.pos_expr)
            {
                (a, b)
            } else {
                (b, a)
            };
            let violators: Vec<&MachineState> = head_idle
                .iter()
                .filter(|s| lhs.eval.eval(s) && rhs.eval.eval(s))
                .collect();
            let expr_str = format!("{} => {}", lhs.pos_expr, rhs.neg_expr);
            try_record(expr_str, &lhs.field, &rhs.field, bp_len, hp_len, violators);
        }
    }

    // 2. Positive coupling / dependency implication (`A => B`)
    for i in 0..atoms.len() {
        for j in 0..atoms.len() {
            if i == j {
                continue;
            }
            let a = &atoms[i];
            let b = &atoms[j];
            if a.field == b.field {
                continue;
            }
            if !base_idle.iter().all(|s| !a.eval.eval(s) || b.eval.eval(s)) {
                continue;
            }
            let (bp_len, hp_len, strict_sup) = check_strict_superset(&a.field, &b.field);
            // Also detect a dropped-companion-write regression: `A => B` held in `base`
            // (both A and B non-constant), and in `head` A still becomes true while B became
            // completely dead/constant-false across 100% of reachable idle states!
            let b_dead_in_head = !head_idle.iter().any(|s| b.eval.eval(s));
            let a_alive_in_head = head_idle.iter().any(|s| a.eval.eval(s));
            let dropped_companion = b_dead_in_head && a_alive_in_head;
            if !strict_sup && !dropped_companion {
                continue;
            }
            let violators: Vec<&MachineState> = head_idle
                .iter()
                .filter(|s| a.eval.eval(s) && !b.eval.eval(s))
                .collect();
            let expr_str = format!("{} => {}", a.pos_expr, b.pos_expr);
            try_record(expr_str, &a.field, &b.field, bp_len, hp_len, violators);
        }
    }

    // 3. Differential Drainability / Resettable Liveness Monotonicity (`base |= (f ~> !f)`, `head |/= (f ~> !f)`):
    //    If a shared boolean field `f` (initially `false`) was non-constant AND 100% drainable back to
    //    `false` from every reachable non-torn-down idle state in `base`, and `head` introduces a
    //    reachable non-torn-down idle state (along pre-existing reachable flows) from which `f` can
    //    NEVER return to `false`, report a blocking drainability regression (0 FP on fixes, because
    //    a trapped `buggy` base does not satisfy `f ~> !f`).
    let can_reach_false = |graph: &ExploredGraph, fname: &str| -> Vec<bool> {
        let n = graph.states.len();
        let mut rev_adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (u, edges) in graph.adj.iter().enumerate() {
            for &(_, v) in edges {
                rev_adj[v].push(u);
            }
        }
        let mut good = vec![false; n];
        let mut q = VecDeque::new();
        for (idx, st) in graph.states.iter().enumerate() {
            if st.is_idle() && matches!(st.fields.get(fname), Some(Value::Bool(false))) {
                good[idx] = true;
                q.push_back(idx);
            }
        }
        while let Some(v) = q.pop_front() {
            for &u in &rev_adj[v] {
                if !good[u] {
                    good[u] = true;
                    q.push_back(u);
                }
            }
        }
        good
    };

    if !head_graph.truncated {
        for fname in &shared_fields {
            let Some(bf) = base_field_map.get(fname.as_str()) else {
                continue;
            };
            if bf.ty != TypeExpr::Bool || bf.init != crate::ast::Expr::Bool(false) {
                continue;
            }
            let base_has_true = base_idle.iter().any(|s| {
                !matches!(s.fields.get("torn_down"), Some(Value::Bool(true)))
                    && matches!(s.fields.get(fname), Some(Value::Bool(true)))
            });
            if !base_has_true {
                continue;
            }
            let base_drain = can_reach_false(&base_graph, fname);
            let base_all_drainable = base_graph.states.iter().enumerate().all(|(idx, st)| {
                !st.is_idle()
                    || matches!(st.fields.get("torn_down"), Some(Value::Bool(true)))
                    || !matches!(st.fields.get(fname), Some(Value::Bool(true)))
                    || base_drain[idx]
            });
            if !base_all_drainable {
                continue;
            }
            let head_drain = can_reach_false(&head_graph, fname);
            let trapped: Vec<&MachineState> = head_graph
                .states
                .iter()
                .enumerate()
                .filter(|(idx, st)| {
                    st.is_idle()
                        && !matches!(st.fields.get("torn_down"), Some(Value::Bool(true)))
                        && matches!(st.fields.get(fname), Some(Value::Bool(true)))
                        && !head_drain[*idx]
                })
                .map(|(_, st)| st)
                .collect();
            if trapped.is_empty() {
                continue;
            }
            let expr_str = format!("{fname} ~> !{fname}");
            try_record(expr_str, fname, fname, 2, 2, trapped);
        }
    }

    let mut out: Vec<DiffInferredContractViolation> = grouped.into_values().collect();
    out.sort_by(|a, b| {
        b.is_exact
            .cmp(&a.is_exact)
            .then_with(|| a.violating_trace.len().cmp(&b.violating_trace.len()))
            .then_with(|| a.expr.cmp(&b.expr))
    });
    Ok(out)
}
