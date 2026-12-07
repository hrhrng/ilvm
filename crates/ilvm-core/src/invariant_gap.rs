//! Invariant Gap Radar & Daikon-on-BFS Implicit Contract Miner (`--suggest-invariants`).
//!
//! 100% pure, zero-I/O, zero-dependency, deterministic (`BTreeMap`/`BTreeSet`), `#![forbid(unsafe_code)]`.
//!
//! Identifies stateful modules/classes that SHOULD carry formal invariants but lack them (or have
//! weak/vacuous invariants), separating mined relational candidates into two actionable tiers:
//! 1. **`FaultBrokenCandidate`**: holds across 100% of Happy-Path states (non-vacuously witnessed),
//!    yet is VIOLATED on an adversarial fault / cancel / concurrency path — high-probability bug!
//! 2. **`LockCandidate`**: holds across 100% of ALL reachable states, is non-constant on both
//!    sides, and (when mutation-checked) kills real protocol mutants — ready for an AI Agent or
//!    engineer to lock down via `// @ilvm-invariant: <expr>` or `invariant ... { <expr> }`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::ast::{Diagnostic, InvariantDecl, Span, TypeExpr};
use crate::checker::{
    CheckConfig, MachineState, TraceStep, Value, build_initial_state, json_esc, next_transitions,
    reconstruct_trace,
};
use crate::ir::IrModule;
use crate::liveness::fair_action_key;
use crate::mutate::mutate_module;
use crate::parser::parse_standalone_expr;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SuggestionKind {
    /// Holds on 100% of Happy-Path states, but violated on an adversarial/fault/concurrent path.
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
    pub agent_prompt_hint: String,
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
    lhs_priority: u8,
    eval: AtomEval,
}

fn field_lhs_priority(field: &str, variant: Option<&str>) -> u8 {
    let lower = field.to_ascii_lowercase();
    if let Some(v) = variant {
        let vl = v.to_ascii_lowercase();
        if matches!(
            vl.as_str(),
            "closed"
                | "stopped"
                | "done"
                | "idle"
                | "empty"
                | "committed"
                | "spilledondisk"
                | "evicted"
                | "leader"
                | "sealedinmem"
                | "terminal"
        ) {
            return 90;
        }
        return 75;
    }
    if lower.contains("closed")
        || lower.contains("torn_down")
        || lower.contains("stopped")
        || lower.contains("disposed")
        || lower.contains("shutdown")
        || lower.contains("destroyed")
        || lower.contains("committed")
        || lower.contains("readable")
        || lower.contains("pin")
        || lower.contains("active")
        || lower.contains("locked")
        || lower.contains("authed")
    {
        return 85;
    }
    if lower.starts_with("has_") || lower.contains("resource") || lower.contains("timer") {
        return 40;
    }
    60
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

    let init = build_initial_state(ir)?;
    let happy_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: 1,
        ..CheckConfig::default()
    };
    let all_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: cfg.max_concurrent_frames.max(1),
        concurrent_por: cfg.max_concurrent_frames > 1,
        ..CheckConfig::default()
    };

    // 1. Happy-path BFS (progress actions only, no faults / no concurrent races)
    let (happy_raw, _) = explore_states(ir, &init, &happy_cfg, true)?;
    let happy_states: Vec<MachineState> = happy_raw
        .into_iter()
        .filter(|s| s.is_idle())
        .collect();

    // 2. Full adversarial BFS (including Rejected, Ambiguous, Cancel, StaleRead, @clock, concurrency)
    let (all_raw, all_parents) = explore_states(ir, &init, &all_cfg, false)?;
    let all_states: Vec<MachineState> = all_raw
        .into_iter()
        .filter(|s| s.is_idle())
        .collect();

    // 3. Extract non-constant atoms over non-ghost fields (observed both true and false on happy_states)
    let atoms = collect_non_constant_atoms(ir, &happy_states);

    // 4. Mine single-field cardinality bounds (`s.len() <= 1` — catches dual-active / split-brain)
    //    plus 2-field relational candidates (`A => !B` and `A => B`)
    let mut fault_broken: Vec<InvariantSuggestion> = Vec::new();
    let mut lock_candidates: Vec<InvariantSuggestion> = Vec::new();
    let mut seen_exprs: BTreeSet<String> = BTreeSet::new();

    // Normalize existing invariants (stripping `== true` / `== false` sugar) to avoid duplicate suggestions
    let existing_norm: BTreeSet<String> = ir
        .invariants
        .iter()
        .map(|inv| normalize_expr_key(&inv.expr))
        .collect();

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
                    let violator = all_states.iter().find(|s| match s.fields.get(&f.name) {
                        Some(Value::Set(set)) => set.len() > 1,
                        Some(Value::Map(map)) => map.len() > 1,
                        _ => false,
                    });
                    if let Some(bad_st) = violator {
                        let trace = reconstruct_trace(&all_parents, bad_st);
                        let trigger_ev = trace
                            .last()
                            .map(|t| t.event.as_str())
                            .unwrap_or("fault");
                        fault_broken.push(InvariantSuggestion {
                            kind: SuggestionKind::FaultBrokenCandidate,
                            annotation_comment: format!("// @ilvm-invariant: {expr_str}"),
                            rationale: format!(
                                "holds on all {} happy-path idle states (max cardinality 1), but VIOLATED on adversarial path via `{trigger_ev}`",
                                happy_states.len()
                            ),
                            expr: expr_str,
                            kills_mutants: None,
                            violating_trace: trace,
                        });
                    } else {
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

    // 4a. Mutual exclusion / teardown cleanup: `A => !B` (deduplicated unordered pairs)
    for i in 0..atoms.len() {
        for j in (i + 1)..atoms.len() {
            let a = &atoms[i];
            let b = &atoms[j];
            if a.field == b.field {
                continue;
            }
            // Must hold on 100% of happy states: never both A and B true
            let holds_happy = happy_states
                .iter()
                .all(|s| !(a.eval.eval(s) && b.eval.eval(s)));
            if !holds_happy {
                continue;
            }
            // Pick canonical reading direction (higher priority on LHS)
            let (lhs, rhs) = if a.lhs_priority >= b.lhs_priority {
                (a, b)
            } else {
                (b, a)
            };
            let expr_str = format!("{} => {}", lhs.pos_expr, rhs.neg_expr);
            if !seen_exprs.insert(expr_str.clone()) {
                continue;
            }
            if is_already_declared(&expr_str, &existing_norm) {
                continue;
            }

            // Test on all adversarial states
            let violator = all_states
                .iter()
                .find(|s| lhs.eval.eval(s) && rhs.eval.eval(s));
            if let Some(bad_st) = violator {
                let trace = reconstruct_trace(&all_parents, bad_st);
                let trigger_ev = trace
                    .last()
                    .map(|t| t.event.as_str())
                    .unwrap_or("fault");
                fault_broken.push(InvariantSuggestion {
                    kind: SuggestionKind::FaultBrokenCandidate,
                    annotation_comment: format!("// @ilvm-invariant: {expr_str}"),
                    rationale: format!(
                        "holds on all {} happy-path states, but VIOLATED on adversarial path via `{trigger_ev}`",
                        happy_states.len()
                    ),
                    expr: expr_str,
                    kills_mutants: None,
                    violating_trace: trace,
                });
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

    // 4b. Positive dependency implications: `A => B`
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
            if !seen_exprs.insert(expr_str.clone()) {
                continue;
            }
            if is_already_declared(&expr_str, &existing_norm) {
                continue;
            }
            let violator = all_states
                .iter()
                .find(|s| a.eval.eval(s) && !b.eval.eval(s));
            if let Some(bad_st) = violator {
                let trace = reconstruct_trace(&all_parents, bad_st);
                let trigger_ev = trace
                    .last()
                    .map(|t| t.event.as_str())
                    .unwrap_or("fault");
                fault_broken.push(InvariantSuggestion {
                    kind: SuggestionKind::FaultBrokenCandidate,
                    annotation_comment: format!("// @ilvm-invariant: {expr_str}"),
                    rationale: format!(
                        "holds on all {} happy-path states, but VIOLATED on adversarial path via `{trigger_ev}`",
                        happy_states.len()
                    ),
                    expr: expr_str,
                    kills_mutants: None,
                    violating_trace: trace,
                });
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

    // 5. Anti-vacuity mutation verification for top LockCandidates & existing invariants
    let mut mutation_score_pct = None;
    if cfg.check_mutation_score && !ir.invariants.is_empty() && all_states.len() <= 2_500 {
        let mut_cfg = CheckConfig {
            max_states: cfg.max_states.min(2_500),
            max_u64_bound: cfg.max_u64_bound,
            ..CheckConfig::default()
        };
        if let Ok(mrep) = mutate_module(ir, &mut_cfg)
            && mrep.total_mutants > 0
        {
            mutation_score_pct = Some(mrep.mutation_score_pct());
        }
    }

    // Evaluate mutant-kill strength of up to 12 LockCandidates to rank non-vacuous ones first
    if cfg.check_mutation_score && all_states.len() <= 1_500 {
        let mut_cfg = CheckConfig {
            max_states: cfg.max_states.min(1_500),
            max_u64_bound: cfg.max_u64_bound,
            ..CheckConfig::default()
        };
        for cand in lock_candidates.iter_mut().take(12) {
            if let Ok(parsed) = parse_standalone_expr(&cand.expr) {
                let mut probe = ir.clone();
                probe.invariants = vec![InvariantDecl {
                    id: "INV_SUGGESTED_PROBE".to_string(),
                    description: cand.expr.clone(),
                    expr: parsed,
                    span: Span { line: 1, col: 1 },
                }];
                if let Ok(mrep) = mutate_module(&probe, &mut_cfg) {
                    cand.kills_mutants = Some(mrep.killed);
                    if mrep.killed > 0 {
                        cand.rationale.push_str(&format!(
                            "; anti-vacuity verified (kills {}/{} protocol mutants)",
                            mrep.killed, mrep.total_mutants
                        ));
                    }
                }
            }
        }
        // Sort LockCandidates: mutant-killing candidates first (descending kills), then deterministic expr order
        lock_candidates.sort_by(|a, b| {
            let ka = a.kills_mutants.unwrap_or(0);
            let kb = b.kills_mutants.unwrap_or(0);
            kb.cmp(&ka).then_with(|| a.expr.cmp(&b.expr))
        });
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

    let mut gap_reasons = Vec::new();
    let well_covered_by_mutations =
        !ir.invariants.is_empty() && mutation_score_pct.is_some_and(|s| s >= cfg.min_mutation_score_pct);
    if has_fault_broken && !well_covered_by_mutations {
        gap_reasons.push("FAULT_BROKEN_IMPLICIT_CONTRACT".to_string());
    }
    if ir.invariants.is_empty() && !candidates.is_empty() {
        gap_reasons.push("NO_INVARIANTS_ON_STATEFUL_FSM".to_string());
    }
    if let Some(score) = mutation_score_pct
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
            "No invariant gap detected on `{}` ({} invariant(s) declared).",
            ir.name,
            ir.invariants.len()
        )
    } else if has_fault_broken {
        format!(
            "ACTION FOR AGENT: Inspect `{}` — a happy-path invariant candidate is broken on a fault/cancel/concurrency path. Confirm intended contract and add `// @ilvm-invariant: <expr>` (or `# @ilvm-invariant: <expr>` in Python) above the class/struct, then re-run `ilvm fsm-check`.",
            ir.name
        )
    } else {
        let top = candidates
            .first()
            .map(|c| c.expr.as_str())
            .unwrap_or("<expr>");
        format!(
            "ACTION FOR AGENT: `{}` is a stateful FSM with an invariant coverage gap. Review the class methods and lock the intended safety invariant with `// @ilvm-invariant: {top}` (or `invariant INV_... \"...\" {{ {top} }}` in `.ilvm`), then verify with `ilvm fsm-check` / `ilvm mutate`.",
            ir.name
        )
    };

    Ok(InvariantGapReport {
        module: ir.name.clone(),
        declared_invariants: ir.invariants.len(),
        happy_states: happy_states.len(),
        all_states: all_states.len(),
        mutation_score_pct,
        has_gap,
        gap_reasons,
        available_fields,
        candidates,
        agent_prompt_hint,
    })
}

type StateParents = BTreeMap<MachineState, (Option<MachineState>, String)>;

fn explore_states(
    ir: &IrModule,
    init: &MachineState,
    cfg: &CheckConfig,
    happy_only: bool,
) -> Result<(Vec<MachineState>, StateParents), Diagnostic> {
    let mut visited: BTreeSet<MachineState> = BTreeSet::new();
    let mut parents: BTreeMap<MachineState, (Option<MachineState>, String)> = BTreeMap::new();
    let mut states: Vec<MachineState> = Vec::new();
    let mut queue: VecDeque<MachineState> = VecDeque::new();

    visited.insert(init.clone());
    parents.insert(init.clone(), (None, "Init".to_string()));
    states.push(init.clone());
    queue.push_back(init.clone());

    while let Some(st) = queue.pop_front() {
        if visited.len() >= cfg.max_states {
            break;
        }
        for (ev, _, next_st) in next_transitions(ir, &st, cfg)? {
            if happy_only
                && (fair_action_key(&ev).is_none() || ev.starts_with("concurrent "))
            {
                continue;
            }
            if !visited.contains(&next_st) && visited.len() < cfg.max_states {
                visited.insert(next_st.clone());
                parents.insert(next_st.clone(), (Some(st.clone()), ev));
                states.push(next_st.clone());
                queue.push_back(next_st);
            }
        }
    }

    Ok((states, parents))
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
                        lhs_priority: field_lhs_priority(&f.name, None),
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
                                lhs_priority: field_lhs_priority(&f.name, Some(v)),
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
                        lhs_priority: field_lhs_priority(&f.name, None),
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
                        lhs_priority: field_lhs_priority(&f.name, None),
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
    out.push_str("  ]\n");
    out.push_str("}\n");
    out
}
