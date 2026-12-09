//! Pure, zero-I/O state-graph semantic linter, implicit-state discoverer,
//! state-complexity analyzer (`STATE_SPACE_EXPLOSION` / `GHOST_STATE_RATIO`),
//! and Code-to-`.ilvm` contract sync drift detector.
//!
//! Runs natively on `FlowIR` via pure-Rust BFS — zero TLA+, zero TLC, zero JVM.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::ast::{Diagnostic, FairnessMode, TypeExpr};
use crate::checker::{
    CheckConfig, ConcurrencyFootprints, MachineState, TraceStep, Value, build_initial_state,
    check_all_invariants, check_monotonicity, eval_expr, json_esc, next_transitions,
    next_transitions_with_por, reconstruct_trace, step_active_frames_only,
    targeted_concurrent_spawns,
};
use crate::ir::IrModule;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TraceConfidence {
    /// Every transition along the shortest path was determined purely by tracked state guards
    /// (zero abstract external condition parameters).
    Exact,
    /// At least one step along the shortest path branched on an abstract external condition
    /// (`cond_*` parameter); verify via unit test or add an assumption.
    Symbolic,
}

impl TraceConfidence {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Exact => "EXACT",
            Self::Symbolic => "SYMBOLIC",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum GraphLintKind {
    InvariantViolation,
    StateSpaceExplosion,
    GhostStateRatio,
    Deadlock,
    LivelockTrap,
    LivenessViolation,
    TerminalResurrection,
    FaultBrokenInvariant,
    UnreachableFlow,
    UnreachableCheckpoint,
    ContractDrift,
}

impl GraphLintKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::InvariantViolation => "INVARIANT_VIOLATION",
            Self::StateSpaceExplosion => "STATE_SPACE_EXPLOSION",
            Self::GhostStateRatio => "GHOST_STATE_RATIO",
            Self::Deadlock => "DEADLOCK",
            Self::LivelockTrap => "LIVELOCK_TRAP",
            Self::LivenessViolation => "LIVENESS_VIOLATION",
            Self::TerminalResurrection => "TERMINAL_RESURRECTION",
            Self::FaultBrokenInvariant => "FAULT_BROKEN_INVARIANT",
            Self::UnreachableFlow => "UNREACHABLE_FLOW",
            Self::UnreachableCheckpoint => "UNREACHABLE_CHECKPOINT",
            Self::ContractDrift => "CONTRACT_DRIFT",
        }
    }
}

/// Transition-level symbolic branch predicate guard lifted during true Predicate-Lifting CEGAR
/// (`M ∧ ¬Π`). Prunes the concretely refuted symbolic branch assignment across **all** reachable
/// prefixes without prefix-automaton state explosion.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CegarPredicateGuard {
    /// Target flow name (`call <flow_name>(...)` / `concurrent call <flow_name>(...)`).
    pub flow_name: String,
    /// Concrete `(param_index, bool_value)` bindings on `cond_*` parameters proved infeasible.
    pub refuted_cond_bindings: Vec<(usize, bool)>,
    /// Optional abstract pre-state guard (`field_name -> formatted value`); empty means flow-wide.
    pub pre_state_guard: BTreeMap<String, String>,
}

/// Predicate refinement constraint lifted from a concretely refuted `SYMBOLIC` counterexample
/// during iterative CEGAR (`--verify-repro`, Clarke et al. CAV 2000 / Predicate-Lifting `M ∧ ¬Π`
/// + Trace-Abstraction fallback `M × A_{¬Π}`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CegarRefinementRule {
    /// Violation ID whose spurious counterexample trace was concretely refuted.
    pub violation_id: String,
    /// Exact sequence of non-`Init` transition events `[e_1, ..., e_k]` proved concretely
    /// infeasible (used by prefix-only ablation mode or as fallback when no `cond_*` guard exists).
    pub blocked_event_prefix: Vec<String>,
    /// Lifted data-plane branch predicate guards pruned across all reachable prefixes.
    pub predicate_guards: Vec<CegarPredicateGuard>,
}

/// Lift a legacy prefix-only Trace-Abstraction CEGAR blocking rule from a concretely refuted
/// `SYMBOLIC` violation. Never refutes an `EXACT` violation (`INV_CEGAR_EXACT_NEVER_REFUTED`).
pub fn lift_cegar_refinement_rule(violation: &GraphLintViolation) -> Option<CegarRefinementRule> {
    if violation.confidence != TraceConfidence::Symbolic {
        return None;
    }
    let events: Vec<String> = violation
        .trace
        .iter()
        .filter(|s| s.event != "Init" && !s.event.starts_with("[CYCLE] "))
        .map(|s| s.event.clone())
        .collect();
    if events.is_empty() {
        return None;
    }
    Some(CegarRefinementRule {
        violation_id: violation.id.clone(),
        blocked_event_prefix: events,
        predicate_guards: Vec::new(),
    })
}

fn parse_call_event_args(event: &str) -> Option<(String, Vec<String>)> {
    let rest = event
        .strip_prefix("call ")
        .or_else(|| event.strip_prefix("concurrent call "))?;
    let (fname, tail) = rest.split_once('(')?;
    let inner = tail.strip_suffix(')').unwrap_or(tail).trim();
    let args = if inner.is_empty() {
        Vec::new()
    } else {
        inner
            .split(',')
            .map(|a| a.trim().to_string())
            .collect()
    };
    Some((fname.trim().to_string(), args))
}

fn extract_symbolic_cond_bindings(
    ir: &IrModule,
    flow_name: &str,
    args: &[String],
) -> Vec<(usize, bool)> {
    let Some(flow) = ir.flows.iter().find(|f| f.name == flow_name) else {
        return Vec::new();
    };
    let mut bindings = Vec::new();
    for (idx, param) in flow.params.iter().enumerate() {
        if !param.name.starts_with("cond_") {
            continue;
        }
        if let Some(arg) = args.get(idx) {
            if arg == "true" {
                bindings.push((idx, true));
            } else if arg == "false" {
                bindings.push((idx, false));
            }
        }
    }
    bindings
}

fn parse_refuted_step_hint(hint: &str) -> (Option<usize>, Option<String>) {
    let mut step_idx = None;
    let mut flow_name = None;
    for tok in hint.split_whitespace() {
        let clean = tok.trim_matches(|c: char| matches!(c, ',' | ';' | ')' | '(' | ']'));
        if let Some(v) = clean.strip_prefix("refuted_step=")
            && let Ok(n) = v.parse::<usize>()
            && n >= 1
        {
            step_idx = Some(n);
        } else if let Some(v) = clean.strip_prefix("flow=")
            && !v.is_empty()
        {
            flow_name = Some(v.to_string());
        }
    }
    (step_idx, flow_name)
}

/// Lift a true Predicate-Lifting CEGAR guard (`M ∧ ¬Π`) from a concretely refuted `SYMBOLIC`
/// violation and optional concrete divergence telemetry (`refuted_step=<1-based> flow=<ilvm_name>`).
///
/// Prunes the infeasible symbolic branch assignment across **all** reachable prefixes in a single
/// refinement step, unmasking deeper real bugs without prefix-blocklist exhaustion.
/// Never refutes an `EXACT` violation (`INV_CEGAR_EXACT_NEVER_REFUTED`).
pub fn lift_cegar_predicate_rule(
    ir: &IrModule,
    violation: &GraphLintViolation,
    refuted_step_hint: Option<&str>,
) -> Option<CegarRefinementRule> {
    if violation.confidence != TraceConfidence::Symbolic {
        return None;
    }
    let events: Vec<String> = violation
        .trace
        .iter()
        .filter(|s| s.event != "Init" && !s.event.starts_with("[CYCLE] "))
        .map(|s| s.event.clone())
        .collect();
    if events.is_empty() {
        return None;
    }

    // Collect every 1-based call step along the trace together with its symbolic `cond_*` bindings.
    type SymbolicCallStep = (usize, String, Vec<(usize, bool)>);
    let mut call_steps: Vec<SymbolicCallStep> = Vec::new();
    let mut call_ordinal = 0usize;
    for step in &violation.trace {
        if let Some((fname, args)) = parse_call_event_args(&step.event) {
            call_ordinal += 1;
            let bindings = extract_symbolic_cond_bindings(ir, &fname, &args);
            call_steps.push((call_ordinal, fname, bindings));
        }
    }

    let (hint_step, hint_flow) = refuted_step_hint
        .map(parse_refuted_step_hint)
        .unwrap_or((None, None));

    // Selection order (earliest concrete divergence pinpointing the infeasible branch):
    // 1. Exact hinted `(refuted_step, flow)` if it has symbolic `cond_*` bindings.
    // 2. Nearest symbolic call step at or before `refuted_step` (if divergence surfaced at a later step).
    // 3. Matching `hint_flow` with symbolic bindings.
    // 4. Last symbolic call step in the trace (decision point closest to the refuted violation).
    let chosen = hint_step
        .and_then(|hs| {
            call_steps
                .iter()
                .find(|(ord, fname, b)| {
                    *ord == hs
                        && !b.is_empty()
                        && hint_flow.as_ref().is_none_or(|hf| hf == fname)
                })
                .or_else(|| {
                    call_steps
                        .iter()
                        .rev()
                        .find(|(ord, _, b)| *ord <= hs && !b.is_empty())
                })
        })
        .or_else(|| {
            hint_flow.as_ref().and_then(|hf| {
                call_steps
                    .iter()
                    .rev()
                    .find(|(_, fname, b)| fname == hf && !b.is_empty())
            })
        })
        .or_else(|| call_steps.iter().rev().find(|(_, _, b)| !b.is_empty()));

    if let Some((_, flow_name, bindings)) = chosen {
        return Some(CegarRefinementRule {
            violation_id: violation.id.clone(),
            blocked_event_prefix: events,
            predicate_guards: vec![CegarPredicateGuard {
                flow_name: flow_name.clone(),
                refuted_cond_bindings: bindings.clone(),
                pre_state_guard: BTreeMap::new(),
            }],
        });
    }

    // Fallback: prefix subtraction if trace had no parseable `cond_*` call step.
    Some(CegarRefinementRule {
        violation_id: violation.id.clone(),
        blocked_event_prefix: events,
        predicate_guards: Vec::new(),
    })
}

fn is_transition_pruned_by_predicate(
    cur_state: &MachineState,
    event: &str,
    rules: &[CegarRefinementRule],
) -> bool {
    if rules.iter().all(|r| r.predicate_guards.is_empty()) {
        return false;
    }
    let Some((fname, args)) = parse_call_event_args(event) else {
        return false;
    };
    for rule in rules {
        for guard in &rule.predicate_guards {
            if guard.flow_name != fname || guard.refuted_cond_bindings.is_empty() {
                continue;
            }
            let conds_match = guard.refuted_cond_bindings.iter().all(|&(pidx, expected)| {
                let want = if expected { "true" } else { "false" };
                args.get(pidx).map(String::as_str) == Some(want)
            });
            if !conds_match {
                continue;
            }
            let state_matches = guard.pre_state_guard.iter().all(|(fld, expected_val)| {
                cur_state
                    .fields
                    .get(fld)
                    .map(|v| format!("{v}"))
                    .as_deref()
                    == Some(expected_val.as_str())
            });
            if state_matches {
                return true;
            }
        }
    }
    false
}

type CegarPrefixState = Vec<(usize, usize)>;
type ProdKey = (MachineState, CegarPrefixState);

fn initial_cegar_prefix(rules: &[CegarRefinementRule]) -> CegarPrefixState {
    rules
        .iter()
        .enumerate()
        .filter(|(_, r)| r.predicate_guards.is_empty() && !r.blocked_event_prefix.is_empty())
        .map(|(idx, _)| (idx, 0usize))
        .collect()
}

/// Advance the stutter-invariant trace-subtraction automaton `A_{¬Π}` on transition `event`.
/// Returns `None` iff `event` completes a concretely refuted trace prefix (pruning ONLY that trace).
/// Preserves prefix cursors across no-op self-loops (`next_state == cur_state`) and re-anchors
/// on cycles returning to `init`, preventing stuttering/cycle pumping during multi-iteration CEGAR.
fn step_cegar_prefix(
    active: &[(usize, usize)],
    event: &str,
    cur_state: &MachineState,
    next_state: &MachineState,
    init_state: &MachineState,
    rules: &[CegarRefinementRule],
) -> Option<CegarPrefixState> {
    if rules.is_empty() {
        return Some(Vec::new());
    }
    if next_state == cur_state {
        return Some(active.to_vec());
    }
    let mut next = Vec::new();
    for &(rule_idx, pos) in active {
        let prefix = &rules[rule_idx].blocked_event_prefix;
        if prefix.get(pos).map(String::as_str) == Some(event) {
            if pos + 1 == prefix.len() {
                return None;
            }
            next.push((rule_idx, pos + 1));
        }
    }
    if next_state == init_state {
        return Some(initial_cegar_prefix(rules));
    }
    Some(next)
}

fn reconstruct_prod_trace(
    parents: &BTreeMap<ProdKey, (Option<ProdKey>, String)>,
    target: &ProdKey,
) -> Vec<TraceStep> {
    let mut rev = Vec::new();
    let mut cur = Some(target.clone());
    while let Some(key) = cur {
        if let Some((parent, ev)) = parents.get(&key) {
            rev.push(TraceStep {
                event: ev.clone(),
                state_summary: key.0.format_summary(),
            });
            cur = parent.clone();
        } else {
            break;
        }
    }
    rev.reverse();
    rev
}

#[derive(Debug, Clone, PartialEq)]
pub struct GraphLintConfig {
    pub max_states: usize,
    pub max_u64_bound: u64,
    /// Maximum concurrent active frames allowed to interleave across `@io` / `.await` checkpoints.
    /// Default = 1 (sequential). Set >= 2 (`--concurrency 2`) to catch async re-entrancy & close races!
    pub max_concurrent_frames: usize,
    /// Maximum allowed distinct reachable `Idle` states before raising `STATE_SPACE_EXPLOSION`.
    pub max_reachable_states: usize,
    /// Minimum ghost-state ratio `(cartesian - reachable) / cartesian` (for `cartesian >= 16`)
    /// before raising `GHOST_STATE_RATIO`.
    pub max_ghost_ratio: f64,
    /// Concretely refuted `SYMBOLIC` trace prefixes subtracted via Trace-Abstraction CEGAR (`M × A_{¬Π}`).
    pub cegar_refinements: Vec<CegarRefinementRule>,
}

impl Default for GraphLintConfig {
    fn default() -> Self {
        Self {
            max_states: 8_192,
            max_u64_bound: 4,
            max_concurrent_frames: 1,
            max_reachable_states: 256,
            max_ghost_ratio: 0.90,
            cegar_refinements: Vec::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscoveredImplicitState {
    pub id: usize,
    pub fields: BTreeMap<String, String>,
    pub summary: String,
    pub is_init: bool,
    pub is_terminal: bool,
    pub is_deadlock: bool,
    /// True if the shortest path to this state traversed a fault (`Rejected` or `Ambiguous`) edge.
    pub fault_only: bool,
    pub incoming_flows: BTreeSet<String>,
    pub outgoing_flows: BTreeSet<String>,
    pub shortest_trace: Vec<TraceStep>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GraphLintViolation {
    pub kind: GraphLintKind,
    pub id: String,
    pub confidence: TraceConfidence,
    pub message: String,
    pub fix_hint: String,
    pub trace: Vec<TraceStep>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProvenLivenessProperty {
    pub id: String,
    pub description: String,
    pub fairness: FairnessMode,
    pub trigger_witnessed_states: usize,
    pub is_cancel_recovery: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct StateGraphAnalysis {
    pub module_name: String,
    pub state_name: String,
    pub version: u64,
    pub cartesian_states: u128,
    pub reachable_idle_states: usize,
    pub states_explored: usize,
    pub edges_explored: usize,
    pub truncated: bool,
    pub ghost_state_ratio: f64,
    pub discovered_states: Vec<DiscoveredImplicitState>,
    /// Maximal cliques (size >= 2) of non-ghost `bool` fields that are never simultaneously `true`
    /// across all reachable `Idle` states -> direct `enum` folding suggestions.
    pub mutually_exclusive_groups: Vec<Vec<String>>,
    /// Observed implications `(a, b)` meaning `a => b` holds across all reachable `Idle` states
    /// (where `a` is `true` in >= 1 state and `b` is `false` in >= 1 state, excluding trivial tautologies).
    pub implied_invariants: Vec<(String, String)>,
    pub unreachable_flows: Vec<String>,
    pub unreachable_checkpoints: Vec<String>,
    pub proven_liveness: Vec<ProvenLivenessProperty>,
    pub violations: Vec<GraphLintViolation>,
}

impl StateGraphAnalysis {
    pub fn has_blocking_violations(&self) -> bool {
        self.violations.iter().any(|v| {
            matches!(
                v.kind,
                GraphLintKind::InvariantViolation
                    | GraphLintKind::StateSpaceExplosion
                    | GraphLintKind::Deadlock
                    | GraphLintKind::LivelockTrap
                    | GraphLintKind::LivenessViolation
                    | GraphLintKind::TerminalResurrection
                    | GraphLintKind::FaultBrokenInvariant
                    | GraphLintKind::ContractDrift
            )
        })
    }
}

/// Explore the full bounded state graph of `ir` without stopping at the first violation,
/// discovering all reachable implicit states, mutex flag cliques, observed implication invariants,
/// state-complexity metrics (`STATE_SPACE_EXPLOSION` / `GHOST_STATE_RATIO`), deadlocks,
/// terminal resurrections, unreachable flows/checkpoints, and shortest violation traces.
pub fn analyze_state_graph(
    ir: &IrModule,
    cfg: &GraphLintConfig,
) -> Result<StateGraphAnalysis, Diagnostic> {
    let seq_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: 1,
        concurrent_por: false,
        ..CheckConfig::default()
    };
    let conc_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: cfg.max_concurrent_frames.max(1),
        concurrent_por: cfg.max_concurrent_frames >= 2,
        ..CheckConfig::default()
    };
    let init = build_initial_state(ir)?;

    let mut visited: BTreeSet<ProdKey> = BTreeSet::new();
    let mut parents: BTreeMap<MachineState, (Option<MachineState>, String)> = BTreeMap::new();
    let mut prod_parents: BTreeMap<ProdKey, (Option<ProdKey>, String)> = BTreeMap::new();
    let mut state_index: BTreeMap<ProdKey, usize> = BTreeMap::new();
    let mut indexed_states: Vec<MachineState> = Vec::new();
    let mut indexed_keys: Vec<ProdKey> = Vec::new();
    let mut adj: Vec<Vec<(String, usize)>> = Vec::new();
    let mut queue: VecDeque<ProdKey> = VecDeque::new();
    let mut reachable_checkpoints: BTreeSet<String> = BTreeSet::new();
    let mut called_flows: BTreeSet<String> = BTreeSet::new();
    let mut edges_explored = 0usize;
    let mut seq_truncated = false;
    let mut truncated = false;

    // Track per-idle-state incoming/outgoing flows and whether any transition changes state.
    let mut idle_incoming: BTreeMap<BTreeMap<String, Value>, BTreeSet<String>> = BTreeMap::new();
    let mut idle_outgoing: BTreeMap<BTreeMap<String, Value>, BTreeSet<String>> = BTreeMap::new();
    let mut idle_has_progress: BTreeSet<BTreeMap<String, Value>> = BTreeSet::new();
    let mut idle_first_state: BTreeMap<BTreeMap<String, Value>, MachineState> = BTreeMap::new();

    // Track first (shortest) counterexample per invariant ID / violation class.
    let mut seen_violations: BTreeSet<String> = BTreeSet::new();
    let mut violations: Vec<GraphLintViolation> = Vec::new();

    let non_ghost_fields: Vec<&crate::ast::StateField> =
        ir.fields.iter().filter(|f| !f.ghost).collect();

    if let Some((inv_id, desc)) = check_all_invariants(ir, &init)? {
        seen_violations.insert(inv_id.clone());
        let trace = vec![TraceStep {
            event: "Init".to_string(),
            state_summary: init.format_summary(),
        }];
        violations.push(GraphLintViolation {
            kind: GraphLintKind::InvariantViolation,
            id: inv_id,
            confidence: TraceConfidence::Exact,
            message: format!("Initial state violates invariant: {desc}"),
            fix_hint: "Ensure constructor / initial field values satisfy all invariants."
                .to_string(),
            trace,
        });
    }

    let init_key: ProdKey = (init.clone(), initial_cegar_prefix(&cfg.cegar_refinements));
    visited.insert(init_key.clone());
    parents.insert(init.clone(), (None, "Init".to_string()));
    prod_parents.insert(init_key.clone(), (None, "Init".to_string()));
    state_index.insert(init_key.clone(), 0);
    indexed_states.push(init.clone());
    indexed_keys.push(init_key.clone());
    adj.push(Vec::new());
    idle_first_state.insert(init.fields.clone(), init.clone());
    queue.push_back(init_key);

    // Phase 1: Complete sequential skeleton BFS (`k = 1`).
    // Discovers every reachable `@checkpoint` and sequential violation cleanly before concurrent fan-out.
    while let Some(cur_key) = queue.pop_front() {
        let u_idx = state_index[&cur_key];
        let (ref state, ref cur_prefix) = cur_key;
        if state.is_idle() {
            idle_first_state
                .entry(state.fields.clone())
                .or_insert_with(|| state.clone());
        } else {
            for frame in &state.active_frames {
                reachable_checkpoints.insert(frame.checkpoint.clone());
            }
        }

        if visited.len() >= cfg.max_states {
            seq_truncated = true;
            truncated = true;
            break;
        }

        let transitions = next_transitions(ir, state, &seq_cfg)?;
        let prev_torn_down = is_torn_down_state(&state.fields);
        let prev_non_ghost = project_non_ghost(&state.fields, &non_ghost_fields);

        for (event, _outcome_tag, next_state) in transitions {
            if is_transition_pruned_by_predicate(state, &event, &cfg.cegar_refinements) {
                continue;
            }
            let Some(next_prefix) = step_cegar_prefix(
                cur_prefix,
                &event,
                state,
                &next_state,
                &init,
                &cfg.cegar_refinements,
            ) else {
                continue;
            };
            edges_explored += 1;
            record_idle_flow_bookkeeping(
                state,
                &event,
                &next_state,
                &mut called_flows,
                &mut idle_incoming,
                &mut idle_outgoing,
                &mut idle_has_progress,
            );
            check_transition_violations(
                ir,
                &cur_key,
                &event,
                &next_state,
                prev_torn_down,
                &prev_non_ghost,
                &non_ghost_fields,
                &prod_parents,
                &mut seen_violations,
                &mut violations,
            )?;

            let next_key: ProdKey = (next_state.clone(), next_prefix);
            let v_idx_opt = if let Some(&existing) = state_index.get(&next_key) {
                Some(existing)
            } else if visited.len() < cfg.max_states {
                let new_idx = indexed_states.len();
                visited.insert(next_key.clone());
                parents
                    .entry(next_state.clone())
                    .or_insert_with(|| (Some(state.clone()), event.clone()));
                prod_parents.insert(next_key.clone(), (Some(cur_key.clone()), event.clone()));
                state_index.insert(next_key.clone(), new_idx);
                indexed_states.push(next_state);
                indexed_keys.push(next_key.clone());
                adj.push(Vec::new());
                queue.push_back(next_key);
                Some(new_idx)
            } else {
                seq_truncated = true;
                truncated = true;
                None
            };
            if let Some(v_idx) = v_idx_opt {
                adj[u_idx].push((event, v_idx));
            }
        }
    }

    // Snapshot the complete, unpruned sequential (`k = 1`) state graph before Phase 2/3
    // concurrent POR begins. Mazurkiewicz conflict POR is sound for safety but can prune
    // non-conflicting concurrent fair-progress edges or saturate `max_states`, so exact
    // Streett SF liveness (`eventually` / `LIVE_CANCEL_RECOVERY_*`) evaluates on this
    // complete sequential graph whenever `!seq_truncated`.
    let seq_states_len = indexed_states.len();
    let seq_adj: Vec<Vec<(String, usize)>> = if !seq_truncated && cfg.max_concurrent_frames >= 2 {
        adj.clone()
    } else {
        Vec::new()
    };

    // Phase 2 & 3 (only when `--concurrency >= 2`):
    // - Phase 2: Targeted `@checkpoint × Teardown/Conflict` race probe across EVERY suspended
    //   checkpoint discovered in Phase 1, immediately resuming parked frames after concurrent
    //   teardown/mutation so post-`.await` TOCTOU races are caught BEFORE O(C^2) frame blowup.
    // - Phase 3: General conflict-POR `k >= 2` BFS over the remaining budget.
    if cfg.max_concurrent_frames >= 2 && !seq_truncated {
        let footprints = ConcurrencyFootprints::compute(ir);
        let suspended_seeds: Vec<ProdKey> = indexed_keys
            .iter()
            .filter(|(st, _)| !st.is_idle())
            .cloned()
            .collect();
        let mut probe_queue: VecDeque<ProdKey> = VecDeque::new();
        let mut general_queue: VecDeque<ProdKey> = VecDeque::new();

        // Phase 2a: inject teardown & conflicting mutators into every suspended checkpoint
        for seed_key in &suspended_seeds {
            if visited.len() >= cfg.max_states {
                truncated = true;
                break;
            }
            let u_idx = state_index[seed_key];
            let (ref seed, ref seed_prefix) = *seed_key;
            let prev_torn_down = is_torn_down_state(&seed.fields);
            let prev_non_ghost = project_non_ghost(&seed.fields, &non_ghost_fields);
            let spawns = targeted_concurrent_spawns(ir, seed, &conc_cfg, &footprints)?;
            for (event, _outcome_tag, next_state) in spawns {
                if is_transition_pruned_by_predicate(seed, &event, &cfg.cegar_refinements) {
                    continue;
                }
                let Some(next_prefix) = step_cegar_prefix(
                    seed_prefix,
                    &event,
                    seed,
                    &next_state,
                    &init,
                    &cfg.cegar_refinements,
                ) else {
                    continue;
                };
                edges_explored += 1;
                record_idle_flow_bookkeeping(
                    seed,
                    &event,
                    &next_state,
                    &mut called_flows,
                    &mut idle_incoming,
                    &mut idle_outgoing,
                    &mut idle_has_progress,
                );
                check_transition_violations(
                    ir,
                    seed_key,
                    &event,
                    &next_state,
                    prev_torn_down,
                    &prev_non_ghost,
                    &non_ghost_fields,
                    &prod_parents,
                    &mut seen_violations,
                    &mut violations,
                )?;
                let next_key: ProdKey = (next_state.clone(), next_prefix);
                let v_idx_opt = if let Some(&existing) = state_index.get(&next_key) {
                    Some(existing)
                } else if visited.len() < cfg.max_states {
                    let new_idx = indexed_states.len();
                    visited.insert(next_key.clone());
                    parents
                        .entry(next_state.clone())
                        .or_insert_with(|| (Some(seed.clone()), event.clone()));
                    prod_parents.insert(next_key.clone(), (Some(seed_key.clone()), event.clone()));
                    state_index.insert(next_key.clone(), new_idx);
                    indexed_states.push(next_state.clone());
                    indexed_keys.push(next_key.clone());
                    adj.push(Vec::new());
                    if next_state.is_idle() {
                        idle_first_state
                            .entry(next_state.fields.clone())
                            .or_insert_with(|| next_state.clone());
                    } else {
                        for frame in &next_state.active_frames {
                            reachable_checkpoints.insert(frame.checkpoint.clone());
                        }
                        probe_queue.push_back(next_key.clone());
                    }
                    general_queue.push_back(next_key);
                    Some(new_idx)
                } else {
                    truncated = true;
                    None
                };
                if let Some(v_idx) = v_idx_opt {
                    adj[u_idx].push((event, v_idx));
                }
            }
        }

        // Phase 2b: resume parked frames right after concurrent teardown/mutation (no extra spawning)
        let probe_limit = visited.len().saturating_add((cfg.max_states / 2).max(256)).min(cfg.max_states);
        while let Some(cur_key) = probe_queue.pop_front() {
            if visited.len() >= probe_limit {
                if visited.len() >= cfg.max_states {
                    truncated = true;
                }
                break;
            }
            let u_idx = state_index[&cur_key];
            let (ref state, ref cur_prefix) = cur_key;
            let prev_torn_down = is_torn_down_state(&state.fields);
            let prev_non_ghost = project_non_ghost(&state.fields, &non_ghost_fields);
            let steps = step_active_frames_only(ir, state, &conc_cfg)?;
            for (event, _outcome_tag, next_state) in steps {
                if is_transition_pruned_by_predicate(state, &event, &cfg.cegar_refinements) {
                    continue;
                }
                let Some(next_prefix) = step_cegar_prefix(
                    cur_prefix,
                    &event,
                    state,
                    &next_state,
                    &init,
                    &cfg.cegar_refinements,
                ) else {
                    continue;
                };
                edges_explored += 1;
                record_idle_flow_bookkeeping(
                    state,
                    &event,
                    &next_state,
                    &mut called_flows,
                    &mut idle_incoming,
                    &mut idle_outgoing,
                    &mut idle_has_progress,
                );
                check_transition_violations(
                    ir,
                    &cur_key,
                    &event,
                    &next_state,
                    prev_torn_down,
                    &prev_non_ghost,
                    &non_ghost_fields,
                    &prod_parents,
                    &mut seen_violations,
                    &mut violations,
                )?;
                let next_key: ProdKey = (next_state.clone(), next_prefix);
                let v_idx_opt = if let Some(&existing) = state_index.get(&next_key) {
                    Some(existing)
                } else if visited.len() < probe_limit {
                    let new_idx = indexed_states.len();
                    visited.insert(next_key.clone());
                    parents
                        .entry(next_state.clone())
                        .or_insert_with(|| (Some(state.clone()), event.clone()));
                    prod_parents.insert(next_key.clone(), (Some(cur_key.clone()), event.clone()));
                    state_index.insert(next_key.clone(), new_idx);
                    indexed_states.push(next_state.clone());
                    indexed_keys.push(next_key.clone());
                    adj.push(Vec::new());
                    if next_state.is_idle() {
                        idle_first_state
                            .entry(next_state.fields.clone())
                            .or_insert_with(|| next_state.clone());
                    } else {
                        for frame in &next_state.active_frames {
                            reachable_checkpoints.insert(frame.checkpoint.clone());
                        }
                        probe_queue.push_back(next_key.clone());
                    }
                    general_queue.push_back(next_key);
                    Some(new_idx)
                } else {
                    if visited.len() >= cfg.max_states {
                        truncated = true;
                    }
                    None
                };
                if let Some(v_idx) = v_idx_opt {
                    adj[u_idx].push((event, v_idx));
                }
            }
        }

        // Phase 3: General conflict-POR `k >= 2` BFS over remaining budget
        for seed in suspended_seeds {
            general_queue.push_back(seed);
        }
        let mut expanded_por: BTreeSet<ProdKey> = BTreeSet::new();
        while let Some(cur_key) = general_queue.pop_front() {
            if !expanded_por.insert(cur_key.clone()) {
                continue;
            }
            if visited.len() >= cfg.max_states {
                truncated = true;
                break;
            }
            let u_idx = state_index[&cur_key];
            let (ref state, ref cur_prefix) = cur_key;
            if state.is_idle() {
                idle_first_state
                    .entry(state.fields.clone())
                    .or_insert_with(|| state.clone());
            } else {
                for frame in &state.active_frames {
                    reachable_checkpoints.insert(frame.checkpoint.clone());
                }
            }
            let prev_torn_down = is_torn_down_state(&state.fields);
            let prev_non_ghost = project_non_ghost(&state.fields, &non_ghost_fields);
            let transitions = next_transitions_with_por(ir, state, &conc_cfg, &footprints)?;
            for (event, _outcome_tag, next_state) in transitions {
                if is_transition_pruned_by_predicate(state, &event, &cfg.cegar_refinements) {
                    continue;
                }
                let Some(next_prefix) = step_cegar_prefix(
                    cur_prefix,
                    &event,
                    state,
                    &next_state,
                    &init,
                    &cfg.cegar_refinements,
                ) else {
                    continue;
                };
                edges_explored += 1;
                record_idle_flow_bookkeeping(
                    state,
                    &event,
                    &next_state,
                    &mut called_flows,
                    &mut idle_incoming,
                    &mut idle_outgoing,
                    &mut idle_has_progress,
                );
                check_transition_violations(
                    ir,
                    &cur_key,
                    &event,
                    &next_state,
                    prev_torn_down,
                    &prev_non_ghost,
                    &non_ghost_fields,
                    &prod_parents,
                    &mut seen_violations,
                    &mut violations,
                )?;
                let next_key: ProdKey = (next_state.clone(), next_prefix);
                let v_idx_opt = if let Some(&existing) = state_index.get(&next_key) {
                    Some(existing)
                } else if visited.len() < cfg.max_states {
                    let new_idx = indexed_states.len();
                    visited.insert(next_key.clone());
                    parents
                        .entry(next_state.clone())
                        .or_insert_with(|| (Some(state.clone()), event.clone()));
                    prod_parents.insert(next_key.clone(), (Some(cur_key.clone()), event.clone()));
                    state_index.insert(next_key.clone(), new_idx);
                    indexed_states.push(next_state);
                    indexed_keys.push(next_key.clone());
                    adj.push(Vec::new());
                    general_queue.push_back(next_key);
                    Some(new_idx)
                } else {
                    truncated = true;
                    None
                };
                if let Some(v_idx) = v_idx_opt {
                    adj[u_idx].push((event, v_idx));
                }
            }
        }
    }

    // Group reachable idle states by their projected non-ghost field map
    let mut distinct_non_ghost: BTreeMap<BTreeMap<String, Value>, Vec<&MachineState>> =
        BTreeMap::new();
    for st in idle_first_state.values() {
        let proj = project_non_ghost(&st.fields, &non_ghost_fields);
        distinct_non_ghost.entry(proj).or_default().push(st);
    }

    let cartesian_states = compute_cartesian_states(ir, &non_ghost_fields, cfg.max_u64_bound);
    let reachable_idle_states = distinct_non_ghost.len();
    let ghost_state_ratio = if cartesian_states > 0 {
        let reachable_u128 = (reachable_idle_states as u128).min(cartesian_states);
        ((cartesian_states - reachable_u128) as f64) / (cartesian_states as f64)
    } else {
        0.0
    };

    // Track which `bool` fields ever transition `true -> false` along any explored edge.
    // A `*_nonempty` collection-occupancy abstraction with ZERO `true -> false` edges in the
    // entire explored graph (e.g., per-item `pop()`/`poll_next()` without bulk `.clear()`) is
    // purely monotonic; its supremum `(true, ...)` is an extraction boundary rather than a deadlock.
    let mut cleared_bool_fields: BTreeSet<String> = BTreeSet::new();
    for (u_idx, edges) in adj.iter().enumerate() {
        let u_fields = &indexed_states[u_idx].fields;
        for (_, v_idx) in edges {
            let v_fields = &indexed_states[*v_idx].fields;
            for (k, u_val) in u_fields {
                if matches!(u_val, Value::Bool(true))
                    && matches!(v_fields.get(k), Some(Value::Bool(false)))
                {
                    cleared_bool_fields.insert(k.clone());
                }
            }
        }
    }

    // Build discovered implicit state inventory & detect deadlocks
    let init_proj = project_non_ghost(&init.fields, &non_ghost_fields);
    let has_torn_down_field = ir.fields.iter().any(|f| f.name == "torn_down");
    let mut discovered_states = Vec::new();
    for (idx, (proj, representatives)) in distinct_non_ghost.iter().enumerate() {
        // Choose shortest-trace representative among states with identical non-ghost projection
        let mut best_trace = reconstruct_trace(&parents, representatives[0]);
        for rep in representatives.iter().skip(1) {
            let tr = reconstruct_trace(&parents, rep);
            if tr.len() < best_trace.len() {
                best_trace = tr;
            }
        }

        let is_init = *proj == init_proj;
        let all_torn = representatives.iter().all(|r| is_torn_down_state(&r.fields));
        let any_torn = representatives.iter().any(|r| is_torn_down_state(&r.fields));
        let has_progress = representatives
            .iter()
            .any(|r| idle_has_progress.contains(&r.fields));
        let fault_only = best_trace
            .iter()
            .any(|s| s.event.contains("-> Rejected") || s.event.contains("-> Ambiguous"));
        let has_active_bool_resource = proj.iter().any(|(k, v)| {
            matches!(v, Value::Bool(true))
                && (k.starts_with("has_")
                    || (k.ends_with("_nonempty") && cleared_bool_fields.contains(k)))
        });
        let mut incoming = BTreeSet::new();
        let mut outgoing = BTreeSet::new();
        for rep in representatives {
            if let Some(inc) = idle_incoming.get(&rep.fields) {
                incoming.extend(inc.iter().cloned());
            }
            if let Some(out) = idle_outgoing.get(&rep.fields) {
                outgoing.extend(out.iter().cloned());
            }
        }

        // Pure structural terminal vs deadlock classification (zero identifier wordlists):
        // - `torn_down == true` / `dropped == true` is an explicit teardown terminal state;
        // - A 1-field monotonic/self-loop projection without teardown or fault edge
        //   (`non_ghost_fields.len() == 1`, where flows CAN fire from Init) is treated as a
        //   partial extraction boundary rather than a spurious deadlock;
        // - Otherwise, a state with zero progress is a deadlock if:
        //   (a) the module has a `torn_down` lifecycle that was never reached, OR
        //   (b) it was only reached via a fault/cancel edge, OR
        //   (c) it still holds an active resource (`has_*` / `*_nonempty`) in a multi-field FSM, OR
        //   (d) it is the initial state and either NO flow can fire (`outgoing.is_empty()`) or
        //       it is a multi-field FSM where no flow can ever change state from Init.
        let init_cannot_fire = is_init && outgoing.is_empty();
        let is_deadlock = !any_torn
            && !has_progress
            && !ir.flows.is_empty()
            && (has_torn_down_field
                || fault_only
                || (has_active_bool_resource && non_ghost_fields.len() >= 2)
                || init_cannot_fire
                || (is_init && non_ghost_fields.len() >= 2));
        let is_terminal = !is_init && (all_torn || (!has_progress && !is_deadlock));

        let fields_fmt: BTreeMap<String, String> = proj
            .iter()
            .map(|(k, v)| (k.clone(), format!("{v}")))
            .collect();
        let summary = fields_fmt
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect::<Vec<_>>()
            .join(", ");

        if is_deadlock && seen_violations.insert(format!("DEADLOCK_S{idx}")) {
            let conf = classify_trace_confidence(ir, &best_trace);
            violations.push(GraphLintViolation {
                kind: GraphLintKind::Deadlock,
                id: format!("DEADLOCK_S{idx}"),
                confidence: conf,
                message: format!(
                    "Reachable non-terminal state S{idx} ({summary}) has zero state-changing outgoing transitions (permanently bricked)."
                ),
                fix_hint: "Add a recovery/reset/teardown transition reachable from this state or prevent entering it."
                    .to_string(),
                trace: best_trace.clone(),
            });
        }

        discovered_states.push(DiscoveredImplicitState {
            id: idx,
            fields: fields_fmt,
            summary,
            is_init,
            is_terminal,
            is_deadlock,
            fault_only,
            incoming_flows: incoming,
            outgoing_flows: outgoing,
            shortest_trace: best_trace,
        });
    }

    // 3b. Native Tarjan SCC multi-state `LIVELOCK_TRAP` + declared `eventually` Liveness check
    let mut proven_liveness: Vec<ProvenLivenessProperty> = Vec::new();
    if !truncated && !indexed_states.is_empty() {
        let terminal_projs: BTreeSet<BTreeMap<String, Value>> = distinct_non_ghost
            .keys()
            .zip(discovered_states.iter())
            .filter(|(_, ds)| ds.is_terminal)
            .map(|(proj, _)| proj.clone())
            .collect();
        let fault_only_projs: BTreeSet<BTreeMap<String, Value>> = distinct_non_ghost
            .keys()
            .zip(discovered_states.iter())
            .filter(|(_, ds)| ds.fault_only)
            .map(|(proj, _)| proj.clone())
            .collect();
        let is_safe_anchor: Vec<bool> = indexed_states
            .iter()
            .enumerate()
            .map(|(i, st)| {
                if i == 0 || is_torn_down_state(&st.fields) {
                    return true;
                }
                let proj = project_non_ghost(&st.fields, &non_ghost_fields);
                proj == init_proj || terminal_projs.contains(&proj)
            })
            .collect();
        let traps = crate::liveness::find_non_terminal_livelock_sccs(
            indexed_states.len(),
            &adj,
            &is_safe_anchor,
        );
        let mut emitted_traps = 0usize;
        for (comp, cycle_edges) in traps {
            // Pure structural precision gate (zero identifier wordlists):
            // 1. `0` idle states in SCC => pure in-flight infinite checkpoint spin (always genuine).
            // 2. `1` idle state in SCC => steady-state server handling async calls (`S -> @io -> S`)
            //    is ONLY a livelock trap if fault-induced (cannot recover from fault).
            // 3. `>= 2` distinct idle states => genuine multi-state trap when the FSM has a
            //    teardown/terminal lifecycle OR every idle state in the SCC is fault-induced.
            let idle_projs_in_scc: BTreeSet<BTreeMap<String, Value>> = comp
                .iter()
                .filter(|&&u| indexed_states[u].is_idle())
                .map(|&u| project_non_ghost(&indexed_states[u].fields, &non_ghost_fields))
                .collect();
            let all_idle_fault_only = !idle_projs_in_scc.is_empty()
                && idle_projs_in_scc
                    .iter()
                    .all(|p| fault_only_projs.contains(p));
            let is_genuine_livelock = if idle_projs_in_scc.is_empty() {
                true
            } else if idle_projs_in_scc.len() == 1 {
                all_idle_fault_only
            } else {
                has_torn_down_field || !terminal_projs.is_empty() || all_idle_fault_only
            };
            if !is_genuine_livelock {
                continue;
            }
            emitted_traps += 1;
            let id = format!("LIVELOCK_TRAP_{emitted_traps}");
            if seen_violations.insert(id.clone()) {
                let entry = comp[0];
                let mut trace = reconstruct_trace(&parents, &indexed_states[entry]);
                for (ev, dst) in cycle_edges {
                    trace.push(TraceStep {
                        event: format!("[CYCLE] {ev}"),
                        state_summary: indexed_states[dst].format_summary(),
                    });
                }
                let conf = classify_trace_confidence(ir, &trace);
                violations.push(GraphLintViolation {
                    kind: GraphLintKind::LivelockTrap,
                    id,
                    confidence: conf,
                    message: format!(
                        "Inescapable {}-state non-terminal livelock SCC trap discovered (zero escape path to Init or Terminal).",
                        comp.len()
                    ),
                    fix_hint: "Add a bounded retry/escape transition or teardown path exiting this oscillating state cycle."
                        .to_string(),
                    trace,
                });
            }
        }
    }

    // 3b-liveness. Exact Streett SF Liveness (`eventually` / `LIVE_CANCEL_RECOVERY_*`):
    // Evaluates on the complete, unpruned Phase-1 sequential graph whenever `!seq_truncated`
    // so `k >= 2` conflict-POR pruning or budget truncation never drops or falsifies liveness!
    if !seq_truncated && seq_states_len > 0 {
        let live_states = &indexed_states[..seq_states_len];
        let live_adj: &[Vec<(String, usize)>] = if !seq_adj.is_empty() {
            &seq_adj
        } else {
            &adj
        };

        if !ir.liveness.is_empty() {
            let (liveness_violations, liveness_proven) =
                crate::liveness::evaluate_all_liveness_properties(
                    ir,
                    live_states,
                    live_adj,
                    &parents,
                    FairnessMode::Strong,
                )?;
            for lv in liveness_violations {
                if seen_violations.insert(lv.property_id.clone()) {
                    let mut trace = lv.stem;
                    for step in lv.cycle {
                        trace.push(TraceStep {
                            event: format!("[CYCLE] {}", step.event),
                            state_summary: step.state_summary,
                        });
                    }
                    let conf = classify_trace_confidence(ir, &trace);
                    violations.push(GraphLintViolation {
                        kind: GraphLintKind::LivenessViolation,
                        id: lv.property_id,
                        confidence: conf,
                        message: format!("[{}] {}", lv.kind, lv.business_description),
                        fix_hint: "Ensure every reachable state after the trigger has a fair path reaching the declared `eventually` goal."
                            .to_string(),
                        trace,
                    });
                }
            }
            for p in liveness_proven {
                let is_cancel_recovery = p.property_id.starts_with("LIVE_CANCEL_RECOVERY_");
                proven_liveness.push(ProvenLivenessProperty {
                    id: p.property_id,
                    description: p.business_description,
                    fairness: p.fairness,
                    trigger_witnessed_states: p.trigger_witnessed_states,
                    is_cancel_recovery,
                });
            }
        }

        // Enrich any `INV_CANCEL_SAFE_*` violation with exact Streett SF recovery classification:
        // distinguishes PERMANENT BRICK (no fair recovery path clears the field) from transient stale flags.
        for v in &mut violations {
            let suffix = v
                .id
                .strip_prefix("CONCURRENT_INV_CANCEL_SAFE_")
                .or_else(|| v.id.strip_prefix("INV_CANCEL_SAFE_"));
            if let Some(field_upper) = suffix
                && let Some(sf) = ir
                    .fields
                    .iter()
                    .find(|f| f.name.eq_ignore_ascii_case(field_upper))
            {
                let recovers = crate::liveness::field_has_sf_cancel_recovery(
                    live_states,
                    live_adj,
                    &sf.name,
                );
                if !recovers {
                    v.message.push_str(&format!(
                        " [PERMANENT BRICK: SF cancel-recovery liveness also fails — no fair path clears `{}` after cancel]",
                        sf.name
                    ));
                } else {
                    v.message.push_str(
                        " [transient stale flag at idle; fair retry path exists]",
                    );
                }
            }
        }
    }

    // 3c. Purely semantic Happy-Path Self-Consistency Oracle (`FAULT_BROKEN_INVARIANT`):
    // Runs whenever sequential exploration did not truncate (`!seq_truncated`) so `k >= 2`
    // concurrent POR budget truncation never suppresses sequential or concurrent silent tears.
    if !seq_truncated && !indexed_states.is_empty() {
        let sf_recovered_fields: BTreeSet<String> = proven_liveness
            .iter()
            .filter(|p| p.is_cancel_recovery)
            .filter_map(|p| p.id.strip_prefix("LIVE_CANCEL_RECOVERY_"))
            .map(|s| s.to_ascii_lowercase())
            .collect();
        let fb_cfg = crate::invariant_gap::InvariantGapConfig {
            max_states: cfg.max_states,
            max_u64_bound: cfg.max_u64_bound,
            max_concurrent_frames: cfg.max_concurrent_frames,
            max_candidates: 8,
            check_mutation_score: false,
            min_mutation_score_pct: 80,
        };
        if let Ok(fb_findings) =
            crate::invariant_gap::mine_fault_broken_invariants(ir, &fb_cfg, &sf_recovered_fields)
        {
            for fb in fb_findings {
                let id = if fb.is_concurrent_tear {
                    format!("CONCURRENT_FAULT_BROKEN({})", fb.expr)
                } else {
                    format!("FAULT_BROKEN({})", fb.expr)
                };
                if seen_violations.insert(id.clone()) {
                    let conf = classify_trace_confidence(ir, &fb.violating_trace);
                    let mut msg = format!(
                        "Happy-path invariant `{}` holds across 100% of {} normal-completion idle states, but is SILENTLY TORN on {} path via `{}`.",
                        fb.expr,
                        fb.happy_states,
                        if fb.is_concurrent_tear {
                            "concurrent"
                        } else {
                            "fault/error/cancel"
                        },
                        fb.trigger_event
                    );
                    if !fb.co_broken_exprs.is_empty() {
                        let shown: Vec<&str> = fb
                            .co_broken_exprs
                            .iter()
                            .take(3)
                            .map(|s| s.as_str())
                            .collect();
                        msg.push_str(&format!(
                            " (co-broken on same torn state: {})",
                            shown.join("; ")
                        ));
                    }
                    violations.push(GraphLintViolation {
                        kind: GraphLintKind::FaultBrokenInvariant,
                        id,
                        confidence: conf,
                        message: msg,
                        fix_hint: format!(
                            "Roll back partial state or transition into an explicit error state on the fault/error/cancel path, or lock `{}` with `@ilvm-invariant`.",
                            fb.expr
                        ),
                        trace: fb.violating_trace,
                    });
                }
            }
        }
    }

    // 4. Discover mutually exclusive boolean flag cliques (direct enum folding advice)
    let bool_field_names: Vec<String> = non_ghost_fields
        .iter()
        .filter(|f| matches!(f.ty, TypeExpr::Bool))
        .map(|f| f.name.clone())
        .collect();
    let mutually_exclusive_groups =
        find_mutually_exclusive_flag_groups(&bool_field_names, &distinct_non_ghost);

    // 5. Discover observed implication invariants (a => b across all reachable idle states)
    let implied_invariants = find_implied_invariants(&bool_field_names, &distinct_non_ghost);

    // 6. State-Space Complexity first-class lints
    // Only flag God-FSM `STATE_SPACE_EXPLOSION` when sequential exploration itself truncated
    // OR the number of distinct reachable Idle states exceeds budget (never solely because
    // `--concurrency >= 2` paired checkpoints on a compact idle-state class).
    if seq_truncated || reachable_idle_states > cfg.max_reachable_states {
        let mut msg = format!(
            "Reachable state space ({reachable_idle_states}{} idle states; {visited_len} total frames explored) exceeds budget of {} — God FSM detected.",
            if truncated { "+" } else { "" },
            cfg.max_reachable_states,
            visited_len = visited.len()
        );
        if !mutually_exclusive_groups.is_empty() {
            let groups: Vec<String> = mutually_exclusive_groups
                .iter()
                .map(|g| format!("{{{}}}", g.join(", ")))
                .collect();
            msg.push_str(&format!(
                " Mutually exclusive flag groups eligible for enum folding: {}.",
                groups.join(", ")
            ));
        }
        violations.push(GraphLintViolation {
            kind: GraphLintKind::StateSpaceExplosion,
            id: "STATE_SPACE_EXPLOSION".to_string(),
            confidence: TraceConfidence::Exact,
            message: msg,
            fix_hint: "Split orthogonal responsibilities into separate sub-FSMs and collapse mutually exclusive flags into explicit enums."
                .to_string(),
            trace: Vec::new(),
        });
    }

    if cartesian_states >= 16 && ghost_state_ratio >= cfg.max_ghost_ratio {
        let pct = ghost_state_ratio * 100.0;
        let mut hint = "Collapse mutually exclusive `bool`/`Option` flags into a single explicit `enum` so illegal states are unrepresentable.".to_string();
        if !mutually_exclusive_groups.is_empty() {
            let groups: Vec<String> = mutually_exclusive_groups
                .iter()
                .map(|g| format!("{{{}}}", g.join(", ")))
                .collect();
            hint = format!(
                "Collapse mutually exclusive flag group(s) {} into an explicit `enum` to eliminate ghost states.",
                groups.join(", ")
            );
        }
        violations.push(GraphLintViolation {
            kind: GraphLintKind::GhostStateRatio,
            id: "GHOST_STATE_RATIO".to_string(),
            confidence: TraceConfidence::Exact,
            message: format!(
                "Cartesian state space is {cartesian_states} but only {reachable_idle_states} idle states are reachable ({pct:.1}% illegal ghost states)."
            ),
            fix_hint: hint,
            trace: Vec::new(),
        });
    }

    // 7. Unreachable flows & checkpoints
    let mut unreachable_flows = Vec::new();
    for flow in &ir.flows {
        if !called_flows.contains(&flow.name) {
            unreachable_flows.push(flow.name.clone());
            violations.push(GraphLintViolation {
                kind: GraphLintKind::UnreachableFlow,
                id: format!("UNREACHABLE_FLOW_{}", flow.name),
                confidence: TraceConfidence::Exact,
                message: format!(
                    "Method/flow `{}()` is never enabled in any reachable state (dead guard or missing predecessor transition).",
                    flow.name
                ),
                fix_hint: "Check entry guards on this method; they may contradict all reachable states."
                    .to_string(),
                trace: Vec::new(),
            });
        }
    }

    let mut unreachable_checkpoints = Vec::new();
    for flow in &ir.flows {
        for cp in &flow.checkpoints {
            if !reachable_checkpoints.contains(&cp.label) {
                unreachable_checkpoints.push(cp.label.clone());
            }
        }
    }

    Ok(StateGraphAnalysis {
        module_name: ir.name.clone(),
        state_name: ir.state_name.clone(),
        version: ir.version,
        cartesian_states,
        reachable_idle_states,
        states_explored: visited.len(),
        edges_explored,
        truncated,
        ghost_state_ratio,
        discovered_states,
        mutually_exclusive_groups,
        implied_invariants,
        unreachable_flows,
        unreachable_checkpoints,
        proven_liveness,
        violations,
    })
}

/// Compare an existing checked-in `.ilvm` contract against a freshly extracted `.ilvm`
/// from production source code (Zero-TLA+ Code ⇄ `.ilvm` sync drift gate).
pub fn compare_contract_sync(expected: &IrModule, actual: &IrModule) -> Vec<String> {
    let mut drifts = Vec::new();

    // 1. State field schema diff (non-ghost fields)
    let exp_fields: BTreeMap<&str, &TypeExpr> = expected
        .fields
        .iter()
        .filter(|f| !f.ghost)
        .map(|f| (f.name.as_str(), &f.ty))
        .collect();
    let act_fields: BTreeMap<&str, &TypeExpr> = actual
        .fields
        .iter()
        .filter(|f| !f.ghost)
        .map(|f| (f.name.as_str(), &f.ty))
        .collect();

    for (name, ty) in &exp_fields {
        match act_fields.get(name) {
            None => drifts.push(format!(
                "removed state field `{name}: {ty}` from code (still present in contract)"
            )),
            Some(act_ty) if act_ty != ty => drifts.push(format!(
                "state field `{name}` changed type from `{ty}` to `{act_ty}`"
            )),
            _ => {}
        }
    }
    for (name, ty) in &act_fields {
        if !exp_fields.contains_key(name) {
            drifts.push(format!(
                "new state field `{name}: {ty}` in code missing from contract"
            ));
        }
    }

    // 2. Enum variant diff
    for (ename, evars) in &expected.enums {
        match actual.enums.get(ename) {
            None => drifts.push(format!("removed enum `{ename}` from code")),
            Some(avars) if avars != evars => drifts.push(format!(
                "enum `{ename}` variants drifted: contract={evars:?} vs code={avars:?}"
            )),
            _ => {}
        }
    }
    for ename in actual.enums.keys() {
        if !expected.enums.contains_key(ename) {
            drifts.push(format!("new enum `{ename}` in code missing from contract"));
        }
    }

    // 3. Flow & checkpoint surface diff
    let exp_flows: BTreeMap<&str, Vec<&str>> = expected
        .flows
        .iter()
        .map(|f| {
            (
                f.name.as_str(),
                f.checkpoints.iter().map(|c| c.label.as_str()).collect(),
            )
        })
        .collect();
    let act_flows: BTreeMap<&str, Vec<&str>> = actual
        .flows
        .iter()
        .map(|f| {
            (
                f.name.as_str(),
                f.checkpoints.iter().map(|c| c.label.as_str()).collect(),
            )
        })
        .collect();

    for (fname, ecps) in &exp_flows {
        match act_flows.get(fname) {
            None => drifts.push(format!("removed flow `{fname}()` from code")),
            Some(acps) if acps.len() != ecps.len() => drifts.push(format!(
                "flow `{fname}()` I/O checkpoints changed count: contract={} vs code={}",
                ecps.len(),
                acps.len()
            )),
            _ => {}
        }
    }
    for fname in act_flows.keys() {
        if !exp_flows.contains_key(fname) {
            drifts.push(format!("new flow `{fname}()` in code missing from contract"));
        }
    }

    // 4. Behavioral reachable state set diff (projected non-ghost fields)
    let cfg = GraphLintConfig::default();
    if let (Ok(exp_g), Ok(act_g)) = (
        analyze_state_graph(expected, &cfg),
        analyze_state_graph(actual, &cfg),
    ) {
        let exp_set: BTreeSet<String> = exp_g
            .discovered_states
            .iter()
            .map(|s| s.summary.clone())
            .collect();
        let act_set: BTreeSet<String> = act_g
            .discovered_states
            .iter()
            .map(|s| s.summary.clone())
            .collect();
        for added in act_set.difference(&exp_set) {
            drifts.push(format!(
                "new reachable implicit state in code not in contract: ({added})"
            ));
        }
        for removed in exp_set.difference(&act_set) {
            drifts.push(format!(
                "previously reachable state disappeared from code: ({removed})"
            ));
        }
    }

    drifts
}

pub fn format_graph_analysis_json(a: &StateGraphAnalysis) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!("  \"module\": \"{}\",\n", json_esc(&a.module_name)));
    out.push_str(&format!("  \"state_name\": \"{}\",\n", json_esc(&a.state_name)));
    out.push_str(&format!("  \"version\": {},\n", a.version));
    out.push_str(&format!("  \"cartesian_states\": {},\n", a.cartesian_states));
    out.push_str(&format!(
        "  \"reachable_idle_states\": {},\n",
        a.reachable_idle_states
    ));
    out.push_str(&format!("  \"states_explored\": {},\n", a.states_explored));
    out.push_str(&format!("  \"edges_explored\": {},\n", a.edges_explored));
    out.push_str(&format!("  \"truncated\": {},\n", a.truncated));
    out.push_str(&format!(
        "  \"ghost_state_ratio\": {:.4},\n",
        a.ghost_state_ratio
    ));

    out.push_str("  \"mutually_exclusive_groups\": [");
    for (i, grp) in a.mutually_exclusive_groups.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let items: Vec<String> = grp.iter().map(|s| format!("\"{}\"", json_esc(s))).collect();
        out.push_str(&format!("[{}]", items.join(", ")));
    }
    out.push_str("],\n");

    out.push_str("  \"implied_invariants\": [");
    for (i, (lhs, rhs)) in a.implied_invariants.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!(
            "\"{} => {}\"",
            json_esc(lhs),
            json_esc(rhs)
        ));
    }
    out.push_str("],\n");

    out.push_str("  \"discovered_states\": [\n");
    for (i, st) in a.discovered_states.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"id\": \"S{}\", \"summary\": \"{}\", \"is_init\": {}, \"is_terminal\": {}, \"is_deadlock\": {}, \"fault_only\": {}}}{}\n",
            st.id,
            json_esc(&st.summary),
            st.is_init,
            st.is_terminal,
            st.is_deadlock,
            st.fault_only,
            if i + 1 < a.discovered_states.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    out.push_str("  \"proven_liveness\": [");
    for (i, p) in a.proven_liveness.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!(
            "{{\"id\": \"{}\", \"fairness\": \"{}\", \"cancel_recovery\": {}, \"witnessed_states\": {}, \"description\": \"{}\"}}",
            json_esc(&p.id),
            p.fairness.as_str(),
            p.is_cancel_recovery,
            p.trigger_witnessed_states,
            json_esc(&p.description)
        ));
    }
    out.push_str("],\n");

    out.push_str("  \"violations\": [\n");
    for (i, v) in a.violations.iter().enumerate() {
        out.push_str("    {\n");
        out.push_str(&format!("      \"kind\": \"{}\",\n", v.kind.as_str()));
        out.push_str(&format!("      \"id\": \"{}\",\n", json_esc(&v.id)));
        out.push_str(&format!(
            "      \"confidence\": \"{}\",\n",
            v.confidence.as_str()
        ));
        out.push_str(&format!(
            "      \"message\": \"{}\",\n",
            json_esc(&v.message)
        ));
        out.push_str(&format!(
            "      \"fix_hint\": \"{}\",\n",
            json_esc(&v.fix_hint)
        ));
        out.push_str("      \"trace\": [");
        for (j, step) in v.trace.iter().enumerate() {
            if j > 0 {
                out.push_str(", ");
            }
            out.push_str(&format!(
                "{{\"step\": {j}, \"event\": \"{}\", \"state\": \"{}\"}}",
                json_esc(&step.event),
                json_esc(&step.state_summary)
            ));
        }
        out.push_str("]\n");
        out.push_str(&format!(
            "    }}{}\n",
            if i + 1 < a.violations.len() { "," } else { "" }
        ));
    }
    out.push_str("  ]\n");
    out.push_str("}\n");
    out
}

fn record_idle_flow_bookkeeping(
    state: &MachineState,
    event: &str,
    next_state: &MachineState,
    called_flows: &mut BTreeSet<String>,
    idle_incoming: &mut BTreeMap<BTreeMap<String, Value>, BTreeSet<String>>,
    idle_outgoing: &mut BTreeMap<BTreeMap<String, Value>, BTreeSet<String>>,
    idle_has_progress: &mut BTreeSet<BTreeMap<String, Value>>,
) {
    if let Some(flow_name) = parse_called_flow_name(event) {
        called_flows.insert(flow_name.clone());
        if state.is_idle() {
            idle_outgoing
                .entry(state.fields.clone())
                .or_default()
                .insert(flow_name.clone());
            if !next_state.is_idle() || next_state.fields != state.fields {
                idle_has_progress.insert(state.fields.clone());
            }
            if next_state.is_idle() {
                idle_incoming
                    .entry(next_state.fields.clone())
                    .or_default()
                    .insert(flow_name);
            }
        }
    } else if let Some(frame) = state.primary_frame()
        && next_state.is_idle()
    {
        idle_incoming
            .entry(next_state.fields.clone())
            .or_default()
            .insert(frame.flow.clone());
    }
}

#[allow(clippy::too_many_arguments)]
fn check_transition_violations(
    ir: &IrModule,
    cur_key: &ProdKey,
    event: &str,
    next_state: &MachineState,
    prev_torn_down: bool,
    prev_non_ghost: &BTreeMap<String, Value>,
    non_ghost_fields: &[&crate::ast::StateField],
    prod_parents: &BTreeMap<ProdKey, (Option<ProdKey>, String)>,
    seen_violations: &mut BTreeSet<String>,
    violations: &mut Vec<GraphLintViolation>,
) -> Result<(), Diagnostic> {
    let state = &cur_key.0;
    // 1. Monotonicity check
    if let Some(mono_msg) = check_monotonicity(ir, state, next_state)
        && seen_violations.insert("CALM_MONOTONIC".to_string())
    {
        let mut trace = reconstruct_prod_trace(prod_parents, cur_key);
        trace.push(TraceStep {
            event: event.to_string(),
            state_summary: next_state.format_summary(),
        });
        let conf = classify_trace_confidence(ir, &trace);
        violations.push(GraphLintViolation {
            kind: GraphLintKind::InvariantViolation,
            id: "CALM_MONOTONIC".to_string(),
            confidence: conf,
            message: mono_msg,
            fix_hint: "Ensure monotonic counters/epochs never decrease.".to_string(),
            trace,
        });
    }

    // 2. Declared invariants (evaluate all so one skipped in-flight class contract never masks another):
    // - Skip `INV_TEARDOWN_CLEAN` on sequential post-teardown resurrections (reported as `TERMINAL_RESURRECTION`),
    //   EXCEPT when a concurrent suspended task wakes up after teardown and leaks a resource!
    // - Code-first class invariants (`INV_CANCEL_SAFE_*`, `INV_USER_*`, `@ilvm-invariant`, `--invariant`,
    //   mined assertions) are observable Idle-boundary contracts: they must hold on every Idle state
    //   (method entry, normal return, error return, cancel exit, and concurrent race completion), not
    //   mid-transaction before a guarded `try/except/finally` rollback executes.
    let empty_locals = BTreeMap::new();
    for inv in &ir.invariants {
        let holds = eval_expr(
            &inv.expr,
            ir,
            &next_state.fields,
            &empty_locals,
            Some(&TypeExpr::Bool),
        )? == Value::Bool(true);
        if holds {
            continue;
        }
        let inv_id = &inv.id;
        let desc = &inv.description;
        let is_seq_post_teardown_resurrection =
            inv_id == "INV_TEARDOWN_CLEAN" && prev_torn_down && state.is_idle();
        let is_idle_boundary_contract = inv_id.starts_with("INV_CANCEL_SAFE_")
            || inv_id.starts_with("INV_SYNC_LOCK_BALANCED")
            || inv_id.starts_with("INV_USER_")
            || desc.starts_with("User @ilvm-invariant")
            || desc.starts_with("CLI --invariant")
            || desc.starts_with("Mined source assertion");
        let is_inflight_class_contract = is_idle_boundary_contract && !next_state.is_idle();
        if !is_seq_post_teardown_resurrection && !is_inflight_class_contract {
            let mut trace = reconstruct_prod_trace(prod_parents, cur_key);
            trace.push(TraceStep {
                event: event.to_string(),
                state_summary: next_state.format_summary(),
            });
            let is_concurrent_trace = trace
                .iter()
                .any(|s| s.event.starts_with("concurrent call "));
            // Distinct concurrent race only when either:
            // (a) a parked `@checkpoint` resumes after a concurrent interleaving (`event.starts_with('@')`), OR
            // (b) a concurrent teardown executes mid-flight while another frame is parked (`!prev_torn_down`).
            let is_genuine_concurrent_race = is_concurrent_trace
                && (event.starts_with('@')
                    || (!prev_torn_down
                        && event.starts_with("concurrent call ")
                        && is_teardown_flow_event(event)));
            let emit_id = if !seen_violations.contains(inv_id) {
                Some(inv_id.clone())
            } else if is_genuine_concurrent_race {
                let cid = format!("CONCURRENT_{inv_id}");
                if !seen_violations.contains(&cid) {
                    Some(cid)
                } else {
                    None
                }
            } else {
                None
            };
            if let Some(final_id) = emit_id {
                seen_violations.insert(final_id.clone());
                let conf = classify_trace_confidence(ir, &trace);
                let msg = if final_id.starts_with("CONCURRENT_") {
                    format!("Concurrent async interleaving violates `{inv_id}`: {desc}")
                } else {
                    desc.clone()
                };
                violations.push(GraphLintViolation {
                    kind: GraphLintKind::InvariantViolation,
                    id: final_id,
                    confidence: conf,
                    message: msg,
                    fix_hint:
                        "Guard state mutation or perform cleanup across error/cancel/post-await paths."
                            .to_string(),
                    trace,
                });
            }
        }
    }

    // 3. Terminal-state resurrection check (catches BOTH sequential zombie calls AND
    //    distinct post-`.await` concurrent suspended tasks waking up after `close()` finished!).
    if prev_torn_down
        && !is_teardown_flow_event(event)
        && project_non_ghost(&next_state.fields, non_ghost_fields) != *prev_non_ghost
    {
        let mut trace = reconstruct_prod_trace(prod_parents, cur_key);
        trace.push(TraceStep {
            event: event.to_string(),
            state_summary: next_state.format_summary(),
        });
        let is_concurrent_trace = trace
            .iter()
            .any(|s| s.event.starts_with("concurrent call "));
        // Distinct post-`.await` concurrent resurrection: a frame that was already past its entry
        // guard wakes up at `@checkpoint` AFTER a concurrent teardown and mutates state.
        let emit_id = if !seen_violations.contains("TERMINAL_RESURRECTION") {
            Some("TERMINAL_RESURRECTION".to_string())
        } else if is_concurrent_trace
            && event.starts_with('@')
            && !seen_violations.contains("CONCURRENT_TERMINAL_RESURRECTION")
        {
            Some("CONCURRENT_TERMINAL_RESURRECTION".to_string())
        } else {
            None
        };
        if let Some(final_id) = emit_id {
            seen_violations.insert(final_id.clone());
            let conf = classify_trace_confidence(ir, &trace);
            let msg = if final_id == "CONCURRENT_TERMINAL_RESURRECTION" {
                format!(
                    "Concurrent suspended task mutated state after teardown via `{event}` (post-await TOCTOU zombie resurrection)."
                )
            } else {
                format!(
                    "State mutated after teardown via `{event}` (zombie resurrection from terminal state)."
                )
            };
            violations.push(GraphLintViolation {
                kind: GraphLintKind::TerminalResurrection,
                id: final_id,
                confidence: conf,
                message: msg,
                fix_hint: "Add an explicit closed/terminal guard at method entry (and re-check after `.await`) before mutating state."
                    .to_string(),
                trace,
            });
        }
    }
    Ok(())
}

fn project_non_ghost(
    fields: &BTreeMap<String, Value>,
    non_ghost: &[&crate::ast::StateField],
) -> BTreeMap<String, Value> {
    let mut out = BTreeMap::new();
    for sf in non_ghost {
        if let Some(v) = fields.get(&sf.name) {
            out.insert(sf.name.clone(), v.clone());
        }
    }
    out
}

fn is_torn_down_state(fields: &BTreeMap<String, Value>) -> bool {
    matches!(fields.get("torn_down"), Some(Value::Bool(true)))
        || matches!(fields.get("dropped"), Some(Value::Bool(true)))
}

fn parse_called_flow_name(event: &str) -> Option<String> {
    let rest = event
        .strip_prefix("call ")
        .or_else(|| event.strip_prefix("concurrent call "))?;
    let (fname, _) = rest.split_once('(')?;
    Some(fname.to_string())
}

fn is_teardown_flow_event(event: &str) -> bool {
    let Some(name) = parse_called_flow_name(event) else {
        return false;
    };
    name == "drop" || name.starts_with("teardown_")
}

fn classify_trace_confidence(ir: &IrModule, trace: &[TraceStep]) -> TraceConfidence {
    for step in trace {
        if let Some(fname) = parse_called_flow_name(&step.event)
            && let Some(flow) = ir.flows.iter().find(|f| f.name == fname)
            && flow.params.iter().any(|p| p.name.starts_with("cond_"))
        {
            return TraceConfidence::Symbolic;
        }
    }
    TraceConfidence::Exact
}

fn compute_cartesian_states(
    ir: &IrModule,
    non_ghost: &[&crate::ast::StateField],
    max_u64: u64,
) -> u128 {
    let mut prod: u128 = 1;
    for sf in non_ghost {
        let dom: u128 = match &sf.ty {
            TypeExpr::Bool => 2,
            TypeExpr::U64 => (max_u64 as u128).saturating_add(1),
            TypeExpr::Named(ename) => ir
                .enums
                .get(ename)
                .map(|v| (v.len() as u128).max(1))
                .unwrap_or(1),
            TypeExpr::Option(inner) => match inner.as_ref() {
                TypeExpr::Bool => 3,
                TypeExpr::Named(ename) => ir
                    .enums
                    .get(ename)
                    .map(|v| (v.len() as u128).saturating_add(1))
                    .unwrap_or(2),
                _ => 2,
            },
            TypeExpr::Set(inner) => match inner.as_ref() {
                TypeExpr::Named(ename) => {
                    let n = ir.enums.get(ename).map(|v| v.len()).unwrap_or(1).min(30);
                    1u128 << n
                }
                _ => 2,
            },
            _ => 1,
        };
        prod = prod.saturating_mul(dom);
    }
    prod
}

fn find_mutually_exclusive_flag_groups(
    bool_fields: &[String],
    states: &BTreeMap<BTreeMap<String, Value>, Vec<&MachineState>>,
) -> Vec<Vec<String>> {
    // Only consider bool flags that actually take `true` in >= 1 reachable state
    let active: Vec<&String> = bool_fields
        .iter()
        .filter(|name| {
            states
                .keys()
                .any(|s| matches!(s.get(*name), Some(Value::Bool(true))))
        })
        .collect();
    if active.len() < 2 {
        return Vec::new();
    }

    // Build mutex adjacency: pair (a, b) is mutually exclusive if never both true in any reachable state
    let mut mutex_adj: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for i in 0..active.len() {
        for j in (i + 1)..active.len() {
            let both_true = states.keys().any(|s| {
                matches!(s.get(active[i]), Some(Value::Bool(true)))
                    && matches!(s.get(active[j]), Some(Value::Bool(true)))
            });
            if !both_true {
                mutex_adj.entry(i).or_default().insert(j);
                mutex_adj.entry(j).or_default().insert(i);
            }
        }
    }

    // Greedy deterministic maximal-clique extraction (keeps output compact & non-overlapping)
    let mut used: BTreeSet<usize> = BTreeSet::new();
    let mut groups: Vec<Vec<String>> = Vec::new();
    for start in 0..active.len() {
        if used.contains(&start) {
            continue;
        }
        let Some(nbrs) = mutex_adj.get(&start) else {
            continue;
        };
        let mut clique = vec![start];
        for &cand in nbrs {
            if used.contains(&cand) {
                continue;
            }
            let fits_all = clique
                .iter()
                .all(|m| mutex_adj.get(m).is_some_and(|set| set.contains(&cand)));
            if fits_all {
                clique.push(cand);
            }
        }
        if clique.len() >= 2 {
            for &idx in &clique {
                used.insert(idx);
            }
            let mut names: Vec<String> = clique.into_iter().map(|i| active[i].clone()).collect();
            names.sort();
            groups.push(names);
        }
    }
    groups
}

fn find_implied_invariants(
    bool_fields: &[String],
    states: &BTreeMap<BTreeMap<String, Value>, Vec<&MachineState>>,
) -> Vec<(String, String)> {
    let mut out = Vec::new();
    if states.len() < 2 {
        return out;
    }
    for a in bool_fields {
        let a_ever_true = states
            .keys()
            .any(|s| matches!(s.get(a), Some(Value::Bool(true))));
        if !a_ever_true {
            continue;
        }
        for b in bool_fields {
            if a == b {
                continue;
            }
            let b_ever_false = states
                .keys()
                .any(|s| matches!(s.get(b), Some(Value::Bool(false))));
            if !b_ever_false {
                continue;
            }
            let implies = states.keys().all(|s| {
                !matches!(s.get(a), Some(Value::Bool(true)))
                    || matches!(s.get(b), Some(Value::Bool(true)))
            });
            if implies {
                out.push((a.clone(), b.clone()));
            }
        }
    }
    out
}
