//! Pure, zero-I/O state-graph semantic linter, implicit-state discoverer,
//! state-complexity analyzer (`STATE_SPACE_EXPLOSION` / `GHOST_STATE_RATIO`),
//! and Code-to-`.ilvm` contract sync drift detector.
//!
//! Runs natively on `FlowIR` via pure-Rust BFS — zero TLA+, zero TLC, zero JVM.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::ast::{Diagnostic, TypeExpr};
use crate::checker::{
    CheckConfig, MachineState, TraceStep, Value, build_initial_state, check_all_invariants,
    check_monotonicity, json_esc, next_transitions, reconstruct_trace,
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
    TerminalResurrection,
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
            Self::TerminalResurrection => "TERMINAL_RESURRECTION",
            Self::UnreachableFlow => "UNREACHABLE_FLOW",
            Self::UnreachableCheckpoint => "UNREACHABLE_CHECKPOINT",
            Self::ContractDrift => "CONTRACT_DRIFT",
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct GraphLintConfig {
    pub max_states: usize,
    pub max_u64_bound: u64,
    /// Maximum allowed distinct reachable `Idle` states before raising `STATE_SPACE_EXPLOSION`.
    pub max_reachable_states: usize,
    /// Minimum ghost-state ratio `(cartesian - reachable) / cartesian` (for `cartesian >= 16`)
    /// before raising `GHOST_STATE_RATIO`.
    pub max_ghost_ratio: f64,
}

impl Default for GraphLintConfig {
    fn default() -> Self {
        Self {
            max_states: 8_192,
            max_u64_bound: 4,
            max_reachable_states: 256,
            max_ghost_ratio: 0.90,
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
                    | GraphLintKind::TerminalResurrection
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
    let bfs_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
    };
    let init = build_initial_state(ir)?;

    let mut visited: BTreeSet<MachineState> = BTreeSet::new();
    let mut parents: BTreeMap<MachineState, (Option<MachineState>, String)> = BTreeMap::new();
    let mut queue: VecDeque<MachineState> = VecDeque::new();
    let mut reachable_checkpoints: BTreeSet<String> = BTreeSet::new();
    let mut called_flows: BTreeSet<String> = BTreeSet::new();
    let mut edges_explored = 0usize;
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

    visited.insert(init.clone());
    parents.insert(init.clone(), (None, "Init".to_string()));
    idle_first_state.insert(init.fields.clone(), init.clone());
    queue.push_back(init.clone());

    while let Some(state) = queue.pop_front() {
        if let Some(frame) = &state.active_frame {
            reachable_checkpoints.insert(frame.checkpoint.clone());
        } else {
            idle_first_state
                .entry(state.fields.clone())
                .or_insert_with(|| state.clone());
        }

        if visited.len() >= cfg.max_states {
            truncated = true;
            break;
        }

        let transitions = next_transitions(ir, &state, &bfs_cfg)?;
        let prev_torn_down = is_torn_down_state(&state.fields);
        let prev_non_ghost = project_non_ghost(&state.fields, &non_ghost_fields);

        for (event, _outcome_tag, next_state) in transitions {
            edges_explored += 1;

            if state.active_frame.is_none()
                && let Some(flow_name) = parse_called_flow_name(&event)
            {
                called_flows.insert(flow_name.clone());
                idle_outgoing
                    .entry(state.fields.clone())
                    .or_default()
                    .insert(flow_name.clone());
                if next_state.active_frame.is_some() || next_state.fields != state.fields {
                    idle_has_progress.insert(state.fields.clone());
                }
                if next_state.active_frame.is_none() {
                    idle_incoming
                        .entry(next_state.fields.clone())
                        .or_default()
                        .insert(flow_name);
                }
            } else if let Some(frame) = &state.active_frame
                && next_state.active_frame.is_none()
            {
                idle_incoming
                    .entry(next_state.fields.clone())
                    .or_default()
                    .insert(frame.flow.clone());
            }

            // 1. Monotonicity check
            if let Some(mono_msg) = check_monotonicity(ir, &state, &next_state)
                && seen_violations.insert("CALM_MONOTONIC".to_string())
            {
                let mut trace = reconstruct_trace(&parents, &state);
                trace.push(TraceStep {
                    event: event.clone(),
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

            // 2. Declared invariants:
            // - Skip `INV_TEARDOWN_CLEAN` on post-teardown resurrections (reported separately as `TERMINAL_RESURRECTION`).
            // - `INV_CANCEL_SAFE_*` checks that paired in-flight guards are clean at `Idle` (not while suspended at `@io_*`).
            if let Some((inv_id, desc)) = check_all_invariants(ir, &next_state)? {
                let is_post_teardown_resurrection =
                    inv_id == "INV_TEARDOWN_CLEAN" && prev_torn_down;
                let is_inflight_cancel_guard =
                    inv_id.starts_with("INV_CANCEL_SAFE_") && next_state.active_frame.is_some();
                if !is_post_teardown_resurrection
                    && !is_inflight_cancel_guard
                    && seen_violations.insert(inv_id.clone())
                {
                    let mut trace = reconstruct_trace(&parents, &state);
                    trace.push(TraceStep {
                        event: event.clone(),
                        state_summary: next_state.format_summary(),
                    });
                    let conf = classify_trace_confidence(ir, &trace);
                    violations.push(GraphLintViolation {
                        kind: GraphLintKind::InvariantViolation,
                        id: inv_id,
                        confidence: conf,
                        message: desc,
                        fix_hint:
                            "Guard state mutation or perform cleanup across error/cancel paths."
                                .to_string(),
                        trace,
                    });
                }
            }

            // 3. Terminal-state resurrection check: once `torn_down == true`, a non-ghost
            // resource/state field flipping from false -> true without clearing torn_down
            // (or mutating state while torn down) indicates zombie resurrection.
            if prev_torn_down
                && state.active_frame.is_none()
                && !is_teardown_flow_event(&event)
                && project_non_ghost(&next_state.fields, &non_ghost_fields) != prev_non_ghost
                && seen_violations.insert("TERMINAL_RESURRECTION".to_string())
            {
                let mut trace = reconstruct_trace(&parents, &state);
                trace.push(TraceStep {
                    event: event.clone(),
                    state_summary: next_state.format_summary(),
                });
                let conf = classify_trace_confidence(ir, &trace);
                violations.push(GraphLintViolation {
                    kind: GraphLintKind::TerminalResurrection,
                    id: "TERMINAL_RESURRECTION".to_string(),
                    confidence: conf,
                    message: format!(
                        "State mutated after teardown via `{event}` (zombie resurrection from terminal state)."
                    ),
                    fix_hint: "Add an explicit closed/terminal guard at method entry before mutating state."
                        .to_string(),
                    trace,
                });
            }

            if !visited.contains(&next_state) && visited.len() < cfg.max_states {
                visited.insert(next_state.clone());
                parents.insert(next_state.clone(), (Some(state.clone()), event));
                queue.push_back(next_state);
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
            matches!(v, Value::Bool(true)) && (k.starts_with("has_") || k.ends_with("_nonempty"))
        });
        // Pure structural terminal vs deadlock classification (zero identifier wordlists):
        // - `torn_down == true` is an explicit teardown terminal state;
        // - Otherwise, a state with zero progress is a deadlock if:
        //   (a) the module has a `torn_down` lifecycle that was never reached, OR
        //   (b) it was only reached via a fault/cancel edge, OR
        //   (c) it still holds an active resource (`has_*` / `*_nonempty`), OR
        //   (d) it is the initial state itself (no flow can ever fire from Init).
        let is_deadlock = !any_torn
            && !has_progress
            && !ir.flows.is_empty()
            && (has_torn_down_field || fault_only || has_active_bool_resource || is_init);
        let is_terminal = !is_init && (all_torn || (!has_progress && !is_deadlock));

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
    if truncated || reachable_idle_states > cfg.max_reachable_states {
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
}

fn parse_called_flow_name(event: &str) -> Option<String> {
    let rest = event.strip_prefix("call ")?;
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
