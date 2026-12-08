//! Native Pure-Rust Distributed `cluster` / `actor` Model Checker with Adversarial Network,
//! Exact $S_N$ Node Symmetry Reduction, Fairness Liveness (`WF`/`SF`), and Swarm DST.
//!
//! 100% pure, zero-I/O, zero-dependency, deterministic (`BTreeMap`/`BTreeSet`), `#![forbid(unsafe_code)]`.
//!
//! Models `N` symmetric nodes running an `IrModule` over an asynchronous adversarial network:
//! - Routed effects (`route [broadcast|unicast] send_eff -> recv_flow`) emit typed `NetMessage`s
//!   into an unordered network multiset (`in_flight`).
//! - Adversarial faults: message drop, duplicate, reorder, network bipartition (+ fair heal),
//!   and node crash-restart (wiping volatile fields while preserving `durable` + `monotonic` state).
//! - Exact $S_N$ Node-ID Symmetry Reduction collapses up to $N! \times 2$ isomorphic global states
//!   into a single canonical lexicographic representative without losing any safety or liveness bug.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::ast::{
    ClusterDecl, ClusterInvariantDecl, ClusterInvariantKind, ClusterQuantifier, ClusterRouteDecl,
    Diagnostic, EffectKind, FairnessMode, RouteDelivery, TypeExpr,
};
use crate::checker::{
    CheckConfig, LivenessViolation, MachineState, TraceStep, Value, build_initial_state,
    canonical_frames, check_all_invariants, check_monotonicity, eval_expr, exceeds_u64_bound,
    exec_actions, invoke_flow_with_args, json_esc, next_transitions, run_effect_apply_tracked,
    splitmix64,
};
use crate::ir::IrModule;
use crate::liveness::find_fair_liveness_counterexample;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NetFaultConfig {
    pub drop: bool,
    pub duplicate: bool,
    pub reorder: bool,
    pub partition: bool,
    pub crash_restart: bool,
    /// Cap on total in-flight message instances across the cluster (default 6).
    pub max_in_flight: usize,
    /// Maximum multiplicity of an identical in-flight message when `duplicate` is enabled (default 2).
    pub max_dup_count: u8,
}

impl Default for NetFaultConfig {
    fn default() -> Self {
        Self {
            drop: true,
            duplicate: true,
            reorder: true,
            partition: true,
            crash_restart: true,
            max_in_flight: 6,
            max_dup_count: 2,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClusterCheckConfig {
    pub node_count_override: Option<usize>,
    pub max_states: usize,
    pub max_u64_bound: u64,
    pub faults: NetFaultConfig,
    /// Exact $S_N$ node-ID permutation & partition-polarity canonicalization.
    pub symmetry_reduction: bool,
    pub fairness: FairnessMode,
    pub dst_seed: Option<u64>,
    pub dst_trials: usize,
    pub dst_max_steps: usize,
    pub dst_swarm: bool,
}

impl Default for ClusterCheckConfig {
    fn default() -> Self {
        Self {
            node_count_override: None,
            max_states: 25_000,
            max_u64_bound: 4,
            faults: NetFaultConfig::default(),
            symmetry_reduction: true,
            fairness: FairnessMode::Strong,
            dst_seed: None,
            dst_trials: 256,
            dst_max_steps: 48,
            dst_swarm: false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NetMessage {
    pub from: usize,
    pub to: usize,
    pub flow: String,
    pub args: Vec<Value>,
}

impl NetMessage {
    pub fn format_brief(&self) -> String {
        let args: Vec<String> = self.args.iter().map(|a| format!("{a}")).collect();
        format!(
            "n{}->n{} {}({})",
            self.from,
            self.to,
            self.flow,
            args.join(", ")
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClusterState {
    pub nodes: Vec<MachineState>,
    pub crashed: Vec<bool>,
    pub partition_group: Vec<bool>,
    /// Peer node index that sent the message currently being handled by each node (for `route reply`).
    pub reply_to: Vec<Option<usize>>,
    pub in_flight: BTreeMap<NetMessage, u8>,
}

impl ClusterState {
    pub fn total_in_flight(&self) -> usize {
        self.in_flight.values().map(|&c| usize::from(c)).sum()
    }

    pub fn is_partitioned(&self) -> bool {
        let has_a = self.partition_group.iter().any(|&g| !g);
        let has_b = self.partition_group.iter().any(|&g| g);
        has_a && has_b
    }

    pub fn format_summary(&self) -> String {
        let mut parts = Vec::new();
        for (i, n) in self.nodes.iter().enumerate() {
            let mut tag = format!("n{i}");
            if self.crashed[i] {
                tag.push_str("[CRASHED]");
            }
            if self.is_partitioned() {
                tag.push_str(if self.partition_group[i] { "[P1]" } else { "[P0]" });
            }
            parts.push(format!("{tag}:{{{}}}", n.format_summary()));
        }
        if !self.in_flight.is_empty() {
            let msgs: Vec<String> = self
                .in_flight
                .iter()
                .map(|(m, c)| {
                    if *c > 1 {
                        format!("{}x{}", m.format_brief(), c)
                    } else {
                        m.format_brief()
                    }
                })
                .collect();
            parts.push(format!("net=[{}]", msgs.join("; ")));
        }
        parts.join(" | ")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClusterCounterexample {
    pub invariant_id: String,
    pub business_description: String,
    pub trace: Vec<TraceStep>,
    pub violating_state: ClusterState,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClusterCheckReport {
    pub node_count: usize,
    pub symmetry_reduction: bool,
    pub states_explored: usize,
    pub edges_explored: usize,
    pub violation: Option<ClusterCounterexample>,
    pub liveness_violation: Option<LivenessViolation>,
    pub dst_runs: usize,
    pub dst_steps: usize,
    pub truncated: bool,
}

impl ClusterCheckReport {
    pub fn is_ok(&self) -> bool {
        self.violation.is_none() && self.liveness_violation.is_none()
    }
}

/// Format a `ClusterCheckReport` as deterministic JSON.
pub fn format_cluster_report_json(ir: &IrModule, report: &ClusterCheckReport) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!(
        "  \"status\": \"{}\",\n",
        if report.is_ok() { "OK" } else { "FAIL" }
    ));
    out.push_str(&format!("  \"module\": \"{}\",\n", json_esc(&ir.name)));
    out.push_str(&format!("  \"node_count\": {},\n", report.node_count));
    out.push_str(&format!(
        "  \"symmetry_reduction\": {},\n",
        report.symmetry_reduction
    ));
    out.push_str(&format!(
        "  \"states_explored\": {},\n",
        report.states_explored
    ));
    out.push_str(&format!("  \"edges_explored\": {},\n", report.edges_explored));
    out.push_str(&format!("  \"dst_runs\": {},\n", report.dst_runs));
    out.push_str(&format!("  \"dst_steps\": {},\n", report.dst_steps));
    out.push_str(&format!("  \"truncated\": {},\n", report.truncated));
    if let Some(cex) = &report.violation {
        out.push_str("  \"violation\": {\n");
        out.push_str(&format!(
            "    \"invariant_id\": \"{}\",\n",
            json_esc(&cex.invariant_id)
        ));
        out.push_str(&format!(
            "    \"business_description\": \"{}\",\n",
            json_esc(&cex.business_description)
        ));
        out.push_str("    \"trace\": [\n");
        for (i, step) in cex.trace.iter().enumerate() {
            out.push_str(&format!(
                "      {{\"step\": {i}, \"event\": \"{}\", \"state\": \"{}\"}}{}\n",
                json_esc(&step.event),
                json_esc(&step.state_summary),
                if i + 1 < cex.trace.len() { "," } else { "" }
            ));
        }
        out.push_str("    ]\n  },\n");
    } else {
        out.push_str("  \"violation\": null,\n");
    }
    if let Some(lv) = &report.liveness_violation {
        out.push_str("  \"liveness_violation\": {\n");
        out.push_str(&format!(
            "    \"property_id\": \"{}\",\n",
            json_esc(&lv.property_id)
        ));
        out.push_str(&format!("    \"kind\": \"{}\",\n", json_esc(&lv.kind)));
        out.push_str(&format!(
            "    \"business_description\": \"{}\",\n",
            json_esc(&lv.business_description)
        ));
        out.push_str(&format!(
            "    \"stem_len\": {},\n    \"cycle_len\": {}\n  }}\n",
            lv.stem.len(),
            lv.cycle.len()
        ));
    } else {
        out.push_str("  \"liveness_violation\": null\n");
    }
    out.push_str("}\n");
    out
}

/// Verify an `IrModule` in multi-node distributed cluster mode.
/// Uses `ir.cluster` if declared; otherwise defaults to `node_count_override.unwrap_or(2)` nodes
/// with no extra routes/cluster invariants (verifying all node-local invariants under faults).
pub fn check_cluster(
    ir: &IrModule,
    cfg: &ClusterCheckConfig,
) -> Result<ClusterCheckReport, Diagnostic> {
    let default_cluster = ClusterDecl {
        node_count: cfg.node_count_override.unwrap_or(2).max(2),
        routes: Vec::new(),
        durable_fields: Vec::new(),
        invariants: Vec::new(),
        liveness: Vec::new(),
        span: crate::ast::Span { line: 1, col: 1 },
    };
    let cluster = ir.cluster.as_ref().unwrap_or(&default_cluster);
    let node_count = cfg.node_count_override.unwrap_or(cluster.node_count).max(2);
    check_cluster_with_topology(ir, cluster, node_count, cfg)
}

pub fn check_cluster_with_topology(
    ir: &IrModule,
    cluster: &ClusterDecl,
    node_count: usize,
    cfg: &ClusterCheckConfig,
) -> Result<ClusterCheckReport, Diagnostic> {
    let node_init = build_initial_state(ir)?;
    let raw_init = ClusterState {
        nodes: vec![node_init.clone(); node_count],
        crashed: vec![false; node_count],
        partition_group: vec![false; node_count],
        reply_to: vec![None; node_count],
        in_flight: BTreeMap::new(),
    };
    let init = maybe_canonicalize(&raw_init, cfg.symmetry_reduction);

    let durable_set: BTreeSet<String> = cluster
        .durable_fields
        .iter()
        .cloned()
        .chain(
            ir.fields
                .iter()
                .filter(|f| f.monotonic)
                .map(|f| f.name.clone()),
        )
        .collect();
    let route_by_effect: BTreeMap<&str, &ClusterRouteDecl> = cluster
        .routes
        .iter()
        .map(|r| (r.effect.as_str(), r))
        .collect();
    let routed_receiver_flows: BTreeSet<&str> = cluster
        .routes
        .iter()
        .map(|r| r.target_flow.as_str())
        .collect();

    if let Some((inv_id, desc)) = check_cluster_invariants(ir, &cluster.invariants, &init)? {
        return Ok(ClusterCheckReport {
            node_count,
            symmetry_reduction: cfg.symmetry_reduction,
            states_explored: 1,
            edges_explored: 0,
            violation: Some(ClusterCounterexample {
                invariant_id: inv_id,
                business_description: desc,
                trace: vec![TraceStep {
                    event: "Init".to_string(),
                    state_summary: init.format_summary(),
                }],
                violating_state: init,
            }),
            liveness_violation: None,
            dst_runs: 0,
            dst_steps: 0,
            truncated: false,
        });
    }

    let mut visited: BTreeSet<ClusterState> = BTreeSet::new();
    let mut parents: BTreeMap<ClusterState, (Option<ClusterState>, String)> = BTreeMap::new();
    let mut state_index: BTreeMap<ClusterState, usize> = BTreeMap::new();
    let mut reachable_states: Vec<ClusterState> = Vec::new();
    let mut adj: Vec<Vec<(String, usize)>> = Vec::new();
    let mut queue: VecDeque<ClusterState> = VecDeque::new();
    let mut edges_explored = 0usize;
    let mut truncated = false;

    visited.insert(init.clone());
    parents.insert(init.clone(), (None, "Init".to_string()));
    state_index.insert(init.clone(), 0);
    reachable_states.push(init.clone());
    adj.push(Vec::new());
    queue.push_back(init.clone());

    while let Some(state) = queue.pop_front() {
        let u_idx = state_index[&state];
        if visited.len() >= cfg.max_states {
            truncated = true;
            break;
        }

        let transitions = next_cluster_transitions(
            ir,
            &node_init,
            &state,
            &route_by_effect,
            &routed_receiver_flows,
            &durable_set,
            cfg,
        )?;

        for (event, raw_next) in transitions {
            edges_explored += 1;
            // Check per-node CALM monotonicity BEFORE canonicalization (node indices still aligned!)
            for (ni, (prev_n, next_n)) in state.nodes.iter().zip(raw_next.nodes.iter()).enumerate() {
                if !raw_next.crashed[ni]
                    && !state.crashed[ni]
                    && let Some(mono) = check_monotonicity(ir, prev_n, next_n)
                {
                    let mut trace = reconstruct_cluster_trace(&parents, &state);
                    trace.push(TraceStep {
                        event,
                        state_summary: raw_next.format_summary(),
                    });
                    return Ok(ClusterCheckReport {
                        node_count,
                        symmetry_reduction: cfg.symmetry_reduction,
                        states_explored: visited.len(),
                        edges_explored,
                        violation: Some(ClusterCounterexample {
                            invariant_id: "CALM_MONOTONIC".to_string(),
                            business_description: format!("node[{ni}]: {mono}"),
                            trace,
                            violating_state: raw_next,
                        }),
                        liveness_violation: None,
                        dst_runs: 0,
                        dst_steps: 0,
                        truncated: false,
                    });
                }
            }

            if let Some((inv_id, desc)) =
                check_cluster_invariants(ir, &cluster.invariants, &raw_next)?
            {
                let mut trace = reconstruct_cluster_trace(&parents, &state);
                trace.push(TraceStep {
                    event,
                    state_summary: raw_next.format_summary(),
                });
                return Ok(ClusterCheckReport {
                    node_count,
                    symmetry_reduction: cfg.symmetry_reduction,
                    states_explored: visited.len(),
                    edges_explored,
                    violation: Some(ClusterCounterexample {
                        invariant_id: inv_id,
                        business_description: desc,
                        trace,
                        violating_state: raw_next,
                    }),
                    liveness_violation: None,
                    dst_runs: 0,
                    dst_steps: 0,
                    truncated: false,
                });
            }

            let next_state = maybe_canonicalize(&raw_next, cfg.symmetry_reduction);
            let v_idx_opt = if let Some(&existing) = state_index.get(&next_state) {
                Some(existing)
            } else if visited.len() < cfg.max_states {
                let new_idx = reachable_states.len();
                visited.insert(next_state.clone());
                parents.insert(next_state.clone(), (Some(state.clone()), event.clone()));
                state_index.insert(next_state.clone(), new_idx);
                reachable_states.push(next_state.clone());
                adj.push(Vec::new());
                queue.push_back(next_state);
                Some(new_idx)
            } else {
                truncated = true;
                None
            };
            if let Some(v_idx) = v_idx_opt
                && !cfg.symmetry_reduction
                && !cluster.liveness.is_empty()
            {
                adj[u_idx].push((event, v_idx));
            }
        }
    }

    // Check cluster liveness on complete (non-truncated), UNREDUCED per-node state graphs.
    // Standard S_N quotient graphs preserve all symmetric Safety properties exactly,
    // but collapsing per-node action IDs (`node[0]` vs `node[1]`) breaks per-process
    // WF/SF fairness semantics (classic Emerson-Sistla / TLC symmetry+liveness caveat).
    // When symmetry_reduction is enabled and liveness properties exist, Phase 1 has already
    // verified all Safety invariants at S_N speed; Phase 2 builds the exact unreduced graph
    // solely for sound per-node fairness liveness checking.
    let liveness_violation = if !truncated && !cluster.liveness.is_empty() {
        if !cfg.symmetry_reduction {
            check_cluster_liveness(
                ir,
                cluster,
                &reachable_states,
                &adj,
                &parents,
                cfg.fairness,
            )?
        } else {
            match build_unreduced_cluster_graph_for_liveness(
                ir,
                &node_init,
                &raw_init,
                &route_by_effect,
                &routed_receiver_flows,
                &durable_set,
                cfg,
            )? {
                Some((full_states, full_adj, full_parents)) => check_cluster_liveness(
                    ir,
                    cluster,
                    &full_states,
                    &full_adj,
                    &full_parents,
                    cfg.fairness,
                )?,
                None => {
                    truncated = true;
                    None
                }
            }
        }
    } else {
        None
    };

    // Seeded Swarm DST over cluster + adversarial network (when requested or after truncation)
    let mut dst_runs = 0usize;
    let mut dst_steps = 0usize;
    let mut dst_violation = None;
    if liveness_violation.is_none()
        && let Some(seed) = cfg.dst_seed
    {
        let (runs, steps, found) = run_cluster_seeded_dst(
            ir,
            &node_init,
            &raw_init,
            cluster,
            &route_by_effect,
            &routed_receiver_flows,
            &durable_set,
            cfg,
            seed,
        )?;
        dst_runs = runs;
        dst_steps = steps;
        dst_violation = found;
    }

    Ok(ClusterCheckReport {
        node_count,
        symmetry_reduction: cfg.symmetry_reduction,
        states_explored: visited.len(),
        edges_explored,
        violation: dst_violation,
        liveness_violation,
        dst_runs,
        dst_steps,
        truncated,
    })
}

/// Build the exact unreduced per-node transition graph for sound `WF`/`SF` cluster liveness
/// after Phase 1 ($S_N$ symmetry-reduced Safety check) has succeeded.
/// Returns `Ok(None)` if the unreduced state space exceeds `cfg.max_states`.
#[allow(clippy::type_complexity)]
fn build_unreduced_cluster_graph_for_liveness(
    ir: &IrModule,
    node_init: &MachineState,
    raw_init: &ClusterState,
    route_by_effect: &BTreeMap<&str, &ClusterRouteDecl>,
    routed_receiver_flows: &BTreeSet<&str>,
    durable_set: &BTreeSet<String>,
    cfg: &ClusterCheckConfig,
) -> Result<
    Option<(
        Vec<ClusterState>,
        Vec<Vec<(String, usize)>>,
        BTreeMap<ClusterState, (Option<ClusterState>, String)>,
    )>,
    Diagnostic,
> {
    let mut state_index: BTreeMap<ClusterState, usize> = BTreeMap::new();
    let mut states: Vec<ClusterState> = Vec::new();
    let mut adj: Vec<Vec<(String, usize)>> = Vec::new();
    let mut parents: BTreeMap<ClusterState, (Option<ClusterState>, String)> = BTreeMap::new();
    let mut queue: VecDeque<ClusterState> = VecDeque::new();

    state_index.insert(raw_init.clone(), 0);
    states.push(raw_init.clone());
    adj.push(Vec::new());
    parents.insert(raw_init.clone(), (None, "Init".to_string()));
    queue.push_back(raw_init.clone());

    while let Some(state) = queue.pop_front() {
        let u_idx = state_index[&state];
        let transitions = next_cluster_transitions(
            ir,
            node_init,
            &state,
            route_by_effect,
            routed_receiver_flows,
            durable_set,
            cfg,
        )?;
        for (event, raw_next) in transitions {
            let v_idx = if let Some(&existing) = state_index.get(&raw_next) {
                existing
            } else if states.len() < cfg.max_states {
                let new_idx = states.len();
                state_index.insert(raw_next.clone(), new_idx);
                parents.insert(raw_next.clone(), (Some(state.clone()), event.clone()));
                states.push(raw_next.clone());
                adj.push(Vec::new());
                queue.push_back(raw_next);
                new_idx
            } else {
                return Ok(None);
            };
            adj[u_idx].push((event, v_idx));
        }
    }
    Ok(Some((states, adj, parents)))
}

fn check_cluster_liveness(
    ir: &IrModule,
    cluster: &ClusterDecl,
    states: &[ClusterState],
    adj: &[Vec<(String, usize)>],
    parents: &BTreeMap<ClusterState, (Option<ClusterState>, String)>,
    default_fairness: FairnessMode,
) -> Result<Option<LivenessViolation>, Diagnostic> {
    let n = states.len();
    for prop in &cluster.liveness {
        let mut is_goal = vec![false; n];
        for (i, st) in states.iter().enumerate() {
            is_goal[i] = eval_cluster_quantified(ir, st, prop.goal_quantifier, &prop.goal)?;
        }
        let mut starts = Vec::new();
        if let Some((tq, texpr)) = &prop.trigger {
            for (i, st) in states.iter().enumerate() {
                if !is_goal[i] && eval_cluster_quantified(ir, st, *tq, texpr)? {
                    starts.push(i);
                }
            }
        } else if !is_goal[0] {
            starts.push(0);
        }
        if starts.is_empty() {
            continue;
        }
        let fairness = prop.fairness.unwrap_or(default_fairness);
        if let Some(w) = find_fair_liveness_counterexample(n, adj, &starts, &is_goal, fairness) {
            let mut suffix = Vec::new();
            let mut cur = w.entry;
            while let Some((Some(prev), ev)) = w.bad_parent.get(&cur) {
                suffix.push(TraceStep {
                    event: ev.clone(),
                    state_summary: states[cur].format_summary(),
                });
                cur = *prev;
            }
            suffix.reverse();
            let mut stem = reconstruct_cluster_trace(parents, &states[cur]);
            stem.extend(suffix);
            let cycle = w
                .cycle_edges
                .into_iter()
                .map(|(ev, target)| TraceStep {
                    event: ev,
                    state_summary: states[target].format_summary(),
                })
                .collect();
            return Ok(Some(LivenessViolation {
                property_id: prop.id.clone(),
                business_description: prop.description.clone(),
                kind: w.kind.to_string(),
                stem,
                cycle,
            }));
        }
    }
    Ok(None)
}

fn eval_cluster_quantified(
    ir: &IrModule,
    st: &ClusterState,
    quant: ClusterQuantifier,
    expr: &crate::ast::Expr,
) -> Result<bool, Diagnostic> {
    let empty = BTreeMap::new();
    match quant {
        ClusterQuantifier::AnyNode => {
            for (i, node) in st.nodes.iter().enumerate() {
                if st.crashed[i] {
                    continue;
                }
                if eval_expr(expr, ir, &node.fields, &empty, Some(&TypeExpr::Bool))?
                    == Value::Bool(true)
                {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        ClusterQuantifier::AllNodes => {
            for (i, node) in st.nodes.iter().enumerate() {
                if st.crashed[i] {
                    return Ok(false);
                }
                if eval_expr(expr, ir, &node.fields, &empty, Some(&TypeExpr::Bool))?
                    != Value::Bool(true)
                {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    }
}

pub(crate) fn check_cluster_invariants(
    ir: &IrModule,
    cluster_invs: &[ClusterInvariantDecl],
    state: &ClusterState,
) -> Result<Option<(String, String)>, Diagnostic> {
    // 1. Check all node-local invariants on every live node
    for (i, node) in state.nodes.iter().enumerate() {
        if state.crashed[i] {
            continue;
        }
        if let Some((inv_id, desc)) = check_all_invariants(ir, node)? {
            return Ok(Some((inv_id, format!("node[{i}]: {desc}"))));
        }
    }

    // 2. Check all cluster-wide invariants
    let empty = BTreeMap::new();
    for cinv in cluster_invs {
        match &cinv.kind {
            ClusterInvariantKind::AtMostOne { pred } => {
                let mut matching = Vec::new();
                for (i, node) in state.nodes.iter().enumerate() {
                    if state.crashed[i] {
                        continue;
                    }
                    if eval_expr(pred, ir, &node.fields, &empty, Some(&TypeExpr::Bool))?
                        == Value::Bool(true)
                    {
                        matching.push(i);
                    }
                }
                if matching.len() > 1 {
                    return Ok(Some((
                        cinv.id.clone(),
                        format!(
                            "{} (violated simultaneously by nodes {:?})",
                            cinv.description, matching
                        ),
                    )));
                }
            }
            ClusterInvariantKind::AllNodes { pred } => {
                for (i, node) in state.nodes.iter().enumerate() {
                    if state.crashed[i] {
                        continue;
                    }
                    if eval_expr(pred, ir, &node.fields, &empty, Some(&TypeExpr::Bool))?
                        != Value::Bool(true)
                    {
                        return Ok(Some((
                            cinv.id.clone(),
                            format!("{} (violated on node[{i}])", cinv.description),
                        )));
                    }
                }
            }
            ClusterInvariantKind::Agreement { guard, value } => {
                let mut observed: Option<(usize, Value)> = None;
                for (i, node) in state.nodes.iter().enumerate() {
                    if state.crashed[i] {
                        continue;
                    }
                    if eval_expr(guard, ir, &node.fields, &empty, Some(&TypeExpr::Bool))?
                        == Value::Bool(true)
                    {
                        let v = eval_expr(value, ir, &node.fields, &empty, None)?;
                        if let Some((prev_i, prev_v)) = &observed {
                            if prev_v != &v {
                                return Ok(Some((
                                    cinv.id.clone(),
                                    format!(
                                        "{} (node[{prev_i}]={prev_v} != node[{i}]={v})",
                                        cinv.description
                                    ),
                                )));
                            }
                        } else {
                            observed = Some((i, v));
                        }
                    }
                }
            }
            ClusterInvariantKind::QuorumSupport {
                guard,
                witness,
                min_nodes,
            } => {
                let mut guard_triggered_by = None;
                let mut witness_count = 0usize;
                for (i, node) in state.nodes.iter().enumerate() {
                    if !state.crashed[i]
                        && eval_expr(guard, ir, &node.fields, &empty, Some(&TypeExpr::Bool))?
                            == Value::Bool(true)
                    {
                        guard_triggered_by = Some(i);
                    }
                    // Durable witnesses count even if node temporarily crashed (or live)
                    if eval_expr(witness, ir, &node.fields, &empty, Some(&TypeExpr::Bool))?
                        == Value::Bool(true)
                    {
                        witness_count += 1;
                    }
                }
                if let Some(ni) = guard_triggered_by
                    && witness_count < *min_nodes
                {
                    return Ok(Some((
                        cinv.id.clone(),
                        format!(
                            "{} (node[{ni}] triggered guard with only {witness_count}/{} witnesses)",
                            cinv.description, min_nodes
                        ),
                    )));
                }
            }
        }
    }

    Ok(None)
}

fn next_cluster_transitions(
    ir: &IrModule,
    node_init: &MachineState,
    state: &ClusterState,
    route_by_effect: &BTreeMap<&str, &ClusterRouteDecl>,
    routed_receiver_flows: &BTreeSet<&str>,
    durable_set: &BTreeSet<String>,
    cfg: &ClusterCheckConfig,
) -> Result<Vec<(String, ClusterState)>, Diagnostic> {
    let mut out = Vec::new();
    let n = state.nodes.len();
    let node_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: 1,
        ..CheckConfig::default()
    };

    // 1. Node-local steps for each live node
    for ni in 0..n {
        if state.crashed[ni] {
            // Fair recovery: crashed node restarts (durable + monotonic state already preserved)
            let mut next = state.clone();
            next.crashed[ni] = false;
            out.push((format!("node[{ni}] restart"), next));
            continue;
        }

        let node = &state.nodes[ni];

        // 1a. If parked at a routed effect checkpoint, handle wire emission explicitly
        if let Some(frame) = node.primary_frame()
            && frame.quorum_branches.is_empty()
            && let Some(route) = route_by_effect.get(frame.pending_effect.as_str())
        {
            step_routed_node_checkpoint(ir, state, ni, frame, route, cfg, &mut out)?;
        } else {
            // Regular local node transitions (excluding receiver-only routed flows, which only fire via network delivery)
            let local_steps = next_transitions(ir, node, &node_cfg)?;
            for (ev, _, next_node) in local_steps {
                if is_routed_receiver_call(&ev, routed_receiver_flows) {
                    continue;
                }
                let mut next = state.clone();
                next.nodes[ni] = next_node;
                out.push((format!("node[{ni}] {ev}"), next));
            }
        }

        // 1b. Adversarial node crash (resets non-durable volatile fields & clears active frames)
        if cfg.faults.crash_restart {
            let mut crashed_node = node_init.clone();
            for fname in durable_set {
                if let Some(v) = node.fields.get(fname) {
                    crashed_node.fields.insert(fname.clone(), v.clone());
                }
            }
            crashed_node.applied_idempotent_ops = node.applied_idempotent_ops.clone();
            let mut next = state.clone();
            next.nodes[ni] = crashed_node;
            next.crashed[ni] = true;
            next.reply_to[ni] = None;
            out.push((format!("node[{ni}] crash"), next));
        }
    }

    // 2. Network delivery, drop, and duplicate transitions
    let mut seen_fifo_pairs: BTreeSet<(usize, usize)> = BTreeSet::new();
    for (msg, &count) in &state.in_flight {
        if count == 0 {
            continue;
        }
        let can_deliver_by_order = if cfg.faults.reorder {
            true
        } else {
            seen_fifo_pairs.insert((msg.from, msg.to))
        };

        // 2a. Deliver message (only when receiver is alive AND in same partition group as sender)
        if can_deliver_by_order
            && !state.crashed[msg.to]
            && state.partition_group[msg.from] == state.partition_group[msg.to]
        {
            let target_node = &state.nodes[msg.to];
            // Only invoke receiver flow when target node is idle (no concurrent frame clash)
            if target_node.is_idle() {
                let invoked = invoke_flow_with_args(
                    ir,
                    target_node,
                    &msg.flow,
                    &msg.args,
                    cfg.max_u64_bound,
                )?;
                let mut next = state.clone();
                decrement_msg(&mut next.in_flight, msg);
                match invoked {
                    Some(updated_node) => {
                        let parked = !updated_node.is_idle();
                        next.nodes[msg.to] = updated_node;
                        next.reply_to[msg.to] = if parked { Some(msg.from) } else { None };
                        out.push((format!("net deliver {}", msg.format_brief()), next));
                    }
                    None => {
                        // Message rejected by receiver's `requires` guard (e.g., stale term) — consumed cleanly
                        out.push((format!("net deliver_ignored {}", msg.format_brief()), next));
                    }
                }
            }
        }

        // 2b. Adversarial message drop
        if cfg.faults.drop {
            let mut next = state.clone();
            decrement_msg(&mut next.in_flight, msg);
            out.push((format!("net drop {}", msg.format_brief()), next));
        }

        // 2c. Adversarial message duplicate
        if cfg.faults.duplicate
            && count < cfg.faults.max_dup_count
            && state.total_in_flight() < cfg.faults.max_in_flight
        {
            let mut next = state.clone();
            *next.in_flight.entry(msg.clone()).or_insert(0) += 1;
            out.push((format!("net dup {}", msg.format_brief()), next));
        }
    }

    // 3. Adversarial network partition & fair partition heal
    if cfg.faults.partition {
        if state.is_partitioned() {
            let mut next = state.clone();
            next.partition_group.fill(false);
            out.push(("net heal".to_string(), next));
        } else {
            // Isolate any single node `i` from the remaining `N - 1` nodes (canonical minority/majority split)
            for isolated in 0..n {
                let mut next = state.clone();
                next.partition_group[isolated] = true;
                out.push((format!("net partition n{isolated}"), next));
            }
        }
    }

    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn step_routed_node_checkpoint(
    ir: &IrModule,
    state: &ClusterState,
    ni: usize,
    frame: &crate::checker::ActiveFrame,
    route: &ClusterRouteDecl,
    cfg: &ClusterCheckConfig,
    out: &mut Vec<(String, ClusterState)>,
) -> Result<(), Diagnostic> {
    let n = state.nodes.len();
    let node = &state.nodes[ni];
    let Some((_, cp)) = ir.find_checkpoint(&frame.checkpoint) else {
        return Err(Diagnostic::new(
            None,
            "E_CHECK_FRAME",
            format!("unknown active checkpoint '@{}'", frame.checkpoint),
        ));
    };
    let Some(eff) = ir.effects.get(&frame.pending_effect) else {
        return Err(Diagnostic::new(
            None,
            "E_CHECK_EFFECT",
            format!("unknown pending effect '{}'", frame.pending_effect),
        ));
    };
    let peer_targets: Vec<Vec<usize>> = match route.delivery {
        RouteDelivery::Broadcast => vec![(0..n).filter(|&j| j != ni).collect()],
        RouteDelivery::Unicast => (0..n).filter(|&j| j != ni).map(|j| vec![j]).collect(),
        RouteDelivery::Reply => match state.reply_to[ni] {
            Some(target) if target != ni => vec![vec![target]],
            _ => vec![Vec::new()],
        },
    };

    // 1. Ok outcome (applies local apply{} + puts routed message(s) on the wire)
    for peers in &peer_targets {
        let mut fields = node.fields.clone();
        let mut locals = frame.locals.clone();
        let mut idemp = node.applied_idempotent_ops.clone();
        run_effect_apply_tracked(ir, eff, &frame.pending_args, &mut fields, &mut idemp)?;
        if let Some((bname, _)) = &cp.bind {
            locals.insert(bname.clone(), Value::Unit);
        }
        let next_frame = exec_actions(ir, &frame.flow, &cp.on_ok, &mut fields, &mut locals)?;
        if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
            let mut next = state.clone();
            let still_parked = next_frame.is_some();
            next.nodes[ni] = MachineState {
                fields,
                active_frames: canonical_frames(&[], next_frame),
                applied_idempotent_ops: idemp,
            };
            if !still_parked {
                next.reply_to[ni] = None;
            }
            enqueue_routed_messages(
                &mut next.in_flight,
                ni,
                peers,
                &route.target_flow,
                &frame.pending_args,
                cfg.faults.max_in_flight,
                cfg.faults.max_dup_count,
            );
            out.push((
                format!("node[{ni}] @{} {} -> Ok(())", cp.label, eff.name),
                next,
            ));
        }
    }

    // 2. Rejected outcome (packet never entered the wire)
    {
        let mut fields = node.fields.clone();
        let mut locals = frame.locals.clone();
        let next_frame =
            exec_actions(ir, &frame.flow, &cp.on_rejected, &mut fields, &mut locals)?;
        if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
            let mut next = state.clone();
            let still_parked = next_frame.is_some();
            next.nodes[ni] = MachineState {
                fields,
                active_frames: canonical_frames(&[], next_frame),
                applied_idempotent_ops: node.applied_idempotent_ops.clone(),
            };
            if !still_parked {
                next.reply_to[ni] = None;
            }
            out.push((
                format!("node[{ni}] @{} {} -> Rejected", cp.label, eff.name),
                next,
            ));
        }
    }

    // 3. Ambiguous(applied=false): packet lost before wire
    {
        let mut fields = node.fields.clone();
        let mut locals = frame.locals.clone();
        let next_frame =
            exec_actions(ir, &frame.flow, &cp.on_ambiguous, &mut fields, &mut locals)?;
        if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
            let mut next = state.clone();
            let still_parked = next_frame.is_some();
            next.nodes[ni] = MachineState {
                fields,
                active_frames: canonical_frames(&[], next_frame),
                applied_idempotent_ops: node.applied_idempotent_ops.clone(),
            };
            if !still_parked {
                next.reply_to[ni] = None;
            }
            out.push((
                format!(
                    "node[{ni}] @{} {} -> Ambiguous(applied=false)",
                    cp.label, eff.name
                ),
                next,
            ));
        }
    }

    // 4. Ambiguous(applied=true): mutating routed effect entered wire even though sender timed out!
    if eff.kind == EffectKind::Mutating {
        for peers in &peer_targets {
            let mut fields = node.fields.clone();
            let mut locals = frame.locals.clone();
            let mut idemp = node.applied_idempotent_ops.clone();
            run_effect_apply_tracked(ir, eff, &frame.pending_args, &mut fields, &mut idemp)?;
            let next_frame =
                exec_actions(ir, &frame.flow, &cp.on_ambiguous, &mut fields, &mut locals)?;
            if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                let mut next = state.clone();
                let still_parked = next_frame.is_some();
                next.nodes[ni] = MachineState {
                    fields,
                    active_frames: canonical_frames(&[], next_frame),
                    applied_idempotent_ops: idemp,
                };
                if !still_parked {
                    next.reply_to[ni] = None;
                }
                enqueue_routed_messages(
                    &mut next.in_flight,
                    ni,
                    peers,
                    &route.target_flow,
                    &frame.pending_args,
                    cfg.faults.max_in_flight,
                    cfg.faults.max_dup_count,
                );
                out.push((
                    format!(
                        "node[{ni}] @{} {} -> Ambiguous(applied=true)",
                        cp.label, eff.name
                    ),
                    next,
                ));
            }
        }
    }

    Ok(())
}

fn enqueue_routed_messages(
    in_flight: &mut BTreeMap<NetMessage, u8>,
    from: usize,
    peers: &[usize],
    target_flow: &str,
    args: &[Value],
    max_in_flight: usize,
    max_dup_count: u8,
) {
    let mut total: usize = in_flight.values().map(|&c| usize::from(c)).sum();
    for &to in peers {
        if total >= max_in_flight {
            break;
        }
        let msg = NetMessage {
            from,
            to,
            flow: target_flow.to_string(),
            args: args.to_vec(),
        };
        let entry = in_flight.entry(msg).or_insert(0);
        if *entry < max_dup_count.max(1) {
            *entry += 1;
            total += 1;
        }
    }
}

fn decrement_msg(in_flight: &mut BTreeMap<NetMessage, u8>, msg: &NetMessage) {
    if let Some(c) = in_flight.get_mut(msg) {
        if *c <= 1 {
            in_flight.remove(msg);
        } else {
            *c -= 1;
        }
    }
}

pub(crate) fn is_routed_receiver_call(ev: &str, routed_receiver_flows: &BTreeSet<&str>) -> bool {
    let rest = ev
        .strip_prefix("concurrent call ")
        .or_else(|| ev.strip_prefix("call "));
    if let Some(r) = rest
        && let Some((fname, _)) = r.split_once('(')
    {
        return routed_receiver_flows.contains(fname);
    }
    false
}

/// Exact $S_N$ Node-ID Permutation & Bipartition-Polarity Canonicalization.
/// For $N \le 6$, returns the unique lexicographically smallest isomorphic `ClusterState`.
pub fn canonicalize_cluster_state(state: &ClusterState) -> ClusterState {
    let n = state.nodes.len();
    if n <= 1 || n > 6 {
        return state.clone();
    }
    let perms = generate_permutations(n);
    let polarities: &[bool] = if state.is_partitioned() {
        &[false, true]
    } else {
        &[false]
    };

    let mut best: Option<ClusterState> = None;
    for perm in &perms {
        // perm[old_idx] = new_idx; compute inv[new_idx] = old_idx
        let mut inv = vec![0usize; n];
        for (old_i, &new_i) in perm.iter().enumerate() {
            inv[new_i] = old_i;
        }
        let nodes: Vec<MachineState> = (0..n).map(|ni| state.nodes[inv[ni]].clone()).collect();
        let crashed: Vec<bool> = (0..n).map(|ni| state.crashed[inv[ni]]).collect();
        let reply_to: Vec<Option<usize>> = (0..n)
            .map(|ni| state.reply_to[inv[ni]].map(|old_peer| perm[old_peer]))
            .collect();
        let mut in_flight = BTreeMap::new();
        for (m, &cnt) in &state.in_flight {
            in_flight.insert(
                NetMessage {
                    from: perm[m.from],
                    to: perm[m.to],
                    flow: m.flow.clone(),
                    args: m.args.clone(),
                },
                cnt,
            );
        }
        for &flip in polarities {
            let partition_group: Vec<bool> =
                (0..n).map(|ni| state.partition_group[inv[ni]] ^ flip).collect();
            let cand = ClusterState {
                nodes: nodes.clone(),
                crashed: crashed.clone(),
                partition_group,
                reply_to: reply_to.clone(),
                in_flight: in_flight.clone(),
            };
            if best.as_ref().is_none_or(|b| cand < *b) {
                best = Some(cand);
            }
        }
    }
    best.unwrap_or_else(|| state.clone())
}

fn maybe_canonicalize(state: &ClusterState, enable: bool) -> ClusterState {
    if enable {
        canonicalize_cluster_state(state)
    } else {
        state.clone()
    }
}

pub(crate) fn generate_permutations(n: usize) -> Vec<Vec<usize>> {
    let mut cur: Vec<usize> = (0..n).collect();
    let mut out = Vec::new();
    permute_rec(&mut cur, 0, &mut out);
    out
}

fn permute_rec(cur: &mut [usize], start: usize, out: &mut Vec<Vec<usize>>) {
    if start == cur.len() {
        out.push(cur.to_vec());
        return;
    }
    for i in start..cur.len() {
        cur.swap(start, i);
        permute_rec(cur, start + 1, out);
        cur.swap(start, i);
    }
}

fn reconstruct_cluster_trace(
    parents: &BTreeMap<ClusterState, (Option<ClusterState>, String)>,
    target: &ClusterState,
) -> Vec<TraceStep> {
    let mut rev = Vec::new();
    let mut cur = target.clone();
    while let Some((parent, event)) = parents.get(&cur) {
        rev.push(TraceStep {
            event: event.clone(),
            state_summary: cur.format_summary(),
        });
        match parent {
            Some(p) => cur = p.clone(),
            None => break,
        }
    }
    rev.reverse();
    rev
}

#[allow(clippy::too_many_arguments)]
fn run_cluster_seeded_dst(
    ir: &IrModule,
    node_init: &MachineState,
    raw_init: &ClusterState,
    cluster: &ClusterDecl,
    route_by_effect: &BTreeMap<&str, &ClusterRouteDecl>,
    routed_receiver_flows: &BTreeSet<&str>,
    durable_set: &BTreeSet<String>,
    cfg: &ClusterCheckConfig,
    seed: u64,
) -> Result<(usize, usize, Option<ClusterCounterexample>), Diagnostic> {
    let mut rng = seed;
    let mut total_steps = 0usize;
    let trials = cfg.dst_trials.max(1);
    let max_steps = cfg.dst_max_steps.max(1);

    for run_idx in 0..trials {
        let mut trial_cfg = cfg.clone();
        let profile_note = if cfg.dst_swarm {
            let bits = splitmix64(&mut rng);
            trial_cfg.faults.drop = cfg.faults.drop && (bits & (1 << 0)) != 0;
            trial_cfg.faults.duplicate = cfg.faults.duplicate && (bits & (1 << 1)) != 0;
            trial_cfg.faults.reorder = cfg.faults.reorder && (bits & (1 << 2)) != 0;
            trial_cfg.faults.partition = cfg.faults.partition && (bits & (1 << 3)) != 0;
            trial_cfg.faults.crash_restart = cfg.faults.crash_restart && (bits & (1 << 4)) != 0;
            format!(
                " swarm=[drop={},dup={},reord={},part={},crash={}]",
                trial_cfg.faults.drop,
                trial_cfg.faults.duplicate,
                trial_cfg.faults.reorder,
                trial_cfg.faults.partition,
                trial_cfg.faults.crash_restart
            )
        } else {
            String::new()
        };

        let mut cur = raw_init.clone();
        let mut trace = vec![TraceStep {
            event: format!("Init (Cluster DST seed={seed} trial={run_idx}{profile_note})"),
            state_summary: cur.format_summary(),
        }];

        for _ in 0..max_steps {
            let transitions = next_cluster_transitions(
                ir,
                node_init,
                &cur,
                route_by_effect,
                routed_receiver_flows,
                durable_set,
                &trial_cfg,
            )?;
            if transitions.is_empty() {
                break;
            }
            let pick = (splitmix64(&mut rng) as usize) % transitions.len();
            let (event, next_state) = transitions.into_iter().nth(pick).unwrap();
            total_steps += 1;
            trace.push(TraceStep {
                event,
                state_summary: next_state.format_summary(),
            });
            if let Some((inv_id, desc)) =
                check_cluster_invariants(ir, &cluster.invariants, &next_state)?
            {
                return Ok((
                    run_idx + 1,
                    total_steps,
                    Some(ClusterCounterexample {
                        invariant_id: inv_id,
                        business_description: desc,
                        trace,
                        violating_state: next_state,
                    }),
                ));
            }
            cur = next_state;
        }
    }

    Ok((trials, total_steps, None))
}
