//! Native pure-Rust Tarjan SCC + Emerson-Lei Fairness Liveness Verifier
//! (`eventually` / `P ~> Q` Leads-To under `None` / `Weak (WF)` / `Strong (SF)` Fairness)
//! and multi-state `LIVELOCK_TRAP` SCC detector.
//!
//! 100% pure, zero-I/O, zero-dependency, iterative $O(V + E)$ Tarjan SCC (no stack overflow),
//! deterministic (`BTreeMap` / `BTreeSet` / sorted node indices).
//!
//! Formal Fairness Semantics on a finite reachable state graph $G = (V, E)$:
//! - **`FairnessMode::None` (Unfair)**: Any `!Q` deadlock sink OR any non-trivial `!Q` cycle
//!   (SCC with $\ge 1$ internal edge) reachable from `P` violates `P ~> Q`.
//! - **`FairnessMode::Weak` (`WF`)**: A non-trivial `!Q` SCC $S$ is a WF-fair counterexample
//!   iff every fair progress action *continuously enabled* at ALL states $u \in S$ (in the full
//!   graph $G$) is executed on at least one internal edge $(u, a, v)$ with $u, v \in S$.
//! - **`FairnessMode::Strong` (`SF`, Anvil OSDI 2024 ESR)**: Iterative Emerson-Lei Streett SCC
//!   refinement: a non-trivial `!Q` SCC $S$ is an SF-fair counterexample iff every fair progress
//!   action enabled at *some* $u \in S$ (infinitely often) is executed on an internal edge inside
//!   $S$; otherwise states enabling neglected fair actions are pruned and SCCs recomputed.
//!   Adversarial faults (`Rejected`, `Ambiguous`, `StaleRead`, `Cancel`, `@clock`, `interrupt`,
//!   `net drop/dup/partition`, `node crash`) are never treated as fair progress actions.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::ast::{Diagnostic, FairnessMode, TypeExpr};
use crate::checker::{
    LivenessViolation, MachineState, TraceStep, Value, eval_expr, reconstruct_trace,
};
use crate::ir::IrModule;

/// Classify whether a transition event represents a fair progress action (vs. an adversarial fault).
///
/// Fair progress actions:
/// - Flow invocations (`call ...`, `concurrent call ...`, `node[i] call ...`)
/// - Normal checkpoint / quorum completion (`-> Ok(...)`, `=> QuorumMet`, `-> Ok`)
/// - Distributed recovery / delivery (`net deliver ...`, `net heal`, `node[i] restart`)
///
/// Adversarial fault actions (return `None` — never forced to happen by fairness):
/// - `Rejected`, `Ambiguous`, `StaleRead`, `Cancel`, `QuorumFailed`, `@clock`, `interrupt`,
///   `net drop`, `net dup`, `net partition`, `node crash`.
pub(crate) fn fair_action_key(event: &str) -> Option<String> {
    if event.starts_with("@clock ")
        || event.starts_with("net drop ")
        || event.starts_with("net dup ")
        || event.starts_with("net partition")
        || event.ends_with("] crash")
        || event.contains(" interrupt ")
        || event.contains("-> Rejected")
        || event.contains("-> Ambiguous")
        || event.contains("-> StaleRead")
        || event.contains("-> Cancel")
        || event.contains("=> QuorumFailed")
        || event.contains("=> Ambiguous")
    {
        return None;
    }
    if let Some(rest) = event.strip_prefix("concurrent ") {
        return Some(rest.to_string());
    }
    Some(event.to_string())
}

/// Iterative Tarjan's Strongly Connected Components algorithm ($O(V + E)$, deterministic).
/// Returns SCCs in reverse topological order (bottom SCCs appear first).
pub(crate) fn tarjan_sccs(num_nodes: usize, adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut index = 0usize;
    let mut disc = vec![usize::MAX; num_nodes];
    let mut low = vec![0usize; num_nodes];
    let mut on_stack = vec![false; num_nodes];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut sccs: Vec<Vec<usize>> = Vec::new();

    for start in 0..num_nodes {
        if disc[start] != usize::MAX {
            continue;
        }
        disc[start] = index;
        low[start] = index;
        index += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));

        while let Some((u, next_edge)) = call_stack.last_mut() {
            let u_val = *u;
            if *next_edge < adj[u_val].len() {
                let v = adj[u_val][*next_edge];
                *next_edge += 1;
                if disc[v] == usize::MAX {
                    disc[v] = index;
                    low[v] = index;
                    index += 1;
                    tarjan_stack.push(v);
                    on_stack[v] = true;
                    call_stack.push((v, 0));
                } else if on_stack[v] && disc[v] < low[u_val] {
                    low[u_val] = disc[v];
                }
            } else {
                call_stack.pop();
                if let Some((parent, _)) = call_stack.last() {
                    let p = *parent;
                    if low[u_val] < low[p] {
                        low[p] = low[u_val];
                    }
                }
                if low[u_val] == disc[u_val] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == u_val {
                            break;
                        }
                    }
                    comp.sort_unstable();
                    sccs.push(comp);
                }
            }
        }
    }
    sccs
}

/// Generic graph-level witness returned by `find_fair_liveness_counterexample`.
#[derive(Debug, Clone)]
pub(crate) struct GraphLivenessWitness {
    pub kind: &'static str,
    pub entry: usize,
    pub bad_parent: BTreeMap<usize, (Option<usize>, String)>,
    pub cycle_edges: Vec<(String, usize)>,
}

/// Check a single `starts ~> is_goal` liveness property over any labeled state graph `adj`
/// under the requested `FairnessMode` (`None` / `Weak` / `Strong`).
///
/// Reusable across single-node `checker.rs`, multi-node `distributed.rs`, and `compose.rs`.
pub(crate) fn find_fair_liveness_counterexample(
    num_nodes: usize,
    adj: &[Vec<(String, usize)>],
    starts: &[usize],
    is_goal: &[bool],
    fairness: FairnessMode,
) -> Option<GraphLivenessWitness> {
    if num_nodes == 0 || starts.is_empty() {
        return None;
    }

    // 1. BFS restricted to `!Q` states reachable from `starts`
    let mut in_bad = vec![false; num_nodes];
    let mut bad_parent: BTreeMap<usize, (Option<usize>, String)> = BTreeMap::new();
    let mut q = VecDeque::new();
    for &s in starts {
        if s < num_nodes && !is_goal[s] && !in_bad[s] {
            in_bad[s] = true;
            bad_parent.insert(s, (None, String::new()));
            q.push_back(s);
        }
    }
    while let Some(u) = q.pop_front() {
        for (ev, v) in &adj[u] {
            if !is_goal[*v] && !in_bad[*v] {
                in_bad[*v] = true;
                bad_parent.insert(*v, (Some(u), ev.clone()));
                q.push_back(*v);
            }
        }
    }

    let bad_nodes: Vec<usize> = (0..num_nodes).filter(|&i| in_bad[i]).collect();
    if bad_nodes.is_empty() {
        return None;
    }

    // Precompute state-changing fair actions (`<A>_vars`, i.e. `v != u`) enabled at each bad node
    // in the FULL graph `adj`, matching Lamport's stuttering-insensitive TLA+ `WF_vars` / `SF_vars`.
    let mut enabled_fair: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
    for &u in &bad_nodes {
        let mut acts = BTreeSet::new();
        for (ev, v) in &adj[u] {
            if *v != u
                && let Some(k) = fair_action_key(ev)
            {
                acts.insert(k);
            }
        }
        enabled_fair.insert(u, acts);
    }

    // 2. Check deadlocks & adversarial-only stalls first:
    //    - Under `FairnessMode::None`: `adj[u].is_empty()` is a hard deadlock; explicit self-loops
    //      `u -> u` (e.g. `spin() { phase = Idle; }`) ARE valid unfair starvation cycles caught in Step 3.
    //    - Under `Weak` / `Strong`: zero non-stuttering outgoing edges (`v != u`) is a deadlock, and
    //      `enabled_fair[u].is_empty()` means only adversarial faults (or no-ops) exist at `u`, so
    //      stalling at `u` forever violates liveness (`LIVENESS_ADVERSARIAL_STALL`).
    for &u in &bad_nodes {
        let is_dead = if fairness == FairnessMode::None {
            adj[u].is_empty()
        } else {
            !adj[u].iter().any(|(_, v)| *v != u)
        };
        if is_dead {
            return Some(GraphLivenessWitness {
                kind: "LIVENESS_DEADLOCK",
                entry: u,
                bad_parent,
                cycle_edges: Vec::new(),
            });
        }
    }
    if fairness != FairnessMode::None {
        for &u in &bad_nodes {
            if enabled_fair[&u].is_empty() {
                return Some(GraphLivenessWitness {
                    kind: "LIVENESS_ADVERSARIAL_STALL",
                    entry: u,
                    bad_parent,
                    cycle_edges: Vec::new(),
                });
            }
        }
    }

    // 3. Initial Tarjan SCC decomposition of the `!Q` subgraph.
    //    - Under `None`: any internal edge (including explicit self-loop `u -> u`) is an unfair cycle.
    //    - Under `Weak` / `Strong`: only `comp.len() >= 2` contains a genuine non-stuttering cycle.
    let mut worklist: VecDeque<Vec<usize>> = compute_subgraph_sccs(&bad_nodes, adj).into();

    while let Some(comp) = worklist.pop_front() {
        let comp_set: BTreeSet<usize> = comp.iter().copied().collect();
        let has_valid_cycle = if fairness == FairnessMode::None {
            comp.iter()
                .any(|&u| adj[u].iter().any(|(_, v)| comp_set.contains(v)))
        } else {
            comp.len() >= 2
        };
        if !has_valid_cycle {
            continue;
        }

        let has_escape = comp
            .iter()
            .any(|&u| adj[u].iter().any(|(_, v)| !comp_set.contains(v)));

        match fairness {
            FairnessMode::None => {
                let entry = comp[0];
                let cycle_edges = extract_scc_covering_cycle(entry, &comp_set, adj);
                return Some(GraphLivenessWitness {
                    kind: if has_escape {
                        "LIVENESS_UNFAIR_CYCLE"
                    } else {
                        "LIVENESS_LIVELOCK"
                    },
                    entry,
                    bad_parent,
                    cycle_edges,
                });
            }
            FairnessMode::Weak => {
                // Continuously enabled fair actions = intersection of enabled_fair[u] over all u in comp
                let mut cont_enabled: Option<BTreeSet<String>> = None;
                for &u in &comp {
                    let u_acts = &enabled_fair[&u];
                    cont_enabled = Some(match cont_enabled {
                        None => u_acts.clone(),
                        Some(acc) => acc.intersection(u_acts).cloned().collect(),
                    });
                }
                let cont_enabled = cont_enabled.unwrap_or_default();

                // Fair actions executed along at least one internal edge (u -> v inside comp)
                let taken_inside = collect_taken_fair_actions(&comp, &comp_set, adj);

                let neglected = cont_enabled.difference(&taken_inside).next().is_some();
                if !neglected {
                    let entry = comp[0];
                    let cycle_edges = extract_scc_covering_cycle(entry, &comp_set, adj);
                    return Some(GraphLivenessWitness {
                        kind: if has_escape {
                            "LIVENESS_WF_VIOLATION"
                        } else {
                            "LIVENESS_LIVELOCK"
                        },
                        entry,
                        bad_parent,
                        cycle_edges,
                    });
                }
            }
            FairnessMode::Strong => {
                // Emerson-Lei Streett refinement for Strong Fairness:
                // Any fair action enabled at SOME u in comp must be taken inside comp;
                // otherwise no SF-fair infinite path can visit states enabling that neglected action.
                let mut enabled_somewhere = BTreeSet::new();
                for &u in &comp {
                    for a in &enabled_fair[&u] {
                        enabled_somewhere.insert(a.clone());
                    }
                }
                let taken_inside = collect_taken_fair_actions(&comp, &comp_set, adj);
                let neglected: BTreeSet<String> =
                    enabled_somewhere.difference(&taken_inside).cloned().collect();

                if neglected.is_empty() {
                    let entry = comp[0];
                    let cycle_edges = extract_scc_covering_cycle(entry, &comp_set, adj);
                    return Some(GraphLivenessWitness {
                        kind: if has_escape {
                            "LIVENESS_SF_VIOLATION"
                        } else {
                            "LIVENESS_LIVELOCK"
                        },
                        entry,
                        bad_parent,
                        cycle_edges,
                    });
                }

                // Prune states enabling any neglected fair action and recompute SCCs on remainder
                let remaining: Vec<usize> = comp
                    .iter()
                    .copied()
                    .filter(|u| enabled_fair[u].is_disjoint(&neglected))
                    .collect();
                if !remaining.is_empty() {
                    for sub_scc in compute_subgraph_sccs(&remaining, adj) {
                        worklist.push_back(sub_scc);
                    }
                }
            }
        }
    }

    None
}

pub(crate) fn compute_subgraph_sccs(nodes: &[usize], adj: &[Vec<(String, usize)>]) -> Vec<Vec<usize>> {
    let mut to_local: BTreeMap<usize, usize> = BTreeMap::new();
    for (loc, &orig) in nodes.iter().enumerate() {
        to_local.insert(orig, loc);
    }
    let mut sub_adj: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
    for (loc, &u) in nodes.iter().enumerate() {
        let mut nexts = BTreeSet::new();
        for (_, v) in &adj[u] {
            if let Some(&v_loc) = to_local.get(v) {
                nexts.insert(v_loc);
            }
        }
        sub_adj[loc] = nexts.into_iter().collect();
    }
    tarjan_sccs(nodes.len(), &sub_adj)
        .into_iter()
        .map(|comp_local| {
            let mut orig: Vec<usize> = comp_local.into_iter().map(|l| nodes[l]).collect();
            orig.sort_unstable();
            orig
        })
        .collect()
}

pub(crate) fn collect_taken_fair_actions(
    comp: &[usize],
    comp_set: &BTreeSet<usize>,
    adj: &[Vec<(String, usize)>],
) -> BTreeSet<String> {
    let mut taken = BTreeSet::new();
    for &u in comp {
        for (ev, v) in &adj[u] {
            if *v != u
                && comp_set.contains(v)
                && let Some(k) = fair_action_key(ev)
            {
                taken.insert(k);
            }
        }
    }
    taken
}

/// Summary of an `eventually` liveness property formally proven on the full reachable state graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ProvenLivenessSummary {
    pub property_id: String,
    pub business_description: String,
    pub fairness: FairnessMode,
    pub trigger_witnessed_states: usize,
}

/// Evaluate ALL declared `eventually` liveness properties on the complete BFS state graph,
/// returning both failing counterexamples and non-vacuously proven properties.
pub(crate) fn evaluate_all_liveness_properties(
    ir: &IrModule,
    states: &[MachineState],
    adj: &[Vec<(String, usize)>],
    parents: &BTreeMap<MachineState, (Option<MachineState>, String)>,
    default_fairness: FairnessMode,
) -> Result<(Vec<LivenessViolation>, Vec<ProvenLivenessSummary>), Diagnostic> {
    let mut violations = Vec::new();
    let mut proven = Vec::new();
    if states.is_empty() || ir.liveness.is_empty() {
        return Ok((violations, proven));
    }

    let n = states.len();
    let empty_locals = BTreeMap::new();

    for prop in &ir.liveness {
        let mut is_goal = vec![false; n];
        for (i, st) in states.iter().enumerate() {
            let v = eval_expr(
                &prop.goal,
                ir,
                &st.fields,
                &empty_locals,
                Some(&TypeExpr::Bool),
            )?;
            is_goal[i] = v == Value::Bool(true);
        }

        let mut starts = Vec::new();
        if let Some(trig) = &prop.trigger {
            for (i, st) in states.iter().enumerate() {
                if is_goal[i] {
                    continue;
                }
                let tv = eval_expr(
                    trig,
                    ir,
                    &st.fields,
                    &empty_locals,
                    Some(&TypeExpr::Bool),
                )?;
                if tv == Value::Bool(true) {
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
        if let Some(witness) =
            find_fair_liveness_counterexample(n, adj, &starts, &is_goal, fairness)
        {
            let stem =
                build_trigger_aware_stem(witness.entry, states, parents, &witness.bad_parent);
            let cycle = witness
                .cycle_edges
                .into_iter()
                .map(|(ev, target)| TraceStep {
                    event: ev,
                    state_summary: states[target].format_summary(),
                })
                .collect();
            violations.push(LivenessViolation {
                property_id: prop.id.clone(),
                business_description: prop.description.clone(),
                kind: witness.kind.to_string(),
                stem,
                cycle,
            });
        } else {
            proven.push(ProvenLivenessSummary {
                property_id: prop.id.clone(),
                business_description: prop.description.clone(),
                fairness,
                trigger_witnessed_states: starts.len(),
            });
        }
    }

    Ok((violations, proven))
}

/// Check whether every reachable dirty idle state (`field == true` at `Idle`) provably recovers
/// back to `field == false` at `Idle` under Strong Fairness (`SF`).
pub(crate) fn field_has_sf_cancel_recovery(
    states: &[MachineState],
    adj: &[Vec<(String, usize)>],
    field_name: &str,
) -> bool {
    let n = states.len();
    if n == 0 {
        return true;
    }
    let mut is_goal = vec![false; n];
    let mut starts = Vec::new();
    for (i, st) in states.iter().enumerate() {
        if !st.is_idle() {
            continue;
        }
        match st.fields.get(field_name) {
            Some(Value::Bool(false)) => is_goal[i] = true,
            Some(Value::Bool(true)) => starts.push(i),
            _ => {}
        }
    }
    if starts.is_empty() {
        return true;
    }
    find_fair_liveness_counterexample(n, adj, &starts, &is_goal, FairnessMode::Strong).is_none()
}

/// Check all declared `eventually` liveness properties on the complete BFS state graph.
pub(crate) fn check_liveness_properties(
    ir: &IrModule,
    states: &[MachineState],
    adj: &[Vec<(String, usize)>],
    parents: &BTreeMap<MachineState, (Option<MachineState>, String)>,
    default_fairness: FairnessMode,
) -> Result<Option<LivenessViolation>, Diagnostic> {
    let (mut violations, _) =
        evaluate_all_liveness_properties(ir, states, adj, parents, default_fairness)?;
    Ok(violations.drain(..).next())
}

pub(crate) type LivelockTrapScc = (Vec<usize>, Vec<(String, usize)>);

/// Detect inescapable multi-state non-terminal livelock traps (`|SCC| >= 2` with zero exit edges)
/// on an extracted state graph (strictly strengthens single-node `DEADLOCK` linting).
pub(crate) fn find_non_terminal_livelock_sccs(
    num_nodes: usize,
    adj: &[Vec<(String, usize)>],
    is_terminal: &[bool],
) -> Vec<LivelockTrapScc> {
    let mut simple_adj: Vec<Vec<usize>> = vec![Vec::new(); num_nodes];
    for (u, edges) in adj.iter().enumerate() {
        let mut nexts = BTreeSet::new();
        for (_, v) in edges {
            nexts.insert(*v);
        }
        simple_adj[u] = nexts.into_iter().collect();
    }

    let sccs = tarjan_sccs(num_nodes, &simple_adj);
    let mut traps = Vec::new();
    for comp in sccs {
        if comp.len() < 2 {
            continue;
        }
        let comp_set: BTreeSet<usize> = comp.iter().copied().collect();
        if comp.iter().any(|&u| is_terminal[u]) {
            continue;
        }
        let has_escape = comp
            .iter()
            .any(|&u| adj[u].iter().any(|(_, v)| !comp_set.contains(v)));
        if has_escape {
            continue;
        }
        let entry = comp[0];
        let cycle_edges = extract_cycle_edges(entry, &comp_set, adj);
        traps.push((comp, cycle_edges));
    }
    traps
}

fn build_trigger_aware_stem(
    entry: usize,
    states: &[MachineState],
    parents: &BTreeMap<MachineState, (Option<MachineState>, String)>,
    bad_parent: &BTreeMap<usize, (Option<usize>, String)>,
) -> Vec<TraceStep> {
    let mut suffix = Vec::new();
    let mut cur = entry;
    while let Some((Some(prev), ev)) = bad_parent.get(&cur) {
        suffix.push(TraceStep {
            event: ev.clone(),
            state_summary: states[cur].format_summary(),
        });
        cur = *prev;
    }
    suffix.reverse();
    let mut stem = reconstruct_trace(parents, &states[cur]);
    stem.extend(suffix);
    stem
}

/// Build a closed walk starting and ending at `entry` inside `comp` that covers all nodes of `comp`
/// (ensuring WF/SF lasso witnesses genuinely traverse every state in the counterexample SCC).
fn extract_scc_covering_cycle(
    entry: usize,
    comp: &BTreeSet<usize>,
    adj: &[Vec<(String, usize)>],
) -> Vec<(String, usize)> {
    if comp.len() <= 2 {
        return extract_cycle_edges(entry, comp, adj);
    }
    let mut visited = BTreeSet::new();
    visited.insert(entry);
    let mut cur = entry;
    let mut walk = Vec::new();
    for &target in comp {
        if visited.contains(&target) {
            continue;
        }
        if let Some(path) = shortest_path_in_scc(cur, target, comp, adj) {
            for (ev, next) in path {
                visited.insert(next);
                cur = next;
                walk.push((ev, next));
            }
        }
    }
    if cur != entry
        && let Some(back) = shortest_path_in_scc(cur, entry, comp, adj)
    {
        walk.extend(back);
    }
    if walk.is_empty() {
        return extract_cycle_edges(entry, comp, adj);
    }
    walk
}

fn shortest_path_in_scc(
    src: usize,
    dst: usize,
    comp: &BTreeSet<usize>,
    adj: &[Vec<(String, usize)>],
) -> Option<Vec<(String, usize)>> {
    let mut prev: BTreeMap<usize, (usize, String)> = BTreeMap::new();
    let mut q = VecDeque::new();
    q.push_back(src);
    let mut seen = BTreeSet::new();
    seen.insert(src);
    while let Some(u) = q.pop_front() {
        for (ev, v) in &adj[u] {
            if !comp.contains(v) {
                continue;
            }
            if *v == dst {
                let mut rev = vec![(ev.clone(), dst)];
                let mut cur = u;
                while cur != src {
                    let (p, pev) = prev.get(&cur)?;
                    rev.push((pev.clone(), cur));
                    cur = *p;
                }
                rev.reverse();
                return Some(rev);
            }
            if seen.insert(*v) {
                prev.insert(*v, (u, ev.clone()));
                q.push_back(*v);
            }
        }
    }
    None
}

/// Find a shortest non-empty cycle `entry -> ... -> entry` inside `comp`.
fn extract_cycle_edges(
    entry: usize,
    comp: &BTreeSet<usize>,
    adj: &[Vec<(String, usize)>],
) -> Vec<(String, usize)> {
    // Direct self-loop check first
    for (ev, v) in &adj[entry] {
        if *v == entry {
            return vec![(ev.clone(), entry)];
        }
    }
    if comp.len() < 2 {
        return Vec::new();
    }
    shortest_path_in_scc(entry, entry, comp, adj).unwrap_or_default()
}
