//! Native pure-Rust Tarjan SCC Liveness Verifier (`eventually` / `P ~> Q` Leads-To)
//! and multi-state `LIVELOCK_TRAP` SCC detector.
//!
//! 100% pure, zero-I/O, zero-dependency, iterative $O(V + E)$ Tarjan SCC (no stack overflow),
//! deterministic (`BTreeMap` / `BTreeSet` / sorted node indices).
//!
//! Soundness under Strong Fairness (`SF`, matching Anvil OSDI 2024 ESR & fault-tolerant protocols):
//! A finite reachable state graph satisfies `P ~> Q` under SF iff no state reachable from `P`
//! along `!Q`-paths can enter an inescapable bottom SCC (either a `!Q` deadlock sink or a
//! multi-state `!Q` livelock cycle with zero exit edges).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::ast::{Diagnostic, TypeExpr};
use crate::checker::{
    LivenessViolation, MachineState, TraceStep, Value, eval_expr, reconstruct_trace,
};
use crate::ir::IrModule;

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

/// Check all declared `eventually` liveness properties on the complete BFS state graph.
pub(crate) fn check_liveness_properties(
    ir: &IrModule,
    states: &[MachineState],
    adj: &[Vec<(String, usize)>],
    parents: &BTreeMap<MachineState, (Option<MachineState>, String)>,
) -> Result<Option<LivenessViolation>, Diagnostic> {
    if states.is_empty() || ir.liveness.is_empty() {
        return Ok(None);
    }

    let n = states.len();
    let empty_locals = BTreeMap::new();

    for prop in &ir.liveness {
        // 1. Evaluate goal Q across all reachable states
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

        // 2. Collect starting nodes (Init for `<> Q`, or all `P && !Q` states for `P ~> Q`)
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

        // 3. BFS restricted to `!Q` states reachable from `starts`
        let mut in_bad = vec![false; n];
        let mut bad_parent: BTreeMap<usize, (Option<usize>, String)> = BTreeMap::new();
        let mut q = VecDeque::new();
        for &s in &starts {
            if !in_bad[s] {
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

        // 4. Build induced subgraph over `bad_nodes` and run Tarjan SCC
        let bad_nodes: Vec<usize> = (0..n).filter(|&i| in_bad[i]).collect();
        let mut to_local: BTreeMap<usize, usize> = BTreeMap::new();
        for (loc, &orig) in bad_nodes.iter().enumerate() {
            to_local.insert(orig, loc);
        }
        let mut sub_adj: Vec<Vec<usize>> = vec![Vec::new(); bad_nodes.len()];
        for (loc, &u) in bad_nodes.iter().enumerate() {
            let mut nexts = BTreeSet::new();
            for (_, v) in &adj[u] {
                if let Some(&v_loc) = to_local.get(v) {
                    nexts.insert(v_loc);
                }
            }
            sub_adj[loc] = nexts.into_iter().collect();
        }

        let sccs = tarjan_sccs(bad_nodes.len(), &sub_adj);
        for comp_local in sccs {
            let comp_orig: BTreeSet<usize> =
                comp_local.iter().map(|&l| bad_nodes[l]).collect();

            // Check whether ANY edge in the FULL graph escapes `comp_orig`
            let mut has_escape = false;
            for &u in &comp_orig {
                for (_, v) in &adj[u] {
                    if !comp_orig.contains(v) {
                        has_escape = true;
                        break;
                    }
                }
                if has_escape {
                    break;
                }
            }
            if has_escape {
                continue;
            }

            // Found an inescapable bottom SCC in `!Q` reachable from `P`!
            let entry = *comp_orig.iter().next().unwrap();
            let stem = build_trigger_aware_stem(entry, states, parents, &bad_parent);
            let cycle = extract_cycle_in_scc(entry, &comp_orig, states, adj);
            let kind = if cycle.is_empty() {
                "LIVENESS_DEADLOCK".to_string()
            } else {
                "LIVENESS_LIVELOCK".to_string()
            };
            return Ok(Some(LivenessViolation {
                property_id: prop.id.clone(),
                business_description: prop.description.clone(),
                kind,
                stem,
                cycle,
            }));
        }
    }

    Ok(None)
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
    // Reconstruct path within `!Q` back to the triggering `start` state, then prepend BFS stem `Init -> start`.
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

fn extract_cycle_in_scc(
    entry: usize,
    comp: &BTreeSet<usize>,
    states: &[MachineState],
    adj: &[Vec<(String, usize)>],
) -> Vec<TraceStep> {
    let edges = extract_cycle_edges(entry, comp, adj);
    edges
        .into_iter()
        .map(|(ev, target)| TraceStep {
            event: ev,
            state_summary: states[target].format_summary(),
        })
        .collect()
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
    // BFS from entry's in-SCC neighbors to reach `entry` again
    let mut prev: BTreeMap<usize, (usize, String)> = BTreeMap::new();
    let mut q = VecDeque::new();
    for (ev, v) in &adj[entry] {
        if comp.contains(v) && !prev.contains_key(v) {
            prev.insert(*v, (entry, ev.clone()));
            q.push_back(*v);
        }
    }
    let mut found = false;
    while let Some(u) = q.pop_front() {
        for (ev, v) in &adj[u] {
            if !comp.contains(v) {
                continue;
            }
            if *v == entry {
                prev.insert(entry, (u, ev.clone()));
                found = true;
                break;
            }
            if !prev.contains_key(v) {
                prev.insert(*v, (u, ev.clone()));
                q.push_back(*v);
            }
        }
        if found {
            break;
        }
    }
    if !found {
        return Vec::new();
    }
    let mut rev = Vec::new();
    let mut cur = entry;
    let mut guard = 0usize;
    while let Some((p, ev)) = prev.get(&cur) {
        rev.push((ev.clone(), cur));
        cur = *p;
        guard += 1;
        if cur == entry || guard > comp.len() + 2 {
            break;
        }
    }
    rev.reverse();
    rev
}
