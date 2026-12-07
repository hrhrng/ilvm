//! Dual-Trace Hyperproperties Verifier (Self-Composition & Product-Automaton BFS).
//!
//! 100% pure, zero-I/O, zero-dependency, deterministic (`BTreeMap`/`BTreeSet`), `#![forbid(unsafe_code)]`.
//!
//! Supports three irreducible hyperproperties on `.ilvm` state machines:
//! 1. **Multi-Tenant Non-Interference (`check_non_interference`)**: high/secret/Tenant-B flows
//!    can never alter Tenant-A's observable projection or low-action enabledness.
//! 2. **Crash / Sleep Transparency (`check_crash_transparency`)**: crashing/sleeping at ANY
//!    reachable state (clearing `volatile_fields` while keeping durable state & Outbox frames)
//!    yields an observationally indistinguishable continuation under all future events.
//! 3. **Reference vs. Optimized Core Equivalence (`check_refinement_equivalence`)**: lock-step
//!    observational bisimulation between two `.ilvm` modules on shared `observable_fields`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::ast::Diagnostic;
use crate::checker::{
    CheckConfig, MachineState, TraceStep, Value, build_initial_state, check_module, json_esc,
    next_transitions,
};
use crate::ir::IrModule;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HyperConfig {
    pub max_states: usize,
    pub max_u64_bound: u64,
    pub max_concurrent_frames: usize,
}

impl Default for HyperConfig {
    fn default() -> Self {
        Self {
            max_states: 25_000,
            max_u64_bound: 4,
            max_concurrent_frames: 1,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HyperCounterexample {
    pub kind: String,
    pub description: String,
    pub left_trace: Vec<TraceStep>,
    pub right_trace: Vec<TraceStep>,
    pub left_obs: BTreeMap<String, Value>,
    pub right_obs: BTreeMap<String, Value>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HyperReport {
    pub mode: String,
    pub pairs_explored: usize,
    pub edges_explored: usize,
    pub violation: Option<HyperCounterexample>,
    pub truncated: bool,
}

impl HyperReport {
    pub fn is_ok(&self) -> bool {
        self.violation.is_none()
    }
}

fn project_obs(state: &MachineState, obs_fields: &[String]) -> BTreeMap<String, Value> {
    let mut out = BTreeMap::new();
    for f in obs_fields {
        if let Some(v) = state.fields.get(f) {
            out.insert(f.clone(), v.clone());
        }
    }
    out
}

fn validate_fields_exist(ir: &IrModule, fields: &[String], role: &str) -> Result<(), Diagnostic> {
    if fields.is_empty() {
        return Err(Diagnostic::new(
            None,
            "E_HYPER_EMPTY_FIELDS",
            format!("hyperproperty requires at least one {role} field"),
        ));
    }
    let known: BTreeSet<&str> = ir.fields.iter().map(|f| f.name.as_str()).collect();
    for f in fields {
        if !known.contains(f.as_str()) {
            return Err(Diagnostic::new(
                None,
                "E_HYPER_UNKNOWN_FIELD",
                format!(
                    "module '{}' has no state field '{f}' (specified as {role})",
                    ir.name
                ),
            ));
        }
    }
    Ok(())
}

fn is_high_event(ev: &str, state: &MachineState, high_flows: &BTreeSet<String>) -> bool {
    if let Some(rest) = ev
        .strip_prefix("concurrent call ")
        .or_else(|| ev.strip_prefix("call "))
        && let Some((fname, _)) = rest.split_once('(')
    {
        return high_flows.contains(fname);
    }
    if let Some(rest) = ev.strip_prefix('@')
        && let Some((cp_label, _)) = rest.split_once(' ')
    {
        let clean_cp = cp_label.split('[').next().unwrap_or(cp_label);
        return state
            .active_frames
            .iter()
            .any(|f| f.checkpoint == clean_cp && high_flows.contains(&f.flow));
    }
    false
}

/// Multi-Tenant Non-Interference via Self-Composition Product BFS.
///
/// Proves that executing any sequence of `high_flows` (Tenant B / secret) can never alter the
/// values of `observable_fields` (Tenant A / public) OR alter which low events are enabled.
pub fn check_non_interference(
    ir: &IrModule,
    observable_fields: &[String],
    high_flows: &[String],
    cfg: &HyperConfig,
) -> Result<HyperReport, Diagnostic> {
    validate_fields_exist(ir, observable_fields, "observable")?;
    let known_flows: BTreeSet<&str> = ir.flows.iter().map(|f| f.name.as_str()).collect();
    for hf in high_flows {
        if !known_flows.contains(hf.as_str()) {
            return Err(Diagnostic::new(
                None,
                "E_HYPER_UNKNOWN_FLOW",
                format!("module '{}' has no flow '{hf}' (specified as high)", ir.name),
            ));
        }
    }
    let high_set: BTreeSet<String> = high_flows.iter().cloned().collect();
    let init = build_initial_state(ir)?;
    let check_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: cfg.max_concurrent_frames,
        ..CheckConfig::default()
    };

    type Pair = (MachineState, MachineState);
    let start_pair: Pair = (init.clone(), init);

    let mut visited: BTreeSet<Pair> = BTreeSet::new();
    let mut parents: BTreeMap<Pair, (Option<Pair>, String, String)> = BTreeMap::new();
    let mut queue: VecDeque<Pair> = VecDeque::new();
    let mut edges_explored = 0usize;
    let mut truncated = false;

    visited.insert(start_pair.clone());
    parents.insert(start_pair.clone(), (None, "Init".to_string(), "Init".to_string()));
    queue.push_back(start_pair);

    while let Some(pair) = queue.pop_front() {
        if visited.len() >= cfg.max_states {
            truncated = true;
            break;
        }
        let (ref left, ref right) = pair;
        let left_steps = next_transitions(ir, left, &check_cfg)?;
        let right_steps = next_transitions(ir, right, &check_cfg)?;

        let mut left_low: BTreeMap<String, Vec<MachineState>> = BTreeMap::new();
        let mut right_low: BTreeMap<String, Vec<MachineState>> = BTreeMap::new();

        // 1. High steps on Left (Right stutters)
        for (ev, _, next_l) in left_steps {
            if is_high_event(&ev, left, &high_set) {
                edges_explored += 1;
                let obs_l = project_obs(&next_l, observable_fields);
                let obs_r = project_obs(right, observable_fields);
                if obs_l != obs_r {
                    let (mut lt, mut rt) = reconstruct_dual_traces(&parents, &pair);
                    lt.push(TraceStep {
                        event: ev.clone(),
                        state_summary: next_l.format_summary(),
                    });
                    rt.push(TraceStep {
                        event: "<stutter>".to_string(),
                        state_summary: right.format_summary(),
                    });
                    return Ok(HyperReport {
                        mode: "non-interference".to_string(),
                        pairs_explored: visited.len(),
                        edges_explored,
                        violation: Some(HyperCounterexample {
                            kind: "NON_INTERFERENCE_VIOLATION".to_string(),
                            description: format!(
                                "high event '{ev}' altered observable state: left={obs_l:?} != right={obs_r:?}"
                            ),
                            left_trace: lt,
                            right_trace: rt,
                            left_obs: obs_l,
                            right_obs: obs_r,
                        }),
                        truncated: false,
                    });
                }
                let next_pair = (next_l, right.clone());
                if !visited.contains(&next_pair) {
                    if visited.len() < cfg.max_states {
                        visited.insert(next_pair.clone());
                        parents.insert(
                            next_pair.clone(),
                            (Some(pair.clone()), ev, "<stutter>".to_string()),
                        );
                        queue.push_back(next_pair);
                    } else {
                        truncated = true;
                    }
                }
            } else {
                left_low.entry(ev).or_default().push(next_l);
            }
        }

        // 2. High steps on Right (Left stutters)
        for (ev, _, next_r) in right_steps {
            if is_high_event(&ev, right, &high_set) {
                edges_explored += 1;
                let obs_l = project_obs(left, observable_fields);
                let obs_r = project_obs(&next_r, observable_fields);
                if obs_l != obs_r {
                    let (mut lt, mut rt) = reconstruct_dual_traces(&parents, &pair);
                    lt.push(TraceStep {
                        event: "<stutter>".to_string(),
                        state_summary: left.format_summary(),
                    });
                    rt.push(TraceStep {
                        event: ev.clone(),
                        state_summary: next_r.format_summary(),
                    });
                    return Ok(HyperReport {
                        mode: "non-interference".to_string(),
                        pairs_explored: visited.len(),
                        edges_explored,
                        violation: Some(HyperCounterexample {
                            kind: "NON_INTERFERENCE_VIOLATION".to_string(),
                            description: format!(
                                "high event '{ev}' altered observable state: left={obs_l:?} != right={obs_r:?}"
                            ),
                            left_trace: lt,
                            right_trace: rt,
                            left_obs: obs_l,
                            right_obs: obs_r,
                        }),
                        truncated: false,
                    });
                }
                let next_pair = (left.clone(), next_r);
                if !visited.contains(&next_pair) {
                    if visited.len() < cfg.max_states {
                        visited.insert(next_pair.clone());
                        parents.insert(
                            next_pair.clone(),
                            (Some(pair.clone()), "<stutter>".to_string(), ev),
                        );
                        queue.push_back(next_pair);
                    } else {
                        truncated = true;
                    }
                }
            } else {
                right_low.entry(ev).or_default().push(next_r);
            }
        }

        // 3. Low steps must have identical enabledness AND matching observable outcomes
        let all_low_keys: BTreeSet<&String> =
            left_low.keys().chain(right_low.keys()).collect();
        for ev in all_low_keys {
            match (left_low.get(ev), right_low.get(ev)) {
                (Some(ls), Some(rs)) => {
                    for nl in ls {
                        for nr in rs {
                            edges_explored += 1;
                            let obs_l = project_obs(nl, observable_fields);
                            let obs_r = project_obs(nr, observable_fields);
                            if obs_l != obs_r {
                                let (mut lt, mut rt) = reconstruct_dual_traces(&parents, &pair);
                                lt.push(TraceStep {
                                    event: ev.clone(),
                                    state_summary: nl.format_summary(),
                                });
                                rt.push(TraceStep {
                                    event: ev.clone(),
                                    state_summary: nr.format_summary(),
                                });
                                return Ok(HyperReport {
                                    mode: "non-interference".to_string(),
                                    pairs_explored: visited.len(),
                                    edges_explored,
                                    violation: Some(HyperCounterexample {
                                        kind: "NON_INTERFERENCE_VIOLATION".to_string(),
                                        description: format!(
                                            "low event '{ev}' diverged on observable state after secret/high divergence: left={obs_l:?} != right={obs_r:?}"
                                        ),
                                        left_trace: lt,
                                        right_trace: rt,
                                        left_obs: obs_l,
                                        right_obs: obs_r,
                                    }),
                                    truncated: false,
                                });
                            }
                            let next_pair = (nl.clone(), nr.clone());
                            if !visited.contains(&next_pair) {
                                if visited.len() < cfg.max_states {
                                    visited.insert(next_pair.clone());
                                    parents.insert(
                                        next_pair.clone(),
                                        (Some(pair.clone()), ev.clone(), ev.clone()),
                                    );
                                    queue.push_back(next_pair);
                                } else {
                                    truncated = true;
                                }
                            }
                        }
                    }
                }
                (Some(_), None) | (None, Some(_)) => {
                    let (lt, rt) = reconstruct_dual_traces(&parents, &pair);
                    let side = if left_low.contains_key(ev) {
                        "left"
                    } else {
                        "right"
                    };
                    return Ok(HyperReport {
                        mode: "non-interference".to_string(),
                        pairs_explored: visited.len(),
                        edges_explored,
                        violation: Some(HyperCounterexample {
                            kind: "NON_INTERFERENCE_ENABLEDNESS_LEAK".to_string(),
                            description: format!(
                                "low event '{ev}' is enabled on {side} trace but blocked on peer trace (high-to-low control-flow leak)"
                            ),
                            left_trace: lt,
                            right_trace: rt,
                            left_obs: project_obs(left, observable_fields),
                            right_obs: project_obs(right, observable_fields),
                        }),
                        truncated: false,
                    });
                }
                (None, None) => {}
            }
        }
    }

    Ok(HyperReport {
        mode: "non-interference".to_string(),
        pairs_explored: visited.len(),
        edges_explored,
        violation: None,
        truncated,
    })
}

/// Crash / Sleep Transparency via Product-Automaton BFS.
///
/// From EVERY reachable state `s` (including mid-flight `@checkpoint` states), resetting
/// `volatile_fields` back to their `Init` values (modeling a process crash-restart or sleep/wake)
/// must yield a state `s_crashed` that is observationally bisimilar to `s` on `observable_fields`.
pub fn check_crash_transparency(
    ir: &IrModule,
    observable_fields: &[String],
    volatile_fields: &[String],
    cfg: &HyperConfig,
) -> Result<HyperReport, Diagnostic> {
    validate_fields_exist(ir, observable_fields, "observable")?;
    validate_fields_exist(ir, volatile_fields, "volatile")?;

    let init = build_initial_state(ir)?;
    let check_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: cfg.max_concurrent_frames,
        ..CheckConfig::default()
    };
    let base_report = check_module(ir, &check_cfg)?;

    type Pair = (MachineState, MachineState);
    let mut visited: BTreeSet<Pair> = BTreeSet::new();
    let mut parents: BTreeMap<Pair, (Option<Pair>, String, String)> = BTreeMap::new();
    let mut queue: VecDeque<Pair> = VecDeque::new();
    let mut edges_explored = 0usize;
    let mut truncated = base_report.truncated;

    // Seed product BFS with `(s, crash(s))` for every reachable state `s`
    for s in &base_report.reachable_states {
        let mut crashed = s.clone();
        for vf in volatile_fields {
            if let Some(init_val) = init.fields.get(vf) {
                crashed.fields.insert(vf.clone(), init_val.clone());
            }
        }
        let obs_live = project_obs(s, observable_fields);
        let obs_crashed = project_obs(&crashed, observable_fields);
        if obs_live != obs_crashed {
            return Ok(HyperReport {
                mode: "crash-transparency".to_string(),
                pairs_explored: visited.len() + 1,
                edges_explored,
                violation: Some(HyperCounterexample {
                    kind: "CRASH_TRANSPARENCY_VIOLATION".to_string(),
                    description: format!(
                        "crashing/wiping volatile fields immediately changed observable state: live={obs_live:?} != crashed={obs_crashed:?}"
                    ),
                    left_trace: vec![TraceStep {
                        event: "LiveState".to_string(),
                        state_summary: s.format_summary(),
                    }],
                    right_trace: vec![TraceStep {
                        event: "CrashReset(volatile)".to_string(),
                        state_summary: crashed.format_summary(),
                    }],
                    left_obs: obs_live,
                    right_obs: obs_crashed,
                }),
                truncated: false,
            });
        }
        if crashed == *s {
            continue;
        }
        let pair = (s.clone(), crashed);
        if visited.len() < cfg.max_states && visited.insert(pair.clone()) {
            parents.insert(
                pair.clone(),
                (
                    None,
                    "LiveState".to_string(),
                    "CrashReset(volatile)".to_string(),
                ),
            );
            queue.push_back(pair);
        }
    }

    // Lock-step equivalence check from all seeded `(live, crashed)` crash points
    while let Some(pair) = queue.pop_front() {
        if visited.len() >= cfg.max_states {
            truncated = true;
            break;
        }
        let (ref live, ref crashed) = pair;
        let live_steps = group_by_event(next_transitions(ir, live, &check_cfg)?);
        let crash_steps = group_by_event(next_transitions(ir, crashed, &check_cfg)?);
        let all_events: BTreeSet<&String> = live_steps.keys().chain(crash_steps.keys()).collect();

        for ev in all_events {
            match (live_steps.get(ev), crash_steps.get(ev)) {
                (Some(ls), Some(cs)) => {
                    for nl in ls {
                        for nc in cs {
                            edges_explored += 1;
                            let obs_l = project_obs(nl, observable_fields);
                            let obs_c = project_obs(nc, observable_fields);
                            if obs_l != obs_c {
                                let (mut lt, mut rt) = reconstruct_dual_traces(&parents, &pair);
                                lt.push(TraceStep {
                                    event: ev.clone(),
                                    state_summary: nl.format_summary(),
                                });
                                rt.push(TraceStep {
                                    event: ev.clone(),
                                    state_summary: nc.format_summary(),
                                });
                                return Ok(HyperReport {
                                    mode: "crash-transparency".to_string(),
                                    pairs_explored: visited.len(),
                                    edges_explored,
                                    violation: Some(HyperCounterexample {
                                        kind: "CRASH_TRANSPARENCY_VIOLATION".to_string(),
                                        description: format!(
                                            "post-crash continuation diverged on event '{ev}': live={obs_l:?} != crashed={obs_c:?}"
                                        ),
                                        left_trace: lt,
                                        right_trace: rt,
                                        left_obs: obs_l,
                                        right_obs: obs_c,
                                    }),
                                    truncated: false,
                                });
                            }
                            let next_pair = (nl.clone(), nc.clone());
                            if !visited.contains(&next_pair) {
                                if visited.len() < cfg.max_states {
                                    visited.insert(next_pair.clone());
                                    parents.insert(
                                        next_pair.clone(),
                                        (Some(pair.clone()), ev.clone(), ev.clone()),
                                    );
                                    queue.push_back(next_pair);
                                } else {
                                    truncated = true;
                                }
                            }
                        }
                    }
                }
                (Some(_), None) | (None, Some(_)) => {
                    let (lt, rt) = reconstruct_dual_traces(&parents, &pair);
                    let which = if live_steps.contains_key(ev) {
                        "live"
                    } else {
                        "crashed"
                    };
                    return Ok(HyperReport {
                        mode: "crash-transparency".to_string(),
                        pairs_explored: visited.len(),
                        edges_explored,
                        violation: Some(HyperCounterexample {
                            kind: "CRASH_TRANSPARENCY_ENABLEDNESS_DIVERGENCE".to_string(),
                            description: format!(
                                "event '{ev}' is enabled on {which} continuation after crash/sleep but not on peer"
                            ),
                            left_trace: lt,
                            right_trace: rt,
                            left_obs: project_obs(live, observable_fields),
                            right_obs: project_obs(crashed, observable_fields),
                        }),
                        truncated: false,
                    });
                }
                (None, None) => {}
            }
        }
    }

    Ok(HyperReport {
        mode: "crash-transparency".to_string(),
        pairs_explored: visited.len(),
        edges_explored,
        violation: None,
        truncated,
    })
}

/// Reference vs. Optimized Core Equivalence (Observational Bisimulation BFS).
///
/// Verifies that `ref_ir` and `opt_ir` exhibit identical external event enabledness and
/// identical `observable_fields` projections across all reachable lock-step executions.
pub fn check_refinement_equivalence(
    ref_ir: &IrModule,
    opt_ir: &IrModule,
    observable_fields: &[String],
    cfg: &HyperConfig,
) -> Result<HyperReport, Diagnostic> {
    validate_fields_exist(ref_ir, observable_fields, "observable (reference)")?;
    validate_fields_exist(opt_ir, observable_fields, "observable (optimized)")?;

    let init_ref = build_initial_state(ref_ir)?;
    let init_opt = build_initial_state(opt_ir)?;
    let obs_l0 = project_obs(&init_ref, observable_fields);
    let obs_r0 = project_obs(&init_opt, observable_fields);
    if obs_l0 != obs_r0 {
        return Ok(HyperReport {
            mode: "equivalence".to_string(),
            pairs_explored: 1,
            edges_explored: 0,
            violation: Some(HyperCounterexample {
                kind: "EQUIVALENCE_OBSERVATION_DIVERGENCE".to_string(),
                description: format!(
                    "initial observable states differ: ref={obs_l0:?} != opt={obs_r0:?}"
                ),
                left_trace: vec![TraceStep {
                    event: "Init(ref)".to_string(),
                    state_summary: init_ref.format_summary(),
                }],
                right_trace: vec![TraceStep {
                    event: "Init(opt)".to_string(),
                    state_summary: init_opt.format_summary(),
                }],
                left_obs: obs_l0,
                right_obs: obs_r0,
            }),
            truncated: false,
        });
    }

    let check_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: cfg.max_concurrent_frames,
        ..CheckConfig::default()
    };

    type Pair = (MachineState, MachineState);
    let start_pair: Pair = (init_ref, init_opt);
    let mut visited: BTreeSet<Pair> = BTreeSet::new();
    let mut parents: BTreeMap<Pair, (Option<Pair>, String, String)> = BTreeMap::new();
    let mut queue: VecDeque<Pair> = VecDeque::new();
    let mut edges_explored = 0usize;
    let mut truncated = false;

    visited.insert(start_pair.clone());
    parents.insert(
        start_pair.clone(),
        (None, "Init(ref)".to_string(), "Init(opt)".to_string()),
    );
    queue.push_back(start_pair);

    while let Some(pair) = queue.pop_front() {
        if visited.len() >= cfg.max_states {
            truncated = true;
            break;
        }
        let (ref s_ref, ref s_opt) = pair;
        let ref_steps = group_by_event(next_transitions(ref_ir, s_ref, &check_cfg)?);
        let opt_steps = group_by_event(next_transitions(opt_ir, s_opt, &check_cfg)?);
        let all_events: BTreeSet<&String> = ref_steps.keys().chain(opt_steps.keys()).collect();

        for ev in all_events {
            match (ref_steps.get(ev), opt_steps.get(ev)) {
                (Some(rs), Some(os)) => {
                    for nr in rs {
                        for no in os {
                            edges_explored += 1;
                            let obs_r = project_obs(nr, observable_fields);
                            let obs_o = project_obs(no, observable_fields);
                            if obs_r != obs_o {
                                let (mut lt, mut rt) = reconstruct_dual_traces(&parents, &pair);
                                lt.push(TraceStep {
                                    event: ev.clone(),
                                    state_summary: nr.format_summary(),
                                });
                                rt.push(TraceStep {
                                    event: ev.clone(),
                                    state_summary: no.format_summary(),
                                });
                                return Ok(HyperReport {
                                    mode: "equivalence".to_string(),
                                    pairs_explored: visited.len(),
                                    edges_explored,
                                    violation: Some(HyperCounterexample {
                                        kind: "EQUIVALENCE_OBSERVATION_DIVERGENCE".to_string(),
                                        description: format!(
                                            "observable divergence on '{ev}': ref={obs_r:?} != opt={obs_o:?}"
                                        ),
                                        left_trace: lt,
                                        right_trace: rt,
                                        left_obs: obs_r,
                                        right_obs: obs_o,
                                    }),
                                    truncated: false,
                                });
                            }
                            let next_pair = (nr.clone(), no.clone());
                            if !visited.contains(&next_pair) {
                                if visited.len() < cfg.max_states {
                                    visited.insert(next_pair.clone());
                                    parents.insert(
                                        next_pair.clone(),
                                        (Some(pair.clone()), ev.clone(), ev.clone()),
                                    );
                                    queue.push_back(next_pair);
                                } else {
                                    truncated = true;
                                }
                            }
                        }
                    }
                }
                (Some(_), None) | (None, Some(_)) => {
                    let (lt, rt) = reconstruct_dual_traces(&parents, &pair);
                    let only_in = if ref_steps.contains_key(ev) {
                        format!("reference '{}'", ref_ir.name)
                    } else {
                        format!("optimized '{}'", opt_ir.name)
                    };
                    return Ok(HyperReport {
                        mode: "equivalence".to_string(),
                        pairs_explored: visited.len(),
                        edges_explored,
                        violation: Some(HyperCounterexample {
                            kind: "EQUIVALENCE_ENABLEDNESS_DIVERGENCE".to_string(),
                            description: format!(
                                "event '{ev}' is enabled in {only_in} but absent in peer model"
                            ),
                            left_trace: lt,
                            right_trace: rt,
                            left_obs: project_obs(s_ref, observable_fields),
                            right_obs: project_obs(s_opt, observable_fields),
                        }),
                        truncated: false,
                    });
                }
                (None, None) => {}
            }
        }
    }

    Ok(HyperReport {
        mode: "equivalence".to_string(),
        pairs_explored: visited.len(),
        edges_explored,
        violation: None,
        truncated,
    })
}

fn group_by_event(
    steps: Vec<crate::checker::TransitionStep>,
) -> BTreeMap<String, Vec<MachineState>> {
    let mut map: BTreeMap<String, Vec<MachineState>> = BTreeMap::new();
    for (ev, _, st) in steps {
        map.entry(ev).or_default().push(st);
    }
    map
}

type StatePair = (MachineState, MachineState);
type DualParents = BTreeMap<StatePair, (Option<StatePair>, String, String)>;

fn reconstruct_dual_traces(
    parents: &DualParents,
    target: &StatePair,
) -> (Vec<TraceStep>, Vec<TraceStep>) {
    let mut rev_l = Vec::new();
    let mut rev_r = Vec::new();
    let mut cur = target.clone();
    while let Some((parent, ev_l, ev_r)) = parents.get(&cur) {
        rev_l.push(TraceStep {
            event: ev_l.clone(),
            state_summary: cur.0.format_summary(),
        });
        rev_r.push(TraceStep {
            event: ev_r.clone(),
            state_summary: cur.1.format_summary(),
        });
        match parent {
            Some(p) => cur = p.clone(),
            None => break,
        }
    }
    rev_l.reverse();
    rev_r.reverse();
    (rev_l, rev_r)
}

pub fn format_hyper_report_json(report: &HyperReport) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!(
        "  \"status\": \"{}\",\n",
        if report.is_ok() { "OK" } else { "FAIL" }
    ));
    out.push_str(&format!("  \"mode\": \"{}\",\n", json_esc(&report.mode)));
    out.push_str(&format!(
        "  \"pairs_explored\": {},\n",
        report.pairs_explored
    ));
    out.push_str(&format!(
        "  \"edges_explored\": {},\n",
        report.edges_explored
    ));
    out.push_str(&format!("  \"truncated\": {},\n", report.truncated));
    if let Some(cex) = &report.violation {
        out.push_str("  \"violation\": {\n");
        out.push_str(&format!("    \"kind\": \"{}\",\n", json_esc(&cex.kind)));
        out.push_str(&format!(
            "    \"description\": \"{}\",\n",
            json_esc(&cex.description)
        ));
        out.push_str(&format!(
            "    \"left_trace_len\": {},\n",
            cex.left_trace.len()
        ));
        out.push_str(&format!(
            "    \"right_trace_len\": {}\n",
            cex.right_trace.len()
        ));
        out.push_str("  }\n");
    } else {
        out.push_str("  \"violation\": null\n");
    }
    out.push_str("}\n");
    out
}
