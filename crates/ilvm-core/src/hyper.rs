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

use crate::ast::{Diagnostic, Expr, TypeExpr};
use crate::checker::{
    CheckConfig, MachineState, TraceStep, Value, build_initial_state, check_all_invariants,
    check_module, eval_expr, json_esc, next_transitions, next_transitions_classified,
};
use crate::ir::IrModule;
use crate::parser::parse_standalone_expr;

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

// ---------------------------------------------------------------------------
// v0.5 Relational Translation Validation (`INV-ILVM-35`):
// Typed `EquivLens`, Stutter-Invariant Bisimulation (`--mode bisim`), and
// Abadi-Lamport Refinement + Happy-Path Bisimulation (`--mode refine`).
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum EquivalenceMode {
    /// Weak / stutter-invariant observational bisimulation (`M1 ≈_L M2`).
    #[default]
    Bisim,
    /// Abadi-Lamport refinement + happy-path bisimulation:
    /// `M2 ⊑_L M1 ∧ M2^ok ≈_L M1^ok` (proves refactors / ADT folding / bugfixes preserve
    /// 100% happy-path behavior while strictly eliminating torn/fault states).
    Refine,
}

impl EquivalenceMode {
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "bisim" | "bisimulation" | "strict" | "equiv" | "equivalence" => Some(Self::Bisim),
            "refine" | "refinement" => Some(Self::Refine),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Bisim => "bisim",
            Self::Refine => "refine",
        }
    }
}

/// Typed observational & event mapping lens `L = (pi_obs, rho_ev)` between two `IrModule`s
/// (same-language refactor/optimization, ADT folding, or cross-language Parallel-Ship migration).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EquivLens {
    /// Maps left observable field name -> right observable field name.
    /// If both `field_map` and `right_projections` are empty, auto-intersects shared fields.
    pub field_map: BTreeMap<String, String>,
    /// Maps left flow name -> right flow name (identity if absent).
    pub flow_map: BTreeMap<String, String>,
    /// Maps left enum variant name -> right enum variant name (identity if absent).
    pub variant_map: BTreeMap<String, String>,
    /// Expression-based refinement mapping `left_field_name -> right_expr_source`
    /// (e.g., `has_a => "mode == Mode::Active"` for ADT folding proofs).
    pub right_projections: BTreeMap<String, String>,
    /// When `true` (default), collapses internal silent τ-steps between observable `Idle`
    /// boundaries (Lamport stutter-invariance) so step-granularity differences do not cause
    /// spurious mismatches.
    pub stutter_invariant: bool,
    pub mode: EquivalenceMode,
}

impl Default for EquivLens {
    fn default() -> Self {
        Self {
            field_map: BTreeMap::new(),
            flow_map: BTreeMap::new(),
            variant_map: BTreeMap::new(),
            right_projections: BTreeMap::new(),
            stutter_invariant: true,
            mode: EquivalenceMode::Bisim,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LensEquivalenceReport {
    pub hyper: HyperReport,
    pub equiv_mode: EquivalenceMode,
    pub stutter_invariant: bool,
    pub observable_keys: Vec<String>,
    pub left_idle_obs_states: usize,
    pub right_idle_obs_states: usize,
    /// Observable states reachable in `left` (old) that were provably eliminated in `right` (new).
    pub eliminated_fault_states: Vec<String>,
    /// Observable states reachable in `right` (new) that were not reachable in `left` (old).
    pub newly_introduced_states: Vec<String>,
}

impl LensEquivalenceReport {
    pub fn is_ok(&self) -> bool {
        self.hyper.is_ok()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum MacroOutcomeClass {
    Happy,
    Fault,
}

impl MacroOutcomeClass {
    fn as_str(self) -> &'static str {
        match self {
            Self::Happy => "Ok",
            Self::Fault => "Fault",
        }
    }
}

/// Verify relational equivalence or Abadi-Lamport refinement between `left_ir` (reference/old `M1`)
/// and `right_ir` (candidate/new `M2`) under typed `EquivLens`.
pub fn check_equivalence_with_lens(
    left_ir: &IrModule,
    right_ir: &IrModule,
    lens: &EquivLens,
    cfg: &HyperConfig,
) -> Result<LensEquivalenceReport, Diagnostic> {
    // 1. Validate & compile observable lens entries (Fail-Closed on unknown fields or bad exprs).
    let left_known: BTreeSet<&str> = left_ir.fields.iter().map(|f| f.name.as_str()).collect();
    let right_known: BTreeSet<&str> = right_ir.fields.iter().map(|f| f.name.as_str()).collect();

    let mut effective_field_map = lens.field_map.clone();
    if effective_field_map.is_empty() && lens.right_projections.is_empty() {
        for f in &left_ir.fields {
            if right_known.contains(f.name.as_str()) {
                effective_field_map.insert(f.name.clone(), f.name.clone());
            }
        }
    }
    if effective_field_map.is_empty() && lens.right_projections.is_empty() {
        return Err(Diagnostic::new(
            None,
            "E_LENS_EMPTY_OBS",
            format!(
                "no shared observable fields between '{}' and '{}'; supply --map or --proj",
                left_ir.name, right_ir.name
            ),
        ));
    }

    for (lf, rf) in &effective_field_map {
        if !left_known.contains(lf.as_str()) {
            return Err(Diagnostic::new(
                None,
                "E_LENS_UNKNOWN_LEFT_FIELD",
                format!("lens references unknown left field '{lf}' on '{}'", left_ir.name),
            ));
        }
        if !right_known.contains(rf.as_str()) {
            return Err(Diagnostic::new(
                None,
                "E_LENS_UNKNOWN_RIGHT_FIELD",
                format!(
                    "lens references unknown right field '{rf}' on '{}'",
                    right_ir.name
                ),
            ));
        }
    }

    let mut compiled_right_projs: BTreeMap<String, Expr> = BTreeMap::new();
    for (lf, expr_src) in &lens.right_projections {
        if !left_known.contains(lf.as_str()) {
            return Err(Diagnostic::new(
                None,
                "E_LENS_UNKNOWN_LEFT_FIELD",
                format!(
                    "projection lens references unknown left field '{lf}' on '{}'",
                    left_ir.name
                ),
            ));
        }
        let parsed = parse_standalone_expr(expr_src).map_err(|d| {
            Diagnostic::new(
                None,
                "E_LENS_PROJ_SYNTAX",
                format!("invalid right projection expression for '{lf}' (`{expr_src}`): {d}"),
            )
        })?;
        compiled_right_projs.insert(lf.clone(), parsed);
    }

    let mut observable_keys: Vec<String> = effective_field_map
        .keys()
        .chain(compiled_right_projs.keys())
        .cloned()
        .collect();
    observable_keys.sort();
    observable_keys.dedup();

    // 2. Project initial states and verify initial observational equivalence.
    let init_left = build_initial_state(left_ir)?;
    let init_right = build_initial_state(right_ir)?;
    let obs_l0 = project_left_obs(&init_left, &observable_keys, &lens.variant_map);
    let obs_r0 = project_right_obs(
        right_ir,
        &init_right,
        &observable_keys,
        &effective_field_map,
        &compiled_right_projs,
    )?;

    let check_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: cfg.max_concurrent_frames,
        ..CheckConfig::default()
    };

    // Reachable observable Idle state sets (for eliminated-fault / newly-introduced reporting).
    let left_obs_set = collect_reachable_idle_obs(
        left_ir,
        &check_cfg,
        |st| Ok(project_left_obs(st, &observable_keys, &lens.variant_map)),
    )?;
    let right_obs_set = collect_reachable_idle_obs(right_ir, &check_cfg, |st| {
        project_right_obs(
            right_ir,
            st,
            &observable_keys,
            &effective_field_map,
            &compiled_right_projs,
        )
    })?;

    let eliminated_fault_states: Vec<String> = left_obs_set
        .difference(&right_obs_set)
        .map(format_obs_map)
        .collect();
    let newly_introduced_states: Vec<String> = right_obs_set
        .difference(&left_obs_set)
        .map(format_obs_map)
        .collect();

    let mode_label = format!(
        "lens-{}",
        if lens.stutter_invariant {
            format!("{}-stutter", lens.mode.as_str())
        } else {
            lens.mode.as_str().to_string()
        }
    );

    if obs_l0 != obs_r0 {
        return Ok(LensEquivalenceReport {
            hyper: HyperReport {
                mode: mode_label,
                pairs_explored: 1,
                edges_explored: 0,
                violation: Some(HyperCounterexample {
                    kind: "EQUIVALENCE_INITIAL_DIVERGENCE".to_string(),
                    description: format!(
                        "initial observable states differ under EquivLens: left={{{}}} != right={{{}}}",
                        format_obs_map(&obs_l0),
                        format_obs_map(&obs_r0)
                    ),
                    left_trace: vec![TraceStep {
                        event: "Init(left)".to_string(),
                        state_summary: init_left.format_summary(),
                    }],
                    right_trace: vec![TraceStep {
                        event: "Init(right)".to_string(),
                        state_summary: init_right.format_summary(),
                    }],
                    left_obs: obs_l0,
                    right_obs: obs_r0,
                }),
                truncated: false,
            },
            equiv_mode: lens.mode,
            stutter_invariant: lens.stutter_invariant,
            observable_keys,
            left_idle_obs_states: left_obs_set.len(),
            right_idle_obs_states: right_obs_set.len(),
            eliminated_fault_states,
            newly_introduced_states,
        });
    }

    // 3. Product-Automaton BFS over Idle-to-Idle macro-steps (with τ-closure when stutter_invariant)
    //    or lock-step transitions (when !stutter_invariant).
    let start_pair: StatePair = (init_left, init_right);
    let mut visited: BTreeSet<StatePair> = BTreeSet::new();
    let mut parents: DualParents = BTreeMap::new();
    let mut queue: VecDeque<StatePair> = VecDeque::new();
    let mut edges_explored = 0usize;
    let mut truncated = false;

    visited.insert(start_pair.clone());
    parents.insert(
        start_pair.clone(),
        (None, "Init(left)".to_string(), "Init(right)".to_string()),
    );
    queue.push_back(start_pair);

    while let Some(pair) = queue.pop_front() {
        if visited.len() >= cfg.max_states {
            truncated = true;
            break;
        }
        let (ref s_left, ref s_right) = pair;

        let left_moves = compute_lens_moves(
            left_ir,
            s_left,
            &check_cfg,
            &lens.flow_map,
            true,
            lens.stutter_invariant,
        )?;
        let right_moves = compute_lens_moves(
            right_ir,
            s_right,
            &check_cfg,
            &lens.flow_map,
            false,
            lens.stutter_invariant,
        )?;

        let all_keys: BTreeSet<(String, MacroOutcomeClass)> = left_moves
            .keys()
            .chain(right_moves.keys())
            .cloned()
            .collect();

        for (ev_name, outcome_class) in all_keys {
            let key = (ev_name.clone(), outcome_class);
            let l_succs = left_moves.get(&key);
            let r_succs = right_moves.get(&key);

            // Precompute observable projections for both successor sets.
            let mut l_proj: Vec<(&MachineState, BTreeMap<String, Value>)> = Vec::new();
            if let Some(ls) = l_succs {
                for st in ls {
                    l_proj.push((st, project_left_obs(st, &observable_keys, &lens.variant_map)));
                }
            }
            let mut r_proj: Vec<(&MachineState, BTreeMap<String, Value>)> = Vec::new();
            if let Some(rs) = r_succs {
                for st in rs {
                    let obs = project_right_obs(
                        right_ir,
                        st,
                        &observable_keys,
                        &effective_field_map,
                        &compiled_right_projs,
                    )?;
                    r_proj.push((st, obs));
                }
            }

            // Direction R -> L (required in BOTH `Bisim` and `Refine`: every behavior of `right`
            // must be simulated by `left`!).
            // In `Refine` mode, a `right` Fault move may also be matched by a `left` Fault OR Happy
            // move on the same flow if `right` cleanly recovers to an observable state already
            // allowed by `left` on that flow.
            let l_alt_proj: Vec<(&MachineState, BTreeMap<String, Value>)> =
                if lens.mode == EquivalenceMode::Refine && outcome_class == MacroOutcomeClass::Fault
                {
                    let alt_key = (ev_name.clone(), MacroOutcomeClass::Happy);
                    left_moves
                        .get(&alt_key)
                        .map(|ls| {
                            ls.iter()
                                .map(|st| {
                                    (st, project_left_obs(st, &observable_keys, &lens.variant_map))
                                })
                                .collect()
                        })
                        .unwrap_or_default()
                } else {
                    Vec::new()
                };

            let left_obs_now = project_left_obs(s_left, &observable_keys, &lens.variant_map);
            for (r_next, r_obs) in &r_proj {
                let mut matched_left: Vec<&MachineState> = l_proj
                    .iter()
                    .chain(l_alt_proj.iter())
                    .filter(|(_, lo)| lo == r_obs)
                    .map(|(st, _)| *st)
                    .collect();

                // In Abadi-Lamport refinement (`[N]_v` stutter closure), if `left` already has
                // a Fault branch on this flow (`!l_proj.is_empty()`) and `right` refines that
                // fault from a torn/partial state into a clean atomic rollback (`r_obs == obs(s_left)`),
                // then staying at `s_left` is a valid stutter-simulation step.
                if matched_left.is_empty()
                    && lens.mode == EquivalenceMode::Refine
                    && outcome_class == MacroOutcomeClass::Fault
                    && !l_proj.is_empty()
                    && r_obs == &left_obs_now
                {
                    matched_left.push(s_left);
                }

                if matched_left.is_empty() {
                    let (mut lt, mut rt) = reconstruct_dual_traces(&parents, &pair);
                    let ev_label = format!("{ev_name} [{}]", outcome_class.as_str());
                    rt.push(TraceStep {
                        event: ev_label.clone(),
                        state_summary: r_next.format_summary(),
                    });
                    let kind = if lens.mode == EquivalenceMode::Refine
                        && outcome_class == MacroOutcomeClass::Happy
                    {
                        "REFINEMENT_HAPPY_PATH_DIVERGENCE"
                    } else if lens.mode == EquivalenceMode::Refine {
                        "REFINEMENT_UNALLOWED_BEHAVIOR"
                    } else if l_proj.is_empty() {
                        "EQUIVALENCE_ENABLEDNESS_DIVERGENCE"
                    } else {
                        "EQUIVALENCE_OBSERVATION_DIVERGENCE"
                    };
                    if let Some((sample_l, _)) = l_proj.first() {
                        lt.push(TraceStep {
                            event: ev_label.clone(),
                            state_summary: sample_l.format_summary(),
                        });
                    }
                    return Ok(LensEquivalenceReport {
                        hyper: HyperReport {
                            mode: mode_label,
                            pairs_explored: visited.len(),
                            edges_explored,
                            violation: Some(HyperCounterexample {
                                kind: kind.to_string(),
                                description: format!(
                                    "right '{}' reached unmatched observable state {{{}}} on `{ev_label}` (not simulated by left '{}')",
                                    right_ir.name,
                                    format_obs_map(r_obs),
                                    left_ir.name
                                ),
                                left_trace: lt,
                                right_trace: rt,
                                left_obs: left_obs_now,
                                right_obs: r_obs.clone(),
                            }),
                            truncated: false,
                        },
                        equiv_mode: lens.mode,
                        stutter_invariant: lens.stutter_invariant,
                        observable_keys,
                        left_idle_obs_states: left_obs_set.len(),
                        right_idle_obs_states: right_obs_set.len(),
                        eliminated_fault_states,
                        newly_introduced_states,
                    });
                }

                for l_next in matched_left {
                    edges_explored += 1;
                    let next_pair = (l_next.clone(), (*r_next).clone());
                    if !visited.contains(&next_pair) {
                        if visited.len() < cfg.max_states {
                            visited.insert(next_pair.clone());
                            let ev_label = format!("{ev_name} [{}]", outcome_class.as_str());
                            parents.insert(
                                next_pair.clone(),
                                (Some(pair.clone()), ev_label.clone(), ev_label),
                            );
                            queue.push_back(next_pair);
                        } else {
                            truncated = true;
                        }
                    }
                }
            }

            // Direction L -> R:
            // - Required for ALL moves in `Bisim` mode (`M1 ≈_L M2`);
            // - Required for `Happy` moves in `Refine` mode (`M2^ok ≈_L M1^ok`),
            //   while `Fault` moves in `left` are permitted to be eliminated in `right`!
            let require_left_to_right = match lens.mode {
                EquivalenceMode::Bisim => true,
                EquivalenceMode::Refine => outcome_class == MacroOutcomeClass::Happy,
            };

            if require_left_to_right {
                for (l_next, l_obs) in &l_proj {
                    let matched_right: Vec<&MachineState> = r_proj
                        .iter()
                        .filter(|(_, ro)| ro == l_obs)
                        .map(|(st, _)| *st)
                        .collect();

                    if matched_right.is_empty() {
                        let (mut lt, mut rt) = reconstruct_dual_traces(&parents, &pair);
                        let ev_label = format!("{ev_name} [{}]", outcome_class.as_str());
                        lt.push(TraceStep {
                            event: ev_label.clone(),
                            state_summary: l_next.format_summary(),
                        });
                        if let Some((sample_r, _)) = r_proj.first() {
                            rt.push(TraceStep {
                                event: ev_label.clone(),
                                state_summary: sample_r.format_summary(),
                            });
                        }
                        let right_obs_now = project_right_obs(
                            right_ir,
                            s_right,
                            &observable_keys,
                            &effective_field_map,
                            &compiled_right_projs,
                        )?;
                        let kind = if lens.mode == EquivalenceMode::Refine {
                            "REFINEMENT_HAPPY_PATH_DIVERGENCE"
                        } else if r_proj.is_empty() {
                            "EQUIVALENCE_ENABLEDNESS_DIVERGENCE"
                        } else {
                            "EQUIVALENCE_OBSERVATION_DIVERGENCE"
                        };
                        return Ok(LensEquivalenceReport {
                            hyper: HyperReport {
                                mode: mode_label,
                                pairs_explored: visited.len(),
                                edges_explored,
                                violation: Some(HyperCounterexample {
                                    kind: kind.to_string(),
                                    description: format!(
                                        "left '{}' reached observable state {{{}}} on `{ev_label}` missing in right '{}'",
                                        left_ir.name,
                                        format_obs_map(l_obs),
                                        right_ir.name
                                    ),
                                    left_trace: lt,
                                    right_trace: rt,
                                    left_obs: l_obs.clone(),
                                    right_obs: right_obs_now,
                                }),
                                truncated: false,
                            },
                            equiv_mode: lens.mode,
                            stutter_invariant: lens.stutter_invariant,
                            observable_keys,
                            left_idle_obs_states: left_obs_set.len(),
                            right_idle_obs_states: right_obs_set.len(),
                            eliminated_fault_states,
                            newly_introduced_states,
                        });
                    }

                    for r_next in matched_right {
                        edges_explored += 1;
                        let next_pair = ((*l_next).clone(), r_next.clone());
                        if !visited.contains(&next_pair) {
                            if visited.len() < cfg.max_states {
                                visited.insert(next_pair.clone());
                                let ev_label = format!("{ev_name} [{}]", outcome_class.as_str());
                                parents.insert(
                                    next_pair.clone(),
                                    (Some(pair.clone()), ev_label.clone(), ev_label),
                                );
                                queue.push_back(next_pair);
                            } else {
                                truncated = true;
                            }
                        }
                    }
                }
            }
        }
    }

    Ok(LensEquivalenceReport {
        hyper: HyperReport {
            mode: mode_label,
            pairs_explored: visited.len(),
            edges_explored,
            violation: None,
            truncated,
        },
        equiv_mode: lens.mode,
        stutter_invariant: lens.stutter_invariant,
        observable_keys,
        left_idle_obs_states: left_obs_set.len(),
        right_idle_obs_states: right_obs_set.len(),
        eliminated_fault_states,
        newly_introduced_states,
    })
}

fn normalize_value_for_lens(v: &Value, variant_map: &BTreeMap<String, String>) -> Value {
    match v {
        Value::Enum { variant, .. } => {
            let mapped = variant_map
                .get(variant)
                .cloned()
                .unwrap_or_else(|| variant.clone());
            // Normalize enum type name so cross-language enums with identical variant names compare equal.
            Value::Enum {
                enum_name: "_".to_string(),
                variant: mapped,
            }
        }
        Value::Some(inner) => Value::Some(Box::new(normalize_value_for_lens(inner, variant_map))),
        Value::Secret(inner) => {
            Value::Secret(Box::new(normalize_value_for_lens(inner, variant_map)))
        }
        Value::Set(elems) => Value::Set(
            elems
                .iter()
                .map(|e| normalize_value_for_lens(e, variant_map))
                .collect(),
        ),
        Value::Map(entries) => Value::Map(
            entries
                .iter()
                .map(|(k, val)| {
                    (
                        normalize_value_for_lens(k, variant_map),
                        normalize_value_for_lens(val, variant_map),
                    )
                })
                .collect(),
        ),
        other => other.clone(),
    }
}

fn project_left_obs(
    state: &MachineState,
    obs_keys: &[String],
    variant_map: &BTreeMap<String, String>,
) -> BTreeMap<String, Value> {
    let mut out = BTreeMap::new();
    for k in obs_keys {
        if let Some(v) = state.fields.get(k) {
            out.insert(k.clone(), normalize_value_for_lens(v, variant_map));
        }
    }
    out
}

fn project_right_obs(
    right_ir: &IrModule,
    state: &MachineState,
    obs_keys: &[String],
    field_map: &BTreeMap<String, String>,
    compiled_projs: &BTreeMap<String, Expr>,
) -> Result<BTreeMap<String, Value>, Diagnostic> {
    let empty_variant_map = BTreeMap::new();
    let empty_locals = BTreeMap::new();
    let mut out = BTreeMap::new();
    for k in obs_keys {
        if let Some(expr) = compiled_projs.get(k) {
            let v = eval_expr(expr, right_ir, &state.fields, &empty_locals, None)?;
            out.insert(k.clone(), normalize_value_for_lens(&v, &empty_variant_map));
        } else if let Some(rf) = field_map.get(k)
            && let Some(v) = state.fields.get(rf)
        {
            out.insert(k.clone(), normalize_value_for_lens(v, &empty_variant_map));
        }
    }
    Ok(out)
}

fn format_obs_map(obs: &BTreeMap<String, Value>) -> String {
    obs.iter()
        .map(|(k, v)| format!("{k}={v}"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn canonical_flow_call_event(
    raw_ev: &str,
    flow_map: &BTreeMap<String, String>,
    is_left: bool,
    stutter_invariant: bool,
) -> Option<String> {
    let rest = raw_ev
        .strip_prefix("call ")
        .or_else(|| raw_ev.strip_prefix("concurrent call "))?;
    let (fname, args_part) = match rest.split_once('(') {
        Some((f, a)) => (f, a.strip_suffix(')').unwrap_or(a)),
        None => (rest, ""),
    };
    let mapped_name = if is_left {
        flow_map
            .get(fname)
            .cloned()
            .unwrap_or_else(|| fname.to_string())
    } else {
        fname.to_string()
    };
    if !stutter_invariant {
        return Some(format!("call {mapped_name}({args_part})"));
    }
    // Under stutter-invariance, strip internal abstract branch params (`cond_*=...`) so
    // two implementations with different internal branch splits align on the same flow invocation.
    let kept_args: Vec<&str> = args_part
        .split(',')
        .map(str::trim)
        .filter(|a| !a.is_empty() && !a.starts_with("cond_"))
        .collect();
    Some(format!("call {mapped_name}({})", kept_args.join(", ")))
}

fn is_fault_outcome_tag(tag: &Option<(String, String)>) -> bool {
    match tag {
        Some((_, out)) => !out.eq_ignore_ascii_case("Ok"),
        None => false,
    }
}

/// Compute observable Idle-to-Idle moves from an `Idle` state `s0`.
/// When `stutter_invariant == true`, collapses internal `@checkpoint` sequences via bounded
/// τ-closure into `(canonical_call_event, Happy | Fault) -> Vec<IdleState>`.
fn compute_lens_moves(
    ir: &IrModule,
    s0: &MachineState,
    cfg: &CheckConfig,
    flow_map: &BTreeMap<String, String>,
    is_left: bool,
    stutter_invariant: bool,
) -> Result<BTreeMap<(String, MacroOutcomeClass), Vec<MachineState>>, Diagnostic> {
    let mut grouped: BTreeMap<(String, MacroOutcomeClass), BTreeSet<MachineState>> = BTreeMap::new();
    let initial_steps = next_transitions_classified(ir, s0, cfg)?;

    for (ev, outcome_tag, returned_err, next_st) in initial_steps {
        let Some(canon_ev) = canonical_flow_call_event(&ev, flow_map, is_left, stutter_invariant)
        else {
            continue;
        };
        let init_fault = returned_err || is_fault_outcome_tag(&outcome_tag);

        if next_st.is_idle() || !stutter_invariant {
            let class = if init_fault {
                MacroOutcomeClass::Fault
            } else {
                MacroOutcomeClass::Happy
            };
            grouped.entry((canon_ev, class)).or_default().insert(next_st);
            continue;
        }

        // Bounded τ-closure over internal active-frame checkpoint transitions until Idle.
        let mut inner_visited: BTreeSet<(MachineState, bool)> = BTreeSet::new();
        let mut inner_q: VecDeque<(MachineState, bool)> = VecDeque::new();
        inner_visited.insert((next_st.clone(), init_fault));
        inner_q.push_back((next_st, init_fault));
        let inner_cfg = CheckConfig {
            max_concurrent_frames: 1,
            ..cfg.clone()
        };

        while let Some((cur, cur_fault)) = inner_q.pop_front() {
            if inner_visited.len() > 256 {
                break;
            }
            for (_iev, i_tag, i_err, i_next) in next_transitions_classified(ir, &cur, &inner_cfg)? {
                let next_fault = cur_fault || i_err || is_fault_outcome_tag(&i_tag);
                if i_next.is_idle() {
                    let class = if next_fault {
                        MacroOutcomeClass::Fault
                    } else {
                        MacroOutcomeClass::Happy
                    };
                    grouped
                        .entry((canon_ev.clone(), class))
                        .or_default()
                        .insert(i_next);
                } else if inner_visited.insert((i_next.clone(), next_fault)) {
                    inner_q.push_back((i_next, next_fault));
                }
            }
        }
    }

    Ok(grouped
        .into_iter()
        .map(|(k, set)| (k, set.into_iter().collect()))
        .collect())
}

fn collect_reachable_idle_obs<F>(
    ir: &IrModule,
    cfg: &CheckConfig,
    project: F,
) -> Result<BTreeSet<BTreeMap<String, Value>>, Diagnostic>
where
    F: Fn(&MachineState) -> Result<BTreeMap<String, Value>, Diagnostic>,
{
    let init = build_initial_state(ir)?;
    let mut visited: BTreeSet<MachineState> = BTreeSet::new();
    let mut obs_set: BTreeSet<BTreeMap<String, Value>> = BTreeSet::new();
    let mut q: VecDeque<MachineState> = VecDeque::new();
    visited.insert(init.clone());
    if init.is_idle() {
        obs_set.insert(project(&init)?);
    }
    q.push_back(init);

    while let Some(st) = q.pop_front() {
        if visited.len() >= cfg.max_states {
            break;
        }
        for (_, _, next) in next_transitions(ir, &st, cfg)? {
            if visited.len() >= cfg.max_states {
                break;
            }
            if visited.insert(next.clone()) {
                if next.is_idle() {
                    obs_set.insert(project(&next)?);
                }
                q.push_back(next);
            }
        }
    }
    Ok(obs_set)
}

pub fn format_lens_equivalence_json(rep: &LensEquivalenceReport) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!(
        "  \"status\": \"{}\",\n",
        if rep.is_ok() { "OK" } else { "FAIL" }
    ));
    out.push_str(&format!("  \"equiv_mode\": \"{}\",\n", rep.equiv_mode.as_str()));
    out.push_str(&format!(
        "  \"stutter_invariant\": {},\n",
        rep.stutter_invariant
    ));
    out.push_str(&format!(
        "  \"pairs_explored\": {},\n",
        rep.hyper.pairs_explored
    ));
    out.push_str(&format!(
        "  \"edges_explored\": {},\n",
        rep.hyper.edges_explored
    ));
    out.push_str(&format!(
        "  \"left_idle_obs_states\": {},\n",
        rep.left_idle_obs_states
    ));
    out.push_str(&format!(
        "  \"right_idle_obs_states\": {},\n",
        rep.right_idle_obs_states
    ));
    let keys_json: Vec<String> = rep
        .observable_keys
        .iter()
        .map(|k| format!("\"{}\"", json_esc(k)))
        .collect();
    out.push_str(&format!("  \"observable_keys\": [{}],\n", keys_json.join(", ")));
    let elim_json: Vec<String> = rep
        .eliminated_fault_states
        .iter()
        .map(|s| format!("\"{}\"", json_esc(s)))
        .collect();
    out.push_str(&format!(
        "  \"eliminated_fault_states\": [{}],\n",
        elim_json.join(", ")
    ));
    let new_json: Vec<String> = rep
        .newly_introduced_states
        .iter()
        .map(|s| format!("\"{}\"", json_esc(s)))
        .collect();
    out.push_str(&format!(
        "  \"newly_introduced_states\": [{}],\n",
        new_json.join(", ")
    ));
    if let Some(cex) = &rep.hyper.violation {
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

fn event_flow_name<'a>(ev: &'a str, state: &'a MachineState) -> Option<&'a str> {
    if let Some(rest) = ev
        .strip_prefix("concurrent call ")
        .or_else(|| ev.strip_prefix("call "))
        && let Some((fname, _)) = rest.split_once('(')
    {
        return Some(fname);
    }
    if let Some(rest) = ev.strip_prefix('@')
        && let Some((cp_label, _)) = rest.split_once(' ')
    {
        let clean_cp = cp_label.split('[').next().unwrap_or(cp_label);
        if let Some(frame) = state
            .active_frames
            .iter()
            .find(|f| f.checkpoint == clean_cp)
        {
            return Some(frame.flow.as_str());
        }
    }
    None
}

fn alternate_hidden_values(
    ir: &IrModule,
    ty: &TypeExpr,
    init_val: &Value,
    max_u64_bound: u64,
) -> Vec<Value> {
    let mut out = Vec::new();
    match (ty, init_val) {
        (TypeExpr::Bool, Value::Bool(b)) => out.push(Value::Bool(!b)),
        (
            TypeExpr::Named(ename),
            Value::Enum {
                enum_name: cur_e,
                variant: cur_v,
            },
        ) => {
            if let Some(variants) = ir.enums.get(ename) {
                for v in variants {
                    if v != cur_v {
                        out.push(Value::Enum {
                            enum_name: cur_e.clone(),
                            variant: v.clone(),
                        });
                    }
                }
            }
        }
        (TypeExpr::U64, Value::U64(n)) => {
            let mut candidates = BTreeSet::new();
            if *n != 0 {
                candidates.insert(0u64);
            }
            if *n < max_u64_bound {
                candidates.insert(n + 1);
            } else if *n > 1 {
                candidates.insert(n - 1);
            } else if *n == 0 && max_u64_bound >= 1 {
                candidates.insert(1);
            }
            for c in candidates {
                if c != *n {
                    out.push(Value::U64(c));
                }
            }
        }
        (TypeExpr::Option(inner), Value::None) => match inner.as_ref() {
            TypeExpr::Bool => out.push(Value::Some(Box::new(Value::Bool(true)))),
            TypeExpr::U64 => out.push(Value::Some(Box::new(Value::U64(0)))),
            TypeExpr::Named(ename) => {
                if let Some(first) = ir.enums.get(ename).and_then(|vs| vs.first()) {
                    out.push(Value::Some(Box::new(Value::Enum {
                        enum_name: ename.clone(),
                        variant: first.clone(),
                    })));
                }
            }
            _ => {}
        },
        (TypeExpr::Option(_), Value::Some(_)) => {
            out.push(Value::None);
        }
        _ => {}
    }
    out
}

/// First-class 2-Safety Non-Interference check derived automatically from `.ilvm` `hidden` fields.
///
/// Uses `ir.observable_fields()` (all non-`hidden`, non-`ghost` state fields) as the public low
/// projection and proves that unrevealed `hidden` state values and `high_flows` (if empty,
/// automatically inferred as `ir.hidden_mutating_flows()`) never alter observable fields or
/// low-flow enabledness. Flows and effects declaring `reveals(f1, ...)` are treated as authorized
/// declassification channels for those listed `hidden` fields, while remaining strictly checked
/// against leaks of any other unrevealed `hidden` fields.
pub fn check_hidden_non_interference(
    ir: &IrModule,
    high_flows: &[String],
    cfg: &HyperConfig,
) -> Result<HyperReport, Diagnostic> {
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

    let hidden_fields = ir.hidden_fields();
    if hidden_fields.is_empty() && high_flows.is_empty() {
        return Ok(HyperReport {
            mode: "hidden-non-interference".to_string(),
            pairs_explored: 0,
            edges_explored: 0,
            violation: None,
            truncated: false,
        });
    }

    let obs: Vec<String> = ir
        .observable_fields()
        .into_iter()
        .map(str::to_string)
        .collect();
    let high_set: BTreeSet<String> = if high_flows.is_empty() {
        ir.hidden_mutating_flows()
            .into_iter()
            .map(str::to_string)
            .collect()
    } else {
        high_flows.iter().cloned().collect()
    };

    let init = build_initial_state(ir)?;
    let check_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: cfg.max_concurrent_frames,
        ..CheckConfig::default()
    };

    type Pair = (MachineState, MachineState);
    let mut visited: BTreeSet<Pair> = BTreeSet::new();
    let mut parents: BTreeMap<Pair, (Option<Pair>, String, String)> = BTreeMap::new();
    let mut queue: VecDeque<Pair> = VecDeque::new();
    let mut edges_explored = 0usize;
    let mut truncated = false;

    let start_pair: Pair = (init.clone(), init.clone());
    visited.insert(start_pair.clone());
    parents.insert(
        start_pair.clone(),
        (None, "Init".to_string(), "Init".to_string()),
    );
    queue.push_back(start_pair);

    // Seed invariant-satisfying alternative initial values for each `hidden` field so
    // unrevealed hidden-state leaks are caught even when no flow mutates the hidden field.
    for f in ir.fields.iter().filter(|f| f.hidden) {
        let Some(init_val) = init.fields.get(&f.name) else {
            continue;
        };
        for alt_val in alternate_hidden_values(ir, &f.ty, init_val, cfg.max_u64_bound) {
            let mut alt_state = init.clone();
            alt_state.fields.insert(f.name.clone(), alt_val.clone());
            if check_all_invariants(ir, &alt_state)?.is_some() {
                continue;
            }
            let pair = (init.clone(), alt_state);
            if visited.len() < cfg.max_states && visited.insert(pair.clone()) {
                parents.insert(
                    pair.clone(),
                    (None, "Init".to_string(), format!("Init({}={alt_val})", f.name)),
                );
                queue.push_back(pair);
            }
        }
    }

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
                let obs_l = project_obs(&next_l, &obs);
                let obs_r = project_obs(right, &obs);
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
                        mode: "hidden-non-interference".to_string(),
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
                let obs_l = project_obs(left, &obs);
                let obs_r = project_obs(&next_r, &obs);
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
                        mode: "hidden-non-interference".to_string(),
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

        // 3. Low steps: must preserve enabledness & observable projection unless the flow
        //    explicitly `reveals(...)` a hidden field on which `left` and `right` currently differ.
        let all_low_keys: BTreeSet<&String> = left_low.keys().chain(right_low.keys()).collect();
        for ev in all_low_keys {
            let revealed = event_flow_name(ev, left)
                .or_else(|| event_flow_name(ev, right))
                .map(|fname| ir.flow_reveals(fname))
                .unwrap_or_default();
            if !revealed.is_empty()
                && revealed
                    .iter()
                    .any(|rf| left.fields.get(*rf) != right.fields.get(*rf))
            {
                // Authorized declassification via `reveals(...)`: `left` and `right` disagree on
                // an explicitly revealed hidden field, so divergence on this probe event is allowed.
                continue;
            }

            match (left_low.get(ev), right_low.get(ev)) {
                (Some(ls), Some(rs)) => {
                    for nl in ls {
                        for nr in rs {
                            edges_explored += 1;
                            let obs_l = project_obs(nl, &obs);
                            let obs_r = project_obs(nr, &obs);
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
                                    mode: "hidden-non-interference".to_string(),
                                    pairs_explored: visited.len(),
                                    edges_explored,
                                    violation: Some(HyperCounterexample {
                                        kind: "NON_INTERFERENCE_VIOLATION".to_string(),
                                        description: format!(
                                            "low event '{ev}' leaked unrevealed hidden state into observable fields: left={obs_l:?} != right={obs_r:?}"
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
                        mode: "hidden-non-interference".to_string(),
                        pairs_explored: visited.len(),
                        edges_explored,
                        violation: Some(HyperCounterexample {
                            kind: "NON_INTERFERENCE_ENABLEDNESS_LEAK".to_string(),
                            description: format!(
                                "low event '{ev}' is enabled on {side} trace but blocked on peer trace (unrevealed hidden-field control-flow leak)"
                            ),
                            left_trace: lt,
                            right_trace: rt,
                            left_obs: project_obs(left, &obs),
                            right_obs: project_obs(right, &obs),
                        }),
                        truncated: false,
                    });
                }
                (None, None) => {}
            }
        }
    }

    Ok(HyperReport {
        mode: "hidden-non-interference".to_string(),
        pairs_explored: visited.len(),
        edges_explored,
        violation: None,
        truncated,
    })
}

#[cfg(test)]
mod hidden_observability_tests {
    use super::*;
    use crate::fmt::format_ilvm_source;
    use crate::lower::lower_module;
    use crate::parser::parse_module;
    use crate::validate::validate_module;

    #[test]
    fn hidden_and_reveals_parse_validate_format_and_check_non_interference() {
        let src = r#"module hidden_probe_test version 1

state Vault {
  hidden secret_quota: u64 = 5,
  visible_status: u64 = 0,
  probed: bool = false,
}

effects {
  readonly inspect_quota() -> u64 reveals(secret_quota);
}

flow probe_quota() reveals(secret_quota) {
  probed = true;
  return Ok(());
}

flow rotate_secret() {
  secret_quota = 3;
  return Ok(());
}

flow bump_visible() requires visible_status < 2 {
  visible_status = visible_status + 1;
  return Ok(());
}
"#;
        let ast = parse_module(src).expect("parse hidden/reveals");
        let env = validate_module(&ast).expect("validate hidden/reveals");
        let ir = lower_module(&ast, &env).expect("lower hidden/reveals");

        assert_eq!(ir.hidden_fields(), vec!["secret_quota"]);
        assert_eq!(ir.observable_fields(), vec!["visible_status", "probed"]);
        assert_eq!(ir.flow_reveals("probe_quota"), vec!["secret_quota"]);
        assert!(ir.flow_reveals("bump_visible").is_empty());

        // Round-trip format check (and idempotence)
        let formatted = format_ilvm_source(src).expect("format hidden/reveals");
        let formatted2 = format_ilvm_source(&formatted).expect("re-format idempotent");
        assert_eq!(formatted, formatted2);
        let ast2 = parse_module(&formatted).expect("re-parse formatted hidden/reveals");
        assert_eq!(ast.state.fields.len(), ast2.state.fields.len());
        assert!(ast2.state.fields[0].hidden);
        assert_eq!(ast2.flows[0].reveals, vec!["secret_quota"]);
        assert_eq!(ast2.effects[0].reveals, vec!["secret_quota"]);

        // 2-Safety Non-Interference: rotating hidden secret_quota must not affect visible fields
        let hcfg = HyperConfig {
            max_u64_bound: 8,
            ..HyperConfig::default()
        };
        let rep = check_hidden_non_interference(&ir, &["rotate_secret".to_string()], &hcfg)
            .expect("check_hidden_non_interference");
        assert!(rep.is_ok(), "expected non-interference to hold: {rep:?}");

        // Negative test: a flow leaking hidden secret_quota into visible_status MUST be caught!
        let leaky_src = r#"module leaky_hidden_test version 1

state Vault {
  hidden secret_quota: u64 = 3,
  visible_status: u64 = 0,
}

flow rotate_secret() {
  secret_quota = 2;
  return Ok(());
}

flow leak_to_visible() {
  visible_status = secret_quota;
  return Ok(());
}
"#;
        let last = parse_module(leaky_src).expect("parse leaky");
        let lenv = validate_module(&last).expect("validate leaky");
        let lir = lower_module(&last, &lenv).expect("lower leaky");
        let lrep = check_hidden_non_interference(&lir, &["rotate_secret".to_string()], &hcfg)
            .expect("check leaky");
        assert!(
            !lrep.is_ok(),
            "expected leaky hidden->visible flow to violate 2-safety non-interference"
        );
        assert_eq!(lrep.mode, "hidden-non-interference");

        // Auto-inferred high flows (`high_flows = &[]`) MUST agree on both clean & leaky specs
        let rep_auto = check_hidden_non_interference(&ir, &[], &hcfg)
            .expect("auto check_hidden_non_interference clean");
        assert!(rep_auto.is_ok(), "auto clean should pass: {rep_auto:?}");
        assert_eq!(ir.hidden_mutating_flows(), vec!["rotate_secret"]);
        let lrep_auto = check_hidden_non_interference(&lir, &[], &hcfg)
            .expect("auto check_hidden_non_interference leaky");
        assert!(
            !lrep_auto.is_ok(),
            "auto leaky should fail without explicit --high"
        );
    }

    #[test]
    fn hidden_reveals_declassification_allows_declared_field_but_catches_unrevealed_leaks() {
        let hcfg = HyperConfig {
            max_u64_bound: 6,
            ..HyperConfig::default()
        };

        // Authorized declassification: `probe_a` declares `reveals(secret_a)` and reads `secret_a`.
        let clean_declass = r#"module declass_ok version 1

state Vault {
  hidden secret_a: u64 = 3,
  hidden secret_b: bool = false,
  visible_a: u64 = 0,
}

flow probe_a() reveals(secret_a) {
  visible_a = secret_a;
  return Ok(());
}
"#;
        let ast = parse_module(clean_declass).expect("parse declass_ok");
        let env = validate_module(&ast).expect("validate declass_ok");
        let ir = lower_module(&ast, &env).expect("lower declass_ok");
        let rep = check_hidden_non_interference(&ir, &[], &hcfg).expect("check declass_ok");
        assert!(
            rep.is_ok(),
            "declared reveals(secret_a) should be permitted: {rep:?}"
        );

        // Partial reveal leak: `probe_a` declares `reveals(secret_a)` ONLY, but branches on unrevealed `secret_b`!
        let partial_leak = r#"module declass_partial_leak version 1

state Vault {
  hidden secret_a: u64 = 3,
  hidden secret_b: bool = true,
  visible_a: u64 = 0,
}

flow probe_a() reveals(secret_a) requires secret_b {
  visible_a = secret_a;
  return Ok(());
}
"#;
        let ast2 = parse_module(partial_leak).expect("parse partial_leak");
        let env2 = validate_module(&ast2).expect("validate partial_leak");
        let ir2 = lower_module(&ast2, &env2).expect("lower partial_leak");
        let rep2 = check_hidden_non_interference(&ir2, &[], &hcfg).expect("check partial_leak");
        assert!(
            !rep2.is_ok(),
            "reveals(secret_a) must NOT mask an enabledness leak of unrevealed secret_b"
        );
        assert_eq!(
            rep2.violation.as_ref().unwrap().kind,
            "NON_INTERFERENCE_ENABLEDNESS_LEAK"
        );

        // Direct output leak with NO hidden-mutating flow at all: caught via initial hidden perturbation
        let static_leak = r#"module static_hidden_leak version 1

state Vault {
  hidden secret_key: u64 = 4,
  public_out: u64 = 0,
}

flow read_without_reveal() {
  public_out = secret_key;
  return Ok(());
}
"#;
        let ast3 = parse_module(static_leak).expect("parse static_leak");
        let env3 = validate_module(&ast3).expect("validate static_leak");
        let ir3 = lower_module(&ast3, &env3).expect("lower static_leak");
        let rep3 = check_hidden_non_interference(&ir3, &[], &hcfg).expect("check static_leak");
        assert!(
            !rep3.is_ok(),
            "unrevealed hidden field read must be caught even with no mutating high flow"
        );
        assert_eq!(
            rep3.violation.as_ref().unwrap().kind,
            "NON_INTERFERENCE_VIOLATION"
        );
    }

    #[test]
    fn reveals_rejects_non_hidden_and_unknown_fields() {
        let bad_non_hidden = r#"module bad_rev version 1
state S { x: u64 = 0 }
flow f() reveals(x) { return Ok(()); }
"#;
        let ast = parse_module(bad_non_hidden).expect("parse");
        let errs = validate_module(&ast).unwrap_err();
        assert!(
            errs.iter().any(|d| d.code == "E_REVEALS_NOT_HIDDEN"),
            "expected E_REVEALS_NOT_HIDDEN, got {errs:?}"
        );

        let bad_unknown = r#"module bad_unk version 1
state S { hidden x: u64 = 0 }
flow f() reveals(y) { return Ok(()); }
"#;
        let ast = parse_module(bad_unknown).expect("parse");
        let errs = validate_module(&ast).unwrap_err();
        assert!(
            errs.iter().any(|d| d.code == "E_REVEALS_UNKNOWN_FIELD"),
            "expected E_REVEALS_UNKNOWN_FIELD, got {errs:?}"
        );
    }
}
