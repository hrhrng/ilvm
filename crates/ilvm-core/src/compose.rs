//! Cross-Service Assume-Guarantee Compositional Verifier (`S_A + S_B`)
//! and Zero-Intrusion Dual-Class Pair Checker (`--pair TypeA,TypeB`).
//!
//! 100% pure, zero-I/O, zero-dependency, deterministic (`BTreeMap`/`BTreeSet`), `#![forbid(unsafe_code)]`.
//!
//! Supports:
//! - Composing two `IrModule`s ($M_A$ and $M_B$) via explicit effect-to-flow contract bindings
//!   (`EffectLink`: when caller invokes effect `E`, callee executes `target_flow` under real
//!   `Ok` / `Rejected` / `Ambiguous(applied=false|true)` fault semantics).
//! - Strict Assume-Guarantee precondition verification (`AG_ASSUMPTION_VIOLATED` if caller invokes
//!   a linked effect while callee's `requires` guard is false).
//! - Joint safety invariants referencing `a.<field>` and `b.<field>` parsed with ILVM's native
//!   expression parser (`parse_standalone_expr`), plus individual local safety & CALM monotonicity.
//! - Automatic zero-intrusion link discovery (`auto_discover_pair_links`) for dual-class extraction.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::ast::{BinOp, Diagnostic, EffectKind, Expr, UnaryOp};
use crate::checker::{
    CheckConfig, MachineState, TraceStep, Value, build_initial_state, canonical_frames,
    check_all_invariants, check_module, check_monotonicity, exceeds_u64_bound, exec_actions,
    invoke_flow_returning, json_esc, next_transitions, run_effect_apply_tracked,
};
use crate::ir::IrModule;
use crate::parser::parse_standalone_expr;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CallerSide {
    A,
    B,
}

/// Contract binding connecting an outgoing effect on `caller` to a target flow on the peer module.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EffectLink {
    pub caller: CallerSide,
    pub effect: String,
    pub callee_flow: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JointInvariantSpec {
    pub id: String,
    pub description: String,
    pub expr_src: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompositionConfig {
    pub max_states: usize,
    pub max_u64_bound: u64,
    pub links: Vec<EffectLink>,
    pub joint_invariants: Vec<JointInvariantSpec>,
    /// When `true`, invoking a linked effect while the callee's `requires` precondition is false
    /// immediately reports `AG_ASSUMPTION_VIOLATED` (strict Assume-Guarantee contract violation).
    /// When `false`, the callee cleanly returns `Rejected` (fail-closed RPC rejection).
    pub strict_assume_guarantee: bool,
    /// Check local module safety individually before product composition (Assume-Guarantee step 1).
    pub check_locals_first: bool,
}

impl Default for CompositionConfig {
    fn default() -> Self {
        Self {
            max_states: 25_000,
            max_u64_bound: 4,
            links: Vec::new(),
            joint_invariants: Vec::new(),
            strict_assume_guarantee: false,
            check_locals_first: true,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ComposedState {
    pub a: MachineState,
    pub b: MachineState,
}

impl ComposedState {
    pub fn format_summary(&self, name_a: &str, name_b: &str) -> String {
        format!(
            "{name_a}:{{{}}} || {name_b}:{{{}}}",
            self.a.format_summary(),
            self.b.format_summary()
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompositionCounterexample {
    pub invariant_id: String,
    pub business_description: String,
    pub trace: Vec<TraceStep>,
    pub violating_state: ComposedState,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompositionReport {
    pub module_a: String,
    pub module_b: String,
    pub local_a_ok: bool,
    pub local_b_ok: bool,
    pub links_active: Vec<EffectLink>,
    pub states_explored: usize,
    pub edges_explored: usize,
    pub violation: Option<CompositionCounterexample>,
    pub truncated: bool,
}

impl CompositionReport {
    pub fn is_ok(&self) -> bool {
        self.local_a_ok && self.local_b_ok && self.violation.is_none()
    }
}

/// Automatically discover matching effect -> flow contract bindings between two extracted modules
/// (used by zero-intrusion `ilvm fsm-check --pair TypeA,TypeB`).
pub fn auto_discover_pair_links(mod_a: &IrModule, mod_b: &IrModule) -> Vec<EffectLink> {
    let mut links = Vec::new();
    let b_flows: BTreeMap<&str, usize> = mod_b
        .flows
        .iter()
        .map(|f| (f.name.as_str(), f.params.len()))
        .collect();
    let a_flows: BTreeMap<&str, usize> = mod_a
        .flows
        .iter()
        .map(|f| (f.name.as_str(), f.params.len()))
        .collect();

    for (ename, eff) in &mod_a.effects {
        if let Some(callee) = match_effect_to_flow(ename, eff.params.len(), &b_flows) {
            links.push(EffectLink {
                caller: CallerSide::A,
                effect: ename.clone(),
                callee_flow: callee.to_string(),
            });
        }
    }
    for (ename, eff) in &mod_b.effects {
        if let Some(callee) = match_effect_to_flow(ename, eff.params.len(), &a_flows) {
            links.push(EffectLink {
                caller: CallerSide::B,
                effect: ename.clone(),
                callee_flow: callee.to_string(),
            });
        }
    }
    links.sort();
    links.dedup();
    links
}

fn match_effect_to_flow<'a>(
    effect_name: &str,
    arity: usize,
    peer_flows: &BTreeMap<&'a str, usize>,
) -> Option<&'a str> {
    // Direct exact match first
    if let Some((&fname, &farity)) = peer_flows.get_key_value(effect_name)
        && farity == arity
    {
        return Some(fname);
    }
    // Strip common code-first extractor prefixes (`io_`, `await_`, `call_`, `rpc_`, `remote_`)
    for prefix in ["io_", "await_", "call_", "rpc_", "remote_"] {
        if let Some(stripped) = effect_name.strip_prefix(prefix)
            && let Some((&fname, &farity)) = peer_flows.get_key_value(stripped)
            && farity == arity
        {
            return Some(fname);
        }
    }
    None
}

/// Run Assume-Guarantee compositional verification on two `IrModule`s ($M_A$ and $M_B$).
pub fn check_composition(
    mod_a: &IrModule,
    mod_b: &IrModule,
    cfg: &CompositionConfig,
) -> Result<CompositionReport, Diagnostic> {
    // Parse joint invariants upfront (fail-closed on syntax error)
    let mut parsed_joint = Vec::with_capacity(cfg.joint_invariants.len());
    for ji in &cfg.joint_invariants {
        let expr = parse_standalone_expr(&ji.expr_src)?;
        parsed_joint.push((ji.id.clone(), ji.description.clone(), expr));
    }

    // Validate explicit links exist
    for link in &cfg.links {
        let (caller_ir, callee_ir) = match link.caller {
            CallerSide::A => (mod_a, mod_b),
            CallerSide::B => (mod_b, mod_a),
        };
        if !caller_ir.effects.contains_key(&link.effect) {
            return Err(Diagnostic::new(
                None,
                "E_COMPOSE_UNKNOWN_EFFECT",
                format!(
                    "composition link references unknown effect '{}' in module '{}'",
                    link.effect, caller_ir.name
                ),
            ));
        }
        if !callee_ir.flows.iter().any(|f| f.name == link.callee_flow) {
            return Err(Diagnostic::new(
                None,
                "E_COMPOSE_UNKNOWN_FLOW",
                format!(
                    "composition link references unknown callee flow '{}' in module '{}'",
                    link.callee_flow, callee_ir.name
                ),
            ));
        }
    }

    // Step 1: Individual Assume-Guarantee module checks (if enabled)
    let local_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        ..CheckConfig::default()
    };
    let local_a_ok = if cfg.check_locals_first {
        check_module(mod_a, &local_cfg)?.is_ok()
    } else {
        true
    };
    let local_b_ok = if cfg.check_locals_first {
        check_module(mod_b, &local_cfg)?.is_ok()
    } else {
        true
    };

    // Step 2: Bounded product BFS ($M_A \otimes M_B$) with linked RPC synchronization
    let init = ComposedState {
        a: build_initial_state(mod_a)?,
        b: build_initial_state(mod_b)?,
    };

    if let Some((inv_id, desc)) =
        check_composed_invariants(mod_a, mod_b, &parsed_joint, &init)?
    {
        return Ok(CompositionReport {
            module_a: mod_a.name.clone(),
            module_b: mod_b.name.clone(),
            local_a_ok,
            local_b_ok,
            links_active: cfg.links.clone(),
            states_explored: 1,
            edges_explored: 0,
            violation: Some(CompositionCounterexample {
                invariant_id: inv_id,
                business_description: desc,
                trace: vec![TraceStep {
                    event: "Init".to_string(),
                    state_summary: init.format_summary(&mod_a.name, &mod_b.name),
                }],
                violating_state: init,
            }),
            truncated: false,
        });
    }

    let a_links: BTreeMap<&str, &str> = cfg
        .links
        .iter()
        .filter(|l| l.caller == CallerSide::A)
        .map(|l| (l.effect.as_str(), l.callee_flow.as_str()))
        .collect();
    let b_links: BTreeMap<&str, &str> = cfg
        .links
        .iter()
        .filter(|l| l.caller == CallerSide::B)
        .map(|l| (l.effect.as_str(), l.callee_flow.as_str()))
        .collect();

    let mut visited: BTreeSet<ComposedState> = BTreeSet::new();
    let mut parents: BTreeMap<ComposedState, (Option<ComposedState>, String)> = BTreeMap::new();
    let mut queue: VecDeque<ComposedState> = VecDeque::new();
    let mut edges_explored = 0usize;
    let mut truncated = false;

    visited.insert(init.clone());
    parents.insert(init.clone(), (None, "Init".to_string()));
    queue.push_back(init);

    while let Some(state) = queue.pop_front() {
        if visited.len() >= cfg.max_states {
            truncated = true;
            break;
        }

        let step_result = next_composed_transitions(
            mod_a,
            mod_b,
            &state,
            &a_links,
            &b_links,
            &local_cfg,
            cfg.strict_assume_guarantee,
        )?;

        match step_result {
            StepOutcome::AssumptionViolated {
                event,
                description,
            } => {
                let mut trace =
                    reconstruct_composed_trace(&parents, &state, &mod_a.name, &mod_b.name);
                trace.push(TraceStep {
                    event,
                    state_summary: state.format_summary(&mod_a.name, &mod_b.name),
                });
                return Ok(CompositionReport {
                    module_a: mod_a.name.clone(),
                    module_b: mod_b.name.clone(),
                    local_a_ok,
                    local_b_ok,
                    links_active: cfg.links.clone(),
                    states_explored: visited.len(),
                    edges_explored,
                    violation: Some(CompositionCounterexample {
                        invariant_id: "AG_ASSUMPTION_VIOLATED".to_string(),
                        business_description: description,
                        trace,
                        violating_state: state,
                    }),
                    truncated: false,
                });
            }
            StepOutcome::Transitions(transitions) => {
                for (event, next_state) in transitions {
                    edges_explored += 1;

                    if let Some(mono) = check_monotonicity(mod_a, &state.a, &next_state.a) {
                        let mut trace =
                            reconstruct_composed_trace(&parents, &state, &mod_a.name, &mod_b.name);
                        trace.push(TraceStep {
                            event,
                            state_summary: next_state.format_summary(&mod_a.name, &mod_b.name),
                        });
                        return Ok(CompositionReport {
                            module_a: mod_a.name.clone(),
                            module_b: mod_b.name.clone(),
                            local_a_ok,
                            local_b_ok,
                            links_active: cfg.links.clone(),
                            states_explored: visited.len(),
                            edges_explored,
                            violation: Some(CompositionCounterexample {
                                invariant_id: "CALM_MONOTONIC".to_string(),
                                business_description: format!("{}: {mono}", mod_a.name),
                                trace,
                                violating_state: next_state,
                            }),
                            truncated: false,
                        });
                    }
                    if let Some(mono) = check_monotonicity(mod_b, &state.b, &next_state.b) {
                        let mut trace =
                            reconstruct_composed_trace(&parents, &state, &mod_a.name, &mod_b.name);
                        trace.push(TraceStep {
                            event,
                            state_summary: next_state.format_summary(&mod_a.name, &mod_b.name),
                        });
                        return Ok(CompositionReport {
                            module_a: mod_a.name.clone(),
                            module_b: mod_b.name.clone(),
                            local_a_ok,
                            local_b_ok,
                            links_active: cfg.links.clone(),
                            states_explored: visited.len(),
                            edges_explored,
                            violation: Some(CompositionCounterexample {
                                invariant_id: "CALM_MONOTONIC".to_string(),
                                business_description: format!("{}: {mono}", mod_b.name),
                                trace,
                                violating_state: next_state,
                            }),
                            truncated: false,
                        });
                    }

                    if let Some((inv_id, desc)) =
                        check_composed_invariants(mod_a, mod_b, &parsed_joint, &next_state)?
                    {
                        let mut trace =
                            reconstruct_composed_trace(&parents, &state, &mod_a.name, &mod_b.name);
                        trace.push(TraceStep {
                            event,
                            state_summary: next_state.format_summary(&mod_a.name, &mod_b.name),
                        });
                        return Ok(CompositionReport {
                            module_a: mod_a.name.clone(),
                            module_b: mod_b.name.clone(),
                            local_a_ok,
                            local_b_ok,
                            links_active: cfg.links.clone(),
                            states_explored: visited.len(),
                            edges_explored,
                            violation: Some(CompositionCounterexample {
                                invariant_id: inv_id,
                                business_description: desc,
                                trace,
                                violating_state: next_state,
                            }),
                            truncated: false,
                        });
                    }

                    if !visited.contains(&next_state) {
                        if visited.len() < cfg.max_states {
                            visited.insert(next_state.clone());
                            parents.insert(next_state.clone(), (Some(state.clone()), event));
                            queue.push_back(next_state);
                        } else {
                            truncated = true;
                        }
                    }
                }
            }
        }
    }

    Ok(CompositionReport {
        module_a: mod_a.name.clone(),
        module_b: mod_b.name.clone(),
        local_a_ok,
        local_b_ok,
        links_active: cfg.links.clone(),
        states_explored: visited.len(),
        edges_explored,
        violation: None,
        truncated,
    })
}

enum StepOutcome {
    Transitions(Vec<(String, ComposedState)>),
    AssumptionViolated { event: String, description: String },
}

fn next_composed_transitions(
    mod_a: &IrModule,
    mod_b: &IrModule,
    state: &ComposedState,
    a_links: &BTreeMap<&str, &str>,
    b_links: &BTreeMap<&str, &str>,
    local_cfg: &CheckConfig,
    strict_ag: bool,
) -> Result<StepOutcome, Diagnostic> {
    let mut out = Vec::new();

    // 1. Step module A (either synchronized RPC to B if parked on a linked effect, or independent step)
    if let Some(frame) = state.a.primary_frame()
        && frame.quorum_branches.is_empty()
        && let Some(&callee_flow) = a_links.get(frame.pending_effect.as_str())
    {
        match step_linked_rpc(
            mod_a,
            mod_b,
            &state.a,
            &state.b,
            frame,
            callee_flow,
            local_cfg.max_u64_bound,
            strict_ag,
            true,
        )? {
            RpcStep::AssumptionViolated { event, description } => {
                return Ok(StepOutcome::AssumptionViolated { event, description });
            }
            RpcStep::Steps(steps) => out.extend(steps),
        }
    } else {
        for (ev, _, next_a) in next_transitions(mod_a, &state.a, local_cfg)? {
            out.push((
                format!("A({}) {ev}", mod_a.name),
                ComposedState {
                    a: next_a,
                    b: state.b.clone(),
                },
            ));
        }
    }

    // 2. Step module B (either synchronized RPC to A if parked on a linked effect, or independent step)
    if let Some(frame) = state.b.primary_frame()
        && frame.quorum_branches.is_empty()
        && let Some(&callee_flow) = b_links.get(frame.pending_effect.as_str())
    {
        match step_linked_rpc(
            mod_b,
            mod_a,
            &state.b,
            &state.a,
            frame,
            callee_flow,
            local_cfg.max_u64_bound,
            strict_ag,
            false,
        )? {
            RpcStep::AssumptionViolated { event, description } => {
                return Ok(StepOutcome::AssumptionViolated { event, description });
            }
            RpcStep::Steps(steps) => out.extend(steps),
        }
    } else {
        for (ev, _, next_b) in next_transitions(mod_b, &state.b, local_cfg)? {
            out.push((
                format!("B({}) {ev}", mod_b.name),
                ComposedState {
                    a: state.a.clone(),
                    b: next_b,
                },
            ));
        }
    }

    Ok(StepOutcome::Transitions(out))
}

enum RpcStep {
    Steps(Vec<(String, ComposedState)>),
    AssumptionViolated { event: String, description: String },
}

#[allow(clippy::too_many_arguments)]
fn step_linked_rpc(
    caller_ir: &IrModule,
    callee_ir: &IrModule,
    caller_state: &MachineState,
    callee_state: &MachineState,
    frame: &crate::checker::ActiveFrame,
    callee_flow: &str,
    max_u64_bound: u64,
    strict_ag: bool,
    caller_is_a: bool,
) -> Result<RpcStep, Diagnostic> {
    let Some((_, cp)) = caller_ir.find_checkpoint(&frame.checkpoint) else {
        return Err(Diagnostic::new(
            None,
            "E_COMPOSE_FRAME",
            format!("unknown checkpoint '@{}'", frame.checkpoint),
        ));
    };
    let Some(eff) = caller_ir.effects.get(&frame.pending_effect) else {
        return Err(Diagnostic::new(
            None,
            "E_COMPOSE_EFFECT",
            format!("unknown effect '{}'", frame.pending_effect),
        ));
    };
    let tag = if caller_is_a { "A->B" } else { "B->A" };
    let make_state = |c_next: MachineState, p_next: MachineState| {
        if caller_is_a {
            ComposedState {
                a: c_next,
                b: p_next,
            }
        } else {
            ComposedState {
                a: p_next,
                b: c_next,
            }
        }
    };

    let callee_res = if callee_state.is_idle() {
        invoke_flow_returning(
            callee_ir,
            callee_state,
            callee_flow,
            &frame.pending_args,
            max_u64_bound,
        )?
    } else {
        None
    };

    if strict_ag && callee_res.is_none() && callee_state.is_idle() {
        return Ok(RpcStep::AssumptionViolated {
            event: format!(
                "{tag} @{} {} -> {}::{} (precondition unsat)",
                cp.label, eff.name, callee_ir.name, callee_flow
            ),
            description: format!(
                "caller '{}' invoked linked effect '{}' while callee '{}::{}' requires-guard was false",
                caller_ir.name, eff.name, callee_ir.name, callee_flow
            ),
        });
    }

    let mut out = Vec::new();

    // 1. Synchronized Ok (only possible when callee accepted the flow!)
    if let Some((next_callee, ret_val)) = &callee_res {
        let mut fields = caller_state.fields.clone();
        let mut locals = frame.locals.clone();
        let mut idemp = caller_state.applied_idempotent_ops.clone();
        run_effect_apply_tracked(caller_ir, eff, &frame.pending_args, &mut fields, &mut idemp)?;
        if let Some((bname, _)) = &cp.bind {
            locals.insert(bname.clone(), ret_val.clone());
        }
        let next_frame =
            exec_actions(caller_ir, &frame.flow, &cp.on_ok, &mut fields, &mut locals)?;
        if !exceeds_u64_bound(&fields, max_u64_bound) {
            out.push((
                format!(
                    "{tag} @{} {} == {}::{} -> Ok({ret_val})",
                    cp.label, eff.name, callee_ir.name, callee_flow
                ),
                make_state(
                    MachineState {
                        fields,
                        active_frames: canonical_frames(&[], next_frame),
                        applied_idempotent_ops: idemp,
                    },
                    next_callee.clone(),
                ),
            ));
        }
    }

    // 2. Rejected (callee state unchanged)
    {
        let mut fields = caller_state.fields.clone();
        let mut locals = frame.locals.clone();
        let next_frame = exec_actions(
            caller_ir,
            &frame.flow,
            &cp.on_rejected,
            &mut fields,
            &mut locals,
        )?;
        if !exceeds_u64_bound(&fields, max_u64_bound) {
            out.push((
                format!("{tag} @{} {} -> Rejected", cp.label, eff.name),
                make_state(
                    MachineState {
                        fields,
                        active_frames: canonical_frames(&[], next_frame),
                        applied_idempotent_ops: caller_state.applied_idempotent_ops.clone(),
                    },
                    callee_state.clone(),
                ),
            ));
        }
    }

    // 3. Ambiguous(applied=false) (callee state unchanged)
    {
        let mut fields = caller_state.fields.clone();
        let mut locals = frame.locals.clone();
        let next_frame = exec_actions(
            caller_ir,
            &frame.flow,
            &cp.on_ambiguous,
            &mut fields,
            &mut locals,
        )?;
        if !exceeds_u64_bound(&fields, max_u64_bound) {
            out.push((
                format!("{tag} @{} {} -> Ambiguous(applied=false)", cp.label, eff.name),
                make_state(
                    MachineState {
                        fields,
                        active_frames: canonical_frames(&[], next_frame),
                        applied_idempotent_ops: caller_state.applied_idempotent_ops.clone(),
                    },
                    callee_state.clone(),
                ),
            ));
        }
    }

    // 4. Ambiguous(applied=true) (callee DID apply the mutating RPC, but reply was lost!)
    if eff.kind == EffectKind::Mutating
        && let Some((next_callee, _)) = &callee_res
    {
        let mut fields = caller_state.fields.clone();
        let mut locals = frame.locals.clone();
        let mut idemp = caller_state.applied_idempotent_ops.clone();
        run_effect_apply_tracked(caller_ir, eff, &frame.pending_args, &mut fields, &mut idemp)?;
        let next_frame = exec_actions(
            caller_ir,
            &frame.flow,
            &cp.on_ambiguous,
            &mut fields,
            &mut locals,
        )?;
        if !exceeds_u64_bound(&fields, max_u64_bound) {
            out.push((
                format!(
                    "{tag} @{} {} == {}::{} -> Ambiguous(applied=true)",
                    cp.label, eff.name, callee_ir.name, callee_flow
                ),
                make_state(
                    MachineState {
                        fields,
                        active_frames: canonical_frames(&[], next_frame),
                        applied_idempotent_ops: idemp,
                    },
                    next_callee.clone(),
                ),
            ));
        }
    }

    Ok(RpcStep::Steps(out))
}

fn check_composed_invariants(
    mod_a: &IrModule,
    mod_b: &IrModule,
    joint_invs: &[(String, String, Expr)],
    state: &ComposedState,
) -> Result<Option<(String, String)>, Diagnostic> {
    if let Some((inv_id, desc)) = check_all_invariants(mod_a, &state.a)? {
        return Ok(Some((inv_id, format!("A({}): {desc}", mod_a.name))));
    }
    if let Some((inv_id, desc)) = check_all_invariants(mod_b, &state.b)? {
        return Ok(Some((inv_id, format!("B({}): {desc}", mod_b.name))));
    }
    for (id, desc, expr) in joint_invs {
        match eval_joint_expr(expr, mod_a, mod_b, &state.a, &state.b)? {
            Value::Bool(true) => {}
            Value::Bool(false) => return Ok(Some((id.clone(), desc.clone()))),
            other => {
                return Err(Diagnostic::new(
                    None,
                    "E_JOINT_INV_TYPE",
                    format!("joint invariant '{id}' evaluated to non-bool value {other}"),
                ));
            }
        }
    }
    Ok(None)
}

/// Evaluate a joint expression over `(state_a, state_b)` where `a.<field>` reads `mod_a`'s state
/// and `b.<field>` reads `mod_b`'s state (also supporting `<mod_a.name>.<field>` / `<mod_b.name>.<field>`).
pub(crate) fn eval_joint_expr(
    expr: &Expr,
    mod_a: &IrModule,
    mod_b: &IrModule,
    state_a: &MachineState,
    state_b: &MachineState,
) -> Result<Value, Diagnostic> {
    match expr {
        Expr::Bool(b) => Ok(Value::Bool(*b)),
        Expr::U64(n) => Ok(Value::U64(*n)),
        Expr::Str(s) => Ok(Value::Str(s.clone())),
        Expr::Unit => Ok(Value::Unit),
        Expr::None => Ok(Value::None),
        Expr::Opaque(opt) => Ok(Value::Opaque(
            opt.clone().unwrap_or_else(|| "Opaque".to_string()),
        )),
        Expr::Some(inner) => Ok(Value::Some(Box::new(eval_joint_expr(
            inner, mod_a, mod_b, state_a, state_b,
        )?))),
        Expr::EnumVariant { enum_name, variant } => Ok(Value::Enum {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
        }),
        Expr::FieldAccess { receiver, field } => {
            if let Expr::Ident(side) = receiver.as_ref() {
                if side == "a" || side == &mod_a.name {
                    return state_a.fields.get(field).cloned().ok_or_else(|| {
                        Diagnostic::new(
                            None,
                            "E_JOINT_UNKNOWN_FIELD",
                            format!("module '{}' has no state field '{field}'", mod_a.name),
                        )
                    });
                }
                if side == "b" || side == &mod_b.name {
                    return state_b.fields.get(field).cloned().ok_or_else(|| {
                        Diagnostic::new(
                            None,
                            "E_JOINT_UNKNOWN_FIELD",
                            format!("module '{}' has no state field '{field}'", mod_b.name),
                        )
                    });
                }
            }
            let rv = eval_joint_expr(receiver, mod_a, mod_b, state_a, state_b)?;
            if let Value::Struct { fields, .. } = rv
                && let Some(v) = fields.get(field)
            {
                return Ok(v.clone());
            }
            Err(Diagnostic::new(
                None,
                "E_JOINT_FIELD",
                format!("cannot read field '.{field}' in joint expression"),
            ))
        }
        Expr::Ident(name) => {
            // Resolve unambiguous enum variants across both modules
            for (ename, variants) in &mod_a.enums {
                if variants.iter().any(|v| v == name) {
                    return Ok(Value::Enum {
                        enum_name: ename.clone(),
                        variant: name.clone(),
                    });
                }
            }
            for (ename, variants) in &mod_b.enums {
                if variants.iter().any(|v| v == name) {
                    return Ok(Value::Enum {
                        enum_name: ename.clone(),
                        variant: name.clone(),
                    });
                }
            }
            Err(Diagnostic::new(
                None,
                "E_JOINT_IDENT",
                format!(
                    "unqualified identifier '{name}' in joint expression; qualify state fields as 'a.{name}' or 'b.{name}'"
                ),
            ))
        }
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => match eval_joint_expr(inner, mod_a, mod_b, state_a, state_b)? {
            Value::Bool(b) => Ok(Value::Bool(!b)),
            other => Err(Diagnostic::new(
                None,
                "E_JOINT_TYPE",
                format!("cannot negate non-bool value {other}"),
            )),
        },
        Expr::Binary { op, left, right } => {
            let lv = eval_joint_expr(left, mod_a, mod_b, state_a, state_b)?;
            let rv = eval_joint_expr(right, mod_a, mod_b, state_a, state_b)?;
            match op {
                BinOp::Eq => Ok(Value::Bool(joint_values_equal(&lv, &rv))),
                BinOp::Ne => Ok(Value::Bool(!joint_values_equal(&lv, &rv))),
                BinOp::And => match (lv, rv) {
                    (Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a && b)),
                    _ => Err(Diagnostic::new(None, "E_JOINT_TYPE", "expected bool for &&")),
                },
                BinOp::Or => match (lv, rv) {
                    (Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a || b)),
                    _ => Err(Diagnostic::new(None, "E_JOINT_TYPE", "expected bool for ||")),
                },
                BinOp::Implies => match (lv, rv) {
                    (Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(!a || b)),
                    _ => Err(Diagnostic::new(None, "E_JOINT_TYPE", "expected bool for =>")),
                },
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Add | BinOp::Sub => {
                    match (lv, rv) {
                        (Value::U64(a), Value::U64(b)) => Ok(match op {
                            BinOp::Lt => Value::Bool(a < b),
                            BinOp::Le => Value::Bool(a <= b),
                            BinOp::Gt => Value::Bool(a > b),
                            BinOp::Ge => Value::Bool(a >= b),
                            BinOp::Add => Value::U64(a.saturating_add(b)),
                            BinOp::Sub => Value::U64(a.saturating_sub(b)),
                            _ => unreachable!(),
                        }),
                        _ => Err(Diagnostic::new(None, "E_JOINT_TYPE", "expected u64 operands")),
                    }
                }
            }
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            let rv = eval_joint_expr(receiver, mod_a, mod_b, state_a, state_b)?;
            match (rv, method.as_str()) {
                (Value::Set(s), "len") => Ok(Value::U64(s.len() as u64)),
                (Value::Map(m), "len") => Ok(Value::U64(m.len() as u64)),
                (Value::Set(s), "contains") if args.len() == 1 => {
                    let av = eval_joint_expr(&args[0], mod_a, mod_b, state_a, state_b)?;
                    Ok(Value::Bool(s.contains(&av)))
                }
                (Value::Some(_), "is_some") => Ok(Value::Bool(true)),
                (Value::None, "is_some") => Ok(Value::Bool(false)),
                (Value::Some(_), "is_none") => Ok(Value::Bool(false)),
                (Value::None, "is_none") => Ok(Value::Bool(true)),
                _ => Err(Diagnostic::new(
                    None,
                    "E_JOINT_METHOD",
                    format!("unsupported method '.{method}()' in joint expression"),
                )),
            }
        }
        _ => Err(Diagnostic::new(
            None,
            "E_JOINT_EXPR",
            "unsupported expression form in joint invariant",
        )),
    }
}

fn joint_values_equal(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Enum { variant: va, .. }, Value::Enum { variant: vb, .. }) => va == vb,
        _ => a == b,
    }
}

fn reconstruct_composed_trace(
    parents: &BTreeMap<ComposedState, (Option<ComposedState>, String)>,
    target: &ComposedState,
    name_a: &str,
    name_b: &str,
) -> Vec<TraceStep> {
    let mut rev = Vec::new();
    let mut cur = target.clone();
    while let Some((parent, event)) = parents.get(&cur) {
        rev.push(TraceStep {
            event: event.clone(),
            state_summary: cur.format_summary(name_a, name_b),
        });
        match parent {
            Some(p) => cur = p.clone(),
            None => break,
        }
    }
    rev.reverse();
    rev
}

pub fn format_composition_report_json(report: &CompositionReport) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!(
        "  \"status\": \"{}\",\n",
        if report.is_ok() { "OK" } else { "FAIL" }
    ));
    out.push_str(&format!("  \"module_a\": \"{}\",\n", json_esc(&report.module_a)));
    out.push_str(&format!("  \"module_b\": \"{}\",\n", json_esc(&report.module_b)));
    out.push_str(&format!("  \"local_a_ok\": {},\n", report.local_a_ok));
    out.push_str(&format!("  \"local_b_ok\": {},\n", report.local_b_ok));
    out.push_str(&format!(
        "  \"links_active\": {},\n",
        report.links_active.len()
    ));
    out.push_str(&format!(
        "  \"states_explored\": {},\n",
        report.states_explored
    ));
    out.push_str(&format!(
        "  \"edges_explored\": {},\n",
        report.edges_explored
    ));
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
        out.push_str("    ]\n  }\n");
    } else {
        out.push_str("  \"violation\": null\n");
    }
    out.push_str("}\n");
    out
}
