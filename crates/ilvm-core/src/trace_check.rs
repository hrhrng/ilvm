use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Diagnostic, TypeExpr};
use crate::checker::{
    ActiveFrame, CheckConfig, MachineState, Value, build_initial_state, check_all_invariants,
    check_module, eval_expr,
};
use crate::ir::{IrAction, IrModule};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceCheckReport {
    pub lines_checked: usize,
    pub checkpoints_observed: Vec<String>,
    pub outcomes_observed: BTreeSet<(String, String)>,
    pub final_state_summary: String,
    pub failure: Option<Diagnostic>,
}

impl TraceCheckReport {
    pub fn is_valid(&self) -> bool {
        self.failure.is_none()
    }
}

/// Coverage report comparing one or more validated runtime JSONL logs against the spec's
/// BFS-reachable checkpoints and `(checkpoint, outcome)` fault branches.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceCoverageReport {
    pub total_traces: usize,
    pub total_events: usize,
    pub reachable_checkpoints: BTreeSet<String>,
    pub covered_checkpoints: BTreeSet<String>,
    pub missing_checkpoints: Vec<String>,
    pub reachable_outcomes: BTreeSet<(String, String)>,
    pub covered_outcomes: BTreeSet<(String, String)>,
    pub missing_outcomes: Vec<(String, String)>,
    pub invalid_traces: Vec<(String, Diagnostic)>,
}

impl TraceCoverageReport {
    pub fn is_valid(&self) -> bool {
        self.invalid_traces.is_empty()
    }

    pub fn checkpoint_coverage_pct(&self) -> usize {
        if self.reachable_checkpoints.is_empty() {
            100
        } else {
            (self.covered_checkpoints.len() * 100) / self.reachable_checkpoints.len()
        }
    }

    pub fn outcome_coverage_pct(&self) -> usize {
        if self.reachable_outcomes.is_empty() {
            100
        } else {
            (self.covered_outcomes.len() * 100) / self.reachable_outcomes.len()
        }
    }
}

/// Validate a batch of runtime JSONL traces against `ir` and measure checkpoint & fault-branch
/// coverage against the BFS-reachable universe of `ir`.
pub fn compute_trace_coverage(
    ir: &IrModule,
    traces: &[(&str, &str)],
    cfg: &CheckConfig,
) -> Result<TraceCoverageReport, Diagnostic> {
    let model = check_module(ir, cfg)?;
    if let Some(cex) = model.violation {
        return Err(Diagnostic::new(
            None,
            "E_COV_BROKEN_SPEC",
            format!(
                "cannot measure trace coverage against a spec that fails invariant [{}]: {}",
                cex.invariant_id, cex.business_description
            ),
        ));
    }

    let mut total_events = 0usize;
    let mut observed_cps: BTreeSet<String> = BTreeSet::new();
    let mut observed_outcomes: BTreeSet<(String, String)> = BTreeSet::new();
    let mut invalid_traces = Vec::new();

    for &(label, jsonl) in traces {
        let rep = validate_jsonl_trace(ir, jsonl)?;
        total_events += rep.lines_checked;
        if let Some(err) = rep.failure {
            invalid_traces.push((label.to_string(), err));
            continue;
        }
        for cp in rep.checkpoints_observed {
            observed_cps.insert(cp);
        }
        for out in rep.outcomes_observed {
            observed_outcomes.insert(out);
        }
    }

    let covered_checkpoints: BTreeSet<String> = model
        .reachable_checkpoints
        .intersection(&observed_cps)
        .cloned()
        .collect();
    let missing_checkpoints: Vec<String> = model
        .reachable_checkpoints
        .difference(&covered_checkpoints)
        .cloned()
        .collect();

    let covered_outcomes: BTreeSet<(String, String)> = model
        .reachable_outcomes
        .intersection(&observed_outcomes)
        .cloned()
        .collect();
    let missing_outcomes: Vec<(String, String)> = model
        .reachable_outcomes
        .difference(&covered_outcomes)
        .cloned()
        .collect();

    Ok(TraceCoverageReport {
        total_traces: traces.len(),
        total_events,
        reachable_checkpoints: model.reachable_checkpoints,
        covered_checkpoints,
        missing_checkpoints,
        reachable_outcomes: model.reachable_outcomes,
        covered_outcomes,
        missing_outcomes,
        invalid_traces,
    })
}

/// Validate an actual runtime JSONL execution log against an `.ilvm` specification.
/// Zero-intrusion CI gate: verifies call preconditions, exact checkpoint/effect ordering,
/// optional state projection alignment, CALM monotonicity, and every declared invariant.
pub fn validate_jsonl_trace(ir: &IrModule, jsonl: &str) -> Result<TraceCheckReport, Diagnostic> {
    let mut state = build_initial_state(ir)?;
    let mut lines_checked = 0usize;
    let mut checkpoints_observed = Vec::new();
    let mut outcomes_observed = BTreeSet::new();

    if let Some((inv_id, desc)) = check_all_invariants(ir, &state)? {
        return Ok(TraceCheckReport {
            lines_checked: 0,
            checkpoints_observed,
            outcomes_observed,
            final_state_summary: state.format_summary(),
            failure: Some(Diagnostic::new(
                None,
                "E_TRACE_INVARIANT",
                format!("initial state violates {inv_id}: {desc}"),
            )),
        });
    }

    for (idx, raw_line) in jsonl.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with("//") || line.starts_with('#') {
            continue;
        }
        let jval = parse_json(line).map_err(|msg| {
            Diagnostic::new(
                None,
                "E_TRACE_JSON",
                format!("line {line_no}: invalid JSON: {msg}"),
            )
        })?;
        let obj = match jval {
            JsonVal::Object(m) => m,
            _ => {
                return Ok(TraceCheckReport {
                    lines_checked,
                    checkpoints_observed,
                    outcomes_observed,
                    final_state_summary: state.format_summary(),
                    failure: Some(Diagnostic::new(
                        None,
                        "E_TRACE_JSON",
                        format!("line {line_no}: expected JSON object"),
                    )),
                });
            }
        };

        let kind = match obj.get("kind") {
            Some(JsonVal::Str(s)) => s.as_str(),
            _ => {
                return Ok(TraceCheckReport {
                    lines_checked,
                    checkpoints_observed,
                    outcomes_observed,
                    final_state_summary: state.format_summary(),
                    failure: Some(Diagnostic::new(
                        None,
                        "E_TRACE_SCHEMA",
                        format!("line {line_no}: missing string field 'kind'"),
                    )),
                });
            }
        };

        let prev_state = state.clone();
        lines_checked += 1;

        match kind {
            "start" => {
                if let Some(frame) = state.primary_frame() {
                    return Ok(fail_report(
                        lines_checked,
                        checkpoints_observed,
                        outcomes_observed,
                        &state,
                        "E_TRACE_BUSY",
                        format!(
                            "line {line_no}: observed 'start' while flow '{}' is still parked at '@{}'",
                            frame.flow, frame.checkpoint
                        ),
                    ));
                }
                let Some(JsonVal::Str(flow_name)) = obj.get("flow") else {
                    return Ok(fail_report(
                        lines_checked,
                        checkpoints_observed,
                        outcomes_observed,
                        &state,
                        "E_TRACE_SCHEMA",
                        format!("line {line_no}: 'start' event requires string field 'flow'"),
                    ));
                };
                let Some(flow) = ir.flows.iter().find(|f| f.name == *flow_name) else {
                    return Ok(fail_report(
                        lines_checked,
                        checkpoints_observed,
                        outcomes_observed,
                        &state,
                        "E_TRACE_UNKNOWN_FLOW",
                        format!("line {line_no}: unknown flow '{flow_name}'"),
                    ));
                };
                let mut locals = BTreeMap::new();
                let args_obj = match obj.get("args") {
                    Some(JsonVal::Object(m)) => Some(m),
                    _ => None,
                };
                for p in &flow.params {
                    let Some(raw) = args_obj.and_then(|m| m.get(&p.name)) else {
                        return Ok(fail_report(
                            lines_checked,
                            checkpoints_observed,
                            outcomes_observed,
                            &state,
                            "E_TRACE_MISSING_ARG",
                            format!(
                                "line {line_no}: flow '{flow_name}' missing argument '{}'",
                                p.name
                            ),
                        ));
                    };
                    let val = match json_to_typed_value(raw, &p.ty, ir) {
                        Ok(v) => v,
                        Err(msg) => {
                            return Ok(fail_report(
                                lines_checked,
                                checkpoints_observed,
                                outcomes_observed,
                                &state,
                                "E_TRACE_ARG_TYPE",
                                format!("line {line_no}: arg '{}': {msg}", p.name),
                            ));
                        }
                    };
                    locals.insert(p.name.clone(), val);
                }
                if let Some(req) = &flow.requires {
                    let ok = eval_expr(req, ir, &state.fields, &locals, Some(&TypeExpr::Bool))?;
                    if ok != Value::Bool(true) {
                        return Ok(fail_report(
                            lines_checked,
                            checkpoints_observed,
                            outcomes_observed,
                            &state,
                            "E_TRACE_PRECOND",
                            format!(
                                "line {line_no}: flow '{flow_name}' called when precondition is FALSE (state: {})",
                                state.format_summary()
                            ),
                        ));
                    }
                }
                let next_frame =
                    exec_trace_actions(ir, &flow.name, &flow.start, &mut state.fields, &mut locals)?;
                state.active_frames = next_frame.into_iter().collect();
                if let Some(frame) = state.primary_frame() {
                    checkpoints_observed.push(frame.checkpoint.clone());
                }
            }
            "effect_ok" | "effect_rejected" | "effect_ambiguous" | "effect_cancel" => {
                let Some(frame) = (!state.active_frames.is_empty()).then(|| state.active_frames.remove(0)) else {
                    return Ok(fail_report(
                        lines_checked,
                        checkpoints_observed,
                        outcomes_observed,
                        &state,
                        "E_TRACE_NO_CHECKPOINT",
                        format!(
                            "line {line_no}: observed '{kind}' when machine is Idle (no pending effect)"
                        ),
                    ));
                };
                let Some(JsonVal::Str(obs_eff)) = obj.get("effect") else {
                    return Ok(fail_report(
                        lines_checked,
                        checkpoints_observed,
                        outcomes_observed,
                        &state,
                        "E_TRACE_SCHEMA",
                        format!("line {line_no}: '{kind}' requires string field 'effect'"),
                    ));
                };
                if obs_eff != &frame.pending_effect {
                    return Ok(fail_report(
                        lines_checked,
                        checkpoints_observed,
                        outcomes_observed,
                        &state,
                        "E_TRACE_EFFECT_MISMATCH",
                        format!(
                            "line {line_no}: protocol violation at '@{}' — spec expects effect '{}', but runtime executed '{}'",
                            frame.checkpoint, frame.pending_effect, obs_eff
                        ),
                    ));
                }
                let (_, cp) = ir.find_checkpoint(&frame.checkpoint).ok_or_else(|| {
                    Diagnostic::new(None, "E_TRACE_INTERNAL", "missing checkpoint")
                })?;
                let eff = &ir.effects[&frame.pending_effect];
                let cp_label = frame.checkpoint.clone();
                let mut locals = frame.locals.clone();

                match kind {
                    "effect_ok" => {
                        outcomes_observed.insert((cp_label, "Ok".to_string()));
                        apply_effect_model(ir, eff, &frame.pending_args, &mut state.fields)?;
                        if let Some((bname, bty)) = &cp.bind {
                            let val = match obj.get("value") {
                                Some(raw) => match json_to_typed_value(raw, bty, ir) {
                                    Ok(v) => v,
                                    Err(msg) => {
                                        return Ok(fail_report(
                                            lines_checked,
                                            checkpoints_observed,
                                            outcomes_observed,
                                            &state,
                                            "E_TRACE_VALUE_TYPE",
                                            format!("line {line_no}: 'value': {msg}"),
                                        ));
                                    }
                                },
                                None if *bty == TypeExpr::Unit => Value::Unit,
                                None => {
                                    return Ok(fail_report(
                                        lines_checked,
                                        checkpoints_observed,
                                        outcomes_observed,
                                        &state,
                                        "E_TRACE_MISSING_VALUE",
                                        format!(
                                            "line {line_no}: effect '{}' returns '{}', missing 'value'",
                                            eff.name, bty
                                        ),
                                    ));
                                }
                            };
                            locals.insert(bname.clone(), val);
                        }
                        state.active_frames = exec_trace_actions(
                            ir,
                            &frame.flow,
                            &cp.on_ok,
                            &mut state.fields,
                            &mut locals,
                        )?
                        .into_iter()
                        .collect();
                    }
                    "effect_rejected" => {
                        outcomes_observed.insert((cp_label, "Rejected".to_string()));
                        if let Some((rname, rty)) = &cp.rejected_bind
                            && let Some(raw_code) = obj.get("code")
                            && let Ok(v) = json_to_typed_value(raw_code, rty, ir)
                        {
                            locals.insert(rname.clone(), v);
                        }
                        state.active_frames = exec_trace_actions(
                            ir,
                            &frame.flow,
                            &cp.on_rejected,
                            &mut state.fields,
                            &mut locals,
                        )?
                        .into_iter()
                        .collect();
                    }
                    "effect_ambiguous" => {
                        let applied = matches!(obj.get("applied"), Some(JsonVal::Bool(true)));
                        outcomes_observed.insert((
                            cp_label,
                            if applied {
                                "Ambiguous(applied=true)".to_string()
                            } else {
                                "Ambiguous(applied=false)".to_string()
                            },
                        ));
                        if applied {
                            apply_effect_model(ir, eff, &frame.pending_args, &mut state.fields)?;
                        }
                        state.active_frames = exec_trace_actions(
                            ir,
                            &frame.flow,
                            &cp.on_ambiguous,
                            &mut state.fields,
                            &mut locals,
                        )?
                        .into_iter()
                        .collect();
                    }
                    "effect_cancel" => {
                        let applied = matches!(obj.get("applied"), Some(JsonVal::Bool(true)));
                        outcomes_observed.insert((
                            cp_label,
                            if applied {
                                "Cancel(applied=true)".to_string()
                            } else {
                                "Cancel(applied=false)".to_string()
                            },
                        ));
                        if applied {
                            apply_effect_model(ir, eff, &frame.pending_args, &mut state.fields)?;
                        }
                        // Frame stays parked in the durable outbox after async cancellation / crash
                        state.active_frames = vec![frame];
                    }
                    _ => unreachable!(),
                }
                if kind != "effect_cancel"
                    && let Some(next_f) = state.primary_frame()
                {
                    checkpoints_observed.push(next_f.checkpoint.clone());
                }
            }
            other => {
                return Ok(fail_report(
                    lines_checked,
                    checkpoints_observed,
                    outcomes_observed,
                    &state,
                    "E_TRACE_UNKNOWN_KIND",
                    format!(
                        "line {line_no}: unknown event kind '{other}' (expected start, effect_ok, effect_rejected, effect_ambiguous, effect_cancel)"
                    ),
                ));
            }
        }

        // 1. Check CALM monotonic fields
        for sf in &ir.fields {
            if sf.monotonic
                && let (Some(Value::U64(a)), Some(Value::U64(b))) =
                    (prev_state.fields.get(&sf.name), state.fields.get(&sf.name))
                && b < a
            {
                return Ok(fail_report(
                    lines_checked,
                    checkpoints_observed,
                    outcomes_observed,
                    &state,
                    "E_TRACE_MONOTONIC",
                    format!(
                        "line {line_no}: monotonic field '{}' decreased from {a} to {b}",
                        sf.name
                    ),
                ));
            }
        }

        // 2. Check all declared invariants
        if let Some((inv_id, desc)) = check_all_invariants(ir, &state)? {
            return Ok(fail_report(
                lines_checked,
                checkpoints_observed,
                outcomes_observed,
                &state,
                "E_TRACE_INVARIANT",
                format!(
                    "line {line_no}: invariant [{inv_id}] violated — {desc} (state: {})",
                    state.format_summary()
                ),
            ));
        }

        // 3. Optional runtime state drift check (`expect_state`)
        if let Some(JsonVal::Object(expected_map)) = obj.get("expect_state") {
            for (fname, raw_expected) in expected_map {
                let Some(sf) = ir.fields.iter().find(|f| &f.name == fname) else {
                    return Ok(fail_report(
                        lines_checked,
                        checkpoints_observed,
                        outcomes_observed,
                        &state,
                        "E_TRACE_UNKNOWN_FIELD",
                        format!("line {line_no}: expect_state references unknown field '{fname}'"),
                    ));
                };
                let expected_val = match json_to_typed_value(raw_expected, &sf.ty, ir) {
                    Ok(v) => v,
                    Err(msg) => {
                        return Ok(fail_report(
                            lines_checked,
                            checkpoints_observed,
                            outcomes_observed,
                            &state,
                            "E_TRACE_FIELD_TYPE",
                            format!("line {line_no}: expect_state.{fname}: {msg}"),
                        ));
                    }
                };
                if let Some(actual_val) = state.fields.get(fname)
                    && actual_val != &expected_val
                {
                    return Ok(fail_report(
                        lines_checked,
                        checkpoints_observed,
                        outcomes_observed,
                        &state,
                        "E_TRACE_STATE_DRIFT",
                        format!(
                            "line {line_no}: state drift on '{fname}' — runtime reported {expected_val}, spec predicts {actual_val}"
                        ),
                    ));
                }
            }
        }
    }

    Ok(TraceCheckReport {
        lines_checked,
        checkpoints_observed,
        outcomes_observed,
        final_state_summary: state.format_summary(),
        failure: None,
    })
}

fn fail_report(
    lines_checked: usize,
    checkpoints_observed: Vec<String>,
    outcomes_observed: BTreeSet<(String, String)>,
    state: &MachineState,
    code: &str,
    msg: String,
) -> TraceCheckReport {
    TraceCheckReport {
        lines_checked,
        checkpoints_observed,
        outcomes_observed,
        final_state_summary: state.format_summary(),
        failure: Some(Diagnostic::new(None, code, msg)),
    }
}

fn apply_effect_model(
    ir: &IrModule,
    eff: &crate::ast::EffectDecl,
    args: &[Value],
    fields: &mut BTreeMap<String, Value>,
) -> Result<(), Diagnostic> {
    if eff.apply.is_empty() {
        return Ok(());
    }
    let mut locals = BTreeMap::new();
    for (p, v) in eff.params.iter().zip(args.iter()) {
        locals.insert(p.name.clone(), v.clone());
    }
    exec_raw_apply(ir, &eff.apply, fields, &mut locals)
}

fn exec_raw_apply(
    ir: &IrModule,
    stmts: &[crate::ast::Stmt],
    fields: &mut BTreeMap<String, Value>,
    locals: &mut BTreeMap<String, Value>,
) -> Result<(), Diagnostic> {
    for stmt in stmts {
        match stmt {
            crate::ast::Stmt::Let { name, expr, .. } => {
                let v = eval_expr(expr, ir, fields, locals, None)?;
                locals.insert(name.clone(), v);
            }
            crate::ast::Stmt::Assign { field, expr, .. } => {
                let expected = ir.fields.iter().find(|f| f.name == *field).map(|f| &f.ty);
                let v = eval_expr(expr, ir, fields, locals, expected)?;
                fields.insert(field.clone(), v);
            }
            crate::ast::Stmt::SetInsert { field, expr, .. } => {
                let elem_ty = ir.fields.iter().find(|f| f.name == *field).and_then(|f| {
                    if let TypeExpr::Set(inner) = &f.ty {
                        Some(inner.as_ref())
                    } else {
                        None
                    }
                });
                let v = eval_expr(expr, ir, fields, locals, elem_ty)?;
                if let Some(Value::Set(set)) = fields.get_mut(field) {
                    set.insert(v);
                }
            }
            crate::ast::Stmt::MapInsert {
                field, key, value, ..
            } => {
                let (k_ty, v_ty) = ir
                    .fields
                    .iter()
                    .find(|f| f.name == *field)
                    .and_then(|f| {
                        if let TypeExpr::Map(k, v) = &f.ty {
                            Some((Some(k.as_ref()), Some(v.as_ref())))
                        } else {
                            None
                        }
                    })
                    .unwrap_or((None, None));
                let kv = eval_expr(key, ir, fields, locals, k_ty)?;
                let vv = eval_expr(value, ir, fields, locals, v_ty)?;
                if let Some(Value::Map(map)) = fields.get_mut(field) {
                    map.insert(kv, vv);
                }
            }
            crate::ast::Stmt::SetRemove { field, expr, .. } => {
                let elem_ty = ir.fields.iter().find(|f| f.name == *field).and_then(|f| {
                    match &f.ty {
                        TypeExpr::Set(inner) => Some(inner.as_ref()),
                        TypeExpr::Map(k, _) => Some(k.as_ref()),
                        _ => None,
                    }
                });
                let v = eval_expr(expr, ir, fields, locals, elem_ty)?;
                match fields.get_mut(field) {
                    Some(Value::Set(set)) => {
                        set.remove(&v);
                    }
                    Some(Value::Map(map)) => {
                        map.remove(&v);
                    }
                    _ => {}
                }
            }
            crate::ast::Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let c = eval_expr(cond, ir, fields, locals, Some(&TypeExpr::Bool))?;
                if c == Value::Bool(true) {
                    exec_raw_apply(ir, then_body, fields, locals)?;
                } else {
                    exec_raw_apply(ir, else_body, fields, locals)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

enum TraceExecOutcome {
    Continue,
    Returned,
    Parked(ActiveFrame),
}

fn exec_trace_actions(
    ir: &IrModule,
    flow_name: &str,
    actions: &[IrAction],
    fields: &mut BTreeMap<String, Value>,
    locals: &mut BTreeMap<String, Value>,
) -> Result<Option<ActiveFrame>, Diagnostic> {
    match exec_trace_actions_inner(ir, flow_name, actions, fields, locals)? {
        TraceExecOutcome::Parked(f) => Ok(Some(f)),
        TraceExecOutcome::Continue | TraceExecOutcome::Returned => Ok(None),
    }
}

fn exec_trace_actions_inner(
    ir: &IrModule,
    flow_name: &str,
    actions: &[IrAction],
    fields: &mut BTreeMap<String, Value>,
    locals: &mut BTreeMap<String, Value>,
) -> Result<TraceExecOutcome, Diagnostic> {
    for action in actions {
        match action {
            IrAction::Let { name, expr } => {
                let v = eval_expr(expr, ir, fields, locals, None)?;
                locals.insert(name.clone(), v);
            }
            IrAction::Assign { field, expr } => {
                let expected = ir.fields.iter().find(|f| f.name == *field).map(|f| &f.ty);
                let v = eval_expr(expr, ir, fields, locals, expected)?;
                fields.insert(field.clone(), v);
            }
            IrAction::SetInsert { field, expr } => {
                let elem_ty = ir.fields.iter().find(|f| f.name == *field).and_then(|f| {
                    if let TypeExpr::Set(inner) = &f.ty {
                        Some(inner.as_ref())
                    } else {
                        None
                    }
                });
                let v = eval_expr(expr, ir, fields, locals, elem_ty)?;
                if let Some(Value::Set(set)) = fields.get_mut(field) {
                    set.insert(v);
                }
            }
            IrAction::MapInsert { field, key, value } => {
                let (k_ty, v_ty) = ir
                    .fields
                    .iter()
                    .find(|f| f.name == *field)
                    .and_then(|f| {
                        if let TypeExpr::Map(k, v) = &f.ty {
                            Some((Some(k.as_ref()), Some(v.as_ref())))
                        } else {
                            None
                        }
                    })
                    .unwrap_or((None, None));
                let kv = eval_expr(key, ir, fields, locals, k_ty)?;
                let vv = eval_expr(value, ir, fields, locals, v_ty)?;
                if let Some(Value::Map(map)) = fields.get_mut(field) {
                    map.insert(kv, vv);
                }
            }
            IrAction::SetRemove { field, expr } => {
                let elem_ty = ir.fields.iter().find(|f| f.name == *field).and_then(|f| {
                    match &f.ty {
                        TypeExpr::Set(inner) => Some(inner.as_ref()),
                        TypeExpr::Map(k, _) => Some(k.as_ref()),
                        _ => None,
                    }
                });
                let v = eval_expr(expr, ir, fields, locals, elem_ty)?;
                match fields.get_mut(field) {
                    Some(Value::Set(set)) => {
                        set.remove(&v);
                    }
                    Some(Value::Map(map)) => {
                        map.remove(&v);
                    }
                    _ => {}
                }
            }
            IrAction::If {
                cond,
                then_actions,
                else_actions,
            } => {
                let c = eval_expr(cond, ir, fields, locals, Some(&TypeExpr::Bool))?;
                let branch = if c == Value::Bool(true) {
                    then_actions
                } else {
                    else_actions
                };
                match exec_trace_actions_inner(ir, flow_name, branch, fields, locals)? {
                    TraceExecOutcome::Continue => {}
                    done => return Ok(done),
                }
            }
            IrAction::ParkAt {
                checkpoint,
                captured_locals,
                effect,
                args,
            } => {
                let eff = &ir.effects[effect];
                let mut eval_args = Vec::with_capacity(args.len());
                for (p, a) in eff.params.iter().zip(args.iter()) {
                    eval_args.push(eval_expr(a, ir, fields, locals, Some(&p.ty))?);
                }
                let mut captured = BTreeMap::new();
                for name in captured_locals {
                    if let Some(v) = locals.get(name) {
                        captured.insert(name.clone(), v.clone());
                    }
                }
                return Ok(TraceExecOutcome::Parked(ActiveFrame {
                    flow: flow_name.to_string(),
                    checkpoint: checkpoint.clone(),
                    locals: captured,
                    pending_effect: effect.clone(),
                    pending_args: eval_args,
                    quorum_branches: Vec::new(),
                }));
            }
            IrAction::ParkQuorum {
                checkpoint,
                captured_locals,
                branches,
                ..
            } => {
                let mut q_branches = Vec::with_capacity(branches.len());
                for b in branches {
                    let eff = &ir.effects[&b.effect];
                    let mut eval_args = Vec::with_capacity(b.args.len());
                    for (p, a) in eff.params.iter().zip(b.args.iter()) {
                        eval_args.push(eval_expr(a, ir, fields, locals, Some(&p.ty))?);
                    }
                    q_branches.push(crate::checker::QuorumBranchFrame {
                        effect: b.effect.clone(),
                        args: eval_args,
                        status: crate::checker::QuorumBranchStatus::Pending,
                    });
                }
                let mut captured = BTreeMap::new();
                for name in captured_locals {
                    if let Some(v) = locals.get(name) {
                        captured.insert(name.clone(), v.clone());
                    }
                }
                let first_eff = q_branches
                    .first()
                    .map(|b| b.effect.clone())
                    .unwrap_or_default();
                let first_args = q_branches
                    .first()
                    .map(|b| b.args.clone())
                    .unwrap_or_default();
                return Ok(TraceExecOutcome::Parked(ActiveFrame {
                    flow: flow_name.to_string(),
                    checkpoint: checkpoint.clone(),
                    locals: captured,
                    pending_effect: first_eff,
                    pending_args: first_args,
                    quorum_branches: q_branches,
                }));
            }
            IrAction::ReturnOk(_) | IrAction::ReturnErr(_) => {
                return Ok(TraceExecOutcome::Returned);
            }
        }
    }
    Ok(TraceExecOutcome::Continue)
}

fn json_to_typed_value(j: &JsonVal, ty: &TypeExpr, ir: &IrModule) -> Result<Value, String> {
    match (ty, j) {
        (TypeExpr::Bool, JsonVal::Bool(b)) => Ok(Value::Bool(*b)),
        (TypeExpr::U64, JsonVal::U64(n)) => Ok(Value::U64(*n)),
        (TypeExpr::String, JsonVal::Str(s)) => Ok(Value::Str(s.clone())),
        (TypeExpr::Unit, JsonVal::Null) => Ok(Value::Unit),
        (TypeExpr::Option(_), JsonVal::Null) => Ok(Value::None),
        (TypeExpr::Option(inner), other) => {
            Ok(Value::Some(Box::new(json_to_typed_value(other, inner, ir)?)))
        }
        (TypeExpr::Named(ename), _) if ir.opaques.contains(ename) => {
            Ok(Value::Opaque(ename.clone()))
        }
        (TypeExpr::Named(ename), JsonVal::Str(v)) => {
            if ir
                .enums
                .get(ename)
                .is_some_and(|vs| vs.iter().any(|x| x == v))
            {
                Ok(Value::Enum {
                    enum_name: ename.clone(),
                    variant: v.clone(),
                })
            } else {
                Err(format!("'{v}' is not a valid variant of enum '{ename}'"))
            }
        }
        (TypeExpr::Set(elem_ty), JsonVal::Array(items)) => {
            let mut set = BTreeSet::new();
            for item in items {
                set.insert(json_to_typed_value(item, elem_ty, ir)?);
            }
            Ok(Value::Set(set))
        }
        (expected, actual) => Err(format!("expected {expected}, found {actual:?}")),
    }
}

// --- Zero-dependency deterministic JSON parser ---

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum JsonVal {
    Null,
    Bool(bool),
    U64(u64),
    Str(String),
    Array(Vec<JsonVal>),
    Object(BTreeMap<String, JsonVal>),
}

pub(crate) fn parse_json(src: &str) -> Result<JsonVal, String> {
    let mut p = JsonParser {
        chars: src.chars().collect(),
        pos: 0,
    };
    let v = p.parse_val()?;
    p.skip_ws();
    if p.pos != p.chars.len() {
        return Err("trailing characters after JSON value".to_string());
    }
    Ok(v)
}

struct JsonParser {
    chars: Vec<char>,
    pos: usize,
}

impl JsonParser {
    fn skip_ws(&mut self) {
        while self.pos < self.chars.len() && self.chars[self.pos].is_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn parse_val(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        match self.peek() {
            Some('{') => self.parse_object(),
            Some('[') => self.parse_array(),
            Some('"') => self.parse_string().map(JsonVal::Str),
            Some('t') => self.expect_lit("true", JsonVal::Bool(true)),
            Some('f') => self.expect_lit("false", JsonVal::Bool(false)),
            Some('n') => self.expect_lit("null", JsonVal::Null),
            Some(c) if c.is_ascii_digit() => self.parse_u64().map(JsonVal::U64),
            Some(c) => Err(format!("unexpected char '{c}'")),
            None => Err("unexpected EOF".to_string()),
        }
    }

    fn expect_lit(&mut self, lit: &str, val: JsonVal) -> Result<JsonVal, String> {
        for expected in lit.chars() {
            if self.peek() != Some(expected) {
                return Err(format!("expected '{lit}'"));
            }
            self.pos += 1;
        }
        Ok(val)
    }

    fn parse_u64(&mut self) -> Result<u64, String> {
        let mut s = String::new();
        while let Some(c) = self.peek() {
            if c.is_ascii_digit() {
                s.push(c);
                self.pos += 1;
            } else {
                break;
            }
        }
        s.parse::<u64>().map_err(|_| format!("invalid integer '{s}'"))
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.peek() != Some('"') {
            return Err("expected '\"'".to_string());
        }
        self.pos += 1;
        let mut out = String::new();
        while let Some(c) = self.peek() {
            self.pos += 1;
            if c == '"' {
                return Ok(out);
            }
            if c == '\\' {
                let Some(esc) = self.peek() else {
                    return Err("unterminated escape".to_string());
                };
                self.pos += 1;
                match esc {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    '/' => out.push('/'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    other => return Err(format!("unsupported escape '\\{other}'")),
                }
            } else {
                out.push(c);
            }
        }
        Err("unterminated string".to_string())
    }

    fn parse_array(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(']') {
            self.pos += 1;
            return Ok(JsonVal::Array(items));
        }
        loop {
            items.push(self.parse_val()?);
            self.skip_ws();
            match self.peek() {
                Some(',') => self.pos += 1,
                Some(']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Array(items));
                }
                _ => return Err("expected ',' or ']' in array".to_string()),
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some('}') {
            self.pos += 1;
            return Ok(JsonVal::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(':') {
                return Err("expected ':' after object key".to_string());
            }
            self.pos += 1;
            let val = self.parse_val()?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(',') => self.pos += 1,
                Some('}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Object(map));
                }
                _ => return Err("expected ',' or '}' in object".to_string()),
            }
        }
    }
}
