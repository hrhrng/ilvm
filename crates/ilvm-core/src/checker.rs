use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use crate::ast::{BinOp, Diagnostic, EffectKind, Expr, Stmt, TypeExpr, UnaryOp};
use crate::ir::{IrAction, IrModule};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Value {
    Bool(bool),
    U64(u64),
    Str(String),
    Unit,
    None,
    Some(Box<Value>),
    Enum { enum_name: String, variant: String },
    Set(BTreeSet<Value>),
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool(b) => write!(f, "{b}"),
            Self::U64(n) => write!(f, "{n}"),
            Self::Str(s) => write!(f, "\"{s}\""),
            Self::Unit => write!(f, "()"),
            Self::None => write!(f, "None"),
            Self::Some(v) => write!(f, "Some({v})"),
            Self::Enum { variant, .. } => write!(f, "{variant}"),
            Self::Set(elems) => {
                write!(f, "{{")?;
                for (i, e) in elems.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{e}")?;
                }
                write!(f, "}}")
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ActiveFrame {
    pub flow: String,
    pub checkpoint: String,
    pub locals: BTreeMap<String, Value>,
    pub pending_effect: String,
    pub pending_args: Vec<Value>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MachineState {
    pub fields: BTreeMap<String, Value>,
    pub active_frame: Option<ActiveFrame>,
}

impl MachineState {
    pub fn format_summary(&self) -> String {
        let mut parts = Vec::new();
        for (k, v) in &self.fields {
            parts.push(format!("{k}={v}"));
        }
        if let Some(frame) = &self.active_frame {
            parts.push(format!("at=@{}({})", frame.checkpoint, frame.pending_effect));
        } else {
            parts.push("at=Idle".to_string());
        }
        parts.join(", ")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceStep {
    pub event: String,
    pub state_summary: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Counterexample {
    pub invariant_id: String,
    pub business_description: String,
    pub trace: Vec<TraceStep>,
    pub violating_state: MachineState,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckConfig {
    pub max_states: usize,
    pub max_u64_bound: u64,
}

impl Default for CheckConfig {
    fn default() -> Self {
        Self {
            max_states: 50_000,
            max_u64_bound: 4,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckReport {
    pub states_explored: usize,
    pub edges_explored: usize,
    pub reachable_checkpoints: BTreeSet<String>,
    pub reachable_outcomes: BTreeSet<(String, String)>,
    pub reachable_states: Vec<MachineState>,
    pub violation: Option<Counterexample>,
    pub truncated: bool,
}

impl CheckReport {
    pub fn is_ok(&self) -> bool {
        self.violation.is_none()
    }

    /// Return all declared `@checkpoints` in `ir` that were never reached during BFS
    /// (anti-vacuity dead-flow / dead-branch detector).
    pub fn unreachable_checkpoints(&self, ir: &IrModule) -> Vec<String> {
        let mut dead = Vec::new();
        for flow in &ir.flows {
            for cp in &flow.checkpoints {
                if !self.reachable_checkpoints.contains(&cp.label) {
                    dead.push(cp.label.clone());
                }
            }
        }
        dead
    }
}

/// Deterministic structured JSON formatter for `ilvm check --format json` (AI CEGIS loop).
pub fn format_check_report_json(ir: &IrModule, report: &CheckReport) -> String {
    let mut out = String::new();
    let dead = report.unreachable_checkpoints(ir);
    out.push_str("{\n");
    out.push_str(&format!(
        "  \"status\": \"{}\",\n",
        if report.is_ok() { "OK" } else { "FAIL" }
    ));
    out.push_str(&format!("  \"module\": \"{}\",\n", json_esc(&ir.name)));
    out.push_str(&format!("  \"version\": {},\n", ir.version));
    out.push_str(&format!("  \"states_explored\": {},\n", report.states_explored));
    out.push_str(&format!("  \"edges_explored\": {},\n", report.edges_explored));
    out.push_str(&format!("  \"truncated\": {},\n", report.truncated));
    let cps: Vec<String> = report
        .reachable_checkpoints
        .iter()
        .map(|s| format!("\"{}\"", json_esc(s)))
        .collect();
    out.push_str(&format!("  \"reachable_checkpoints\": [{}],\n", cps.join(", ")));
    let dead_json: Vec<String> = dead
        .iter()
        .map(|s| format!("\"{}\"", json_esc(s)))
        .collect();
    out.push_str(&format!(
        "  \"unreachable_checkpoints\": [{}],\n",
        dead_json.join(", ")
    ));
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
        out.push_str(&format!(
            "    \"violating_state\": \"{}\",\n",
            json_esc(&cex.violating_state.format_summary())
        ));
        let hint = if cex.trace.iter().any(|s| s.event.contains("Ambiguous(applied=true)")) {
            "A mutating effect may have applied remotely before timing out (`Ambiguous(applied=true)`). Fence or reconcile before falling back."
        } else if cex.invariant_id == "CALM_MONOTONIC" {
            "A `monotonic` field decreased. Ensure monotonic tokens/counters only advance."
        } else {
            "Ensure fencing/preconditions run BEFORE mutating downstream state so the invariant holds across Ok/Rejected/Ambiguous/Cancel branches."
        };
        out.push_str(&format!("    \"fix_hint\": \"{}\",\n", json_esc(hint)));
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

/// Convert a BFS `Counterexample` into a canonical JSONL trace file that can be persisted
/// in `--counterexamples-dir` and replayed in <1ms via `validate_jsonl_trace` (CEGIS bank).
pub fn counterexample_to_jsonl(cex: &Counterexample, ir: &IrModule) -> String {
    let mut lines = Vec::new();
    lines.push(format!(
        "// CEGIS counterexample for module `{}` v{} violating [{}] — {}",
        ir.name, ir.version, cex.invariant_id, cex.business_description
    ));
    for step in &cex.trace {
        let ev = step.event.as_str();
        if ev == "Init" {
            continue;
        }
        if let Some(rest) = ev.strip_prefix("call ")
            && let Some((fname, raw_args)) = rest.split_once('(')
            && let Some(args_inner) = raw_args.strip_suffix(')')
            && let Some(flow) = ir.flows.iter().find(|f| f.name == fname)
        {
            let vals: Vec<&str> = if args_inner.trim().is_empty() {
                Vec::new()
            } else {
                args_inner.split(", ").collect()
            };
            let mut kv = Vec::new();
            for (p, v) in flow.params.iter().zip(vals.iter()) {
                let jval = format_bfs_val_as_json(v);
                kv.push(format!("\"{}\":{}", json_esc(&p.name), jval));
            }
            lines.push(format!(
                "{{\"kind\":\"start\",\"flow\":\"{}\",\"args\":{{{}}}}}",
                json_esc(fname),
                kv.join(",")
            ));
            continue;
        }
        if let Some(rest) = ev.strip_prefix('@')
            && let Some((left, right)) = rest.split_once(" -> ")
            && let Some((_, eff_name)) = left.split_once(' ')
        {
            if let Some(val_inner) = right.strip_prefix("Ok(").and_then(|s| s.strip_suffix(')')) {
                if val_inner == "()" {
                    lines.push(format!(
                        "{{\"kind\":\"effect_ok\",\"effect\":\"{}\"}}",
                        json_esc(eff_name)
                    ));
                } else {
                    lines.push(format!(
                        "{{\"kind\":\"effect_ok\",\"effect\":\"{}\",\"value\":{}}}",
                        json_esc(eff_name),
                        format_bfs_val_as_json(val_inner)
                    ));
                }
            } else if right == "Rejected" {
                lines.push(format!(
                    "{{\"kind\":\"effect_rejected\",\"effect\":\"{}\"}}",
                    json_esc(eff_name)
                ));
            } else if right == "Ambiguous(applied=false)" {
                lines.push(format!(
                    "{{\"kind\":\"effect_ambiguous\",\"effect\":\"{}\",\"applied\":false}}",
                    json_esc(eff_name)
                ));
            } else if right == "Ambiguous(applied=true)" {
                lines.push(format!(
                    "{{\"kind\":\"effect_ambiguous\",\"effect\":\"{}\",\"applied\":true}}",
                    json_esc(eff_name)
                ));
            } else if right == "Cancel(applied=true)" {
                lines.push(format!(
                    "{{\"kind\":\"effect_cancel\",\"effect\":\"{}\",\"applied\":true}}",
                    json_esc(eff_name)
                ));
            }
        }
    }
    let mut out = lines.join("\n");
    out.push('\n');
    out
}

fn format_bfs_val_as_json(raw: &str) -> String {
    let t = raw.trim();
    if t == "true"
        || t == "false"
        || t.parse::<u64>().is_ok()
        || (t.starts_with('"') && t.ends_with('"'))
    {
        t.to_string()
    } else {
        format!("\"{}\"", json_esc(t))
    }
}

pub(crate) fn json_esc(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

pub fn check_module(ir: &IrModule, cfg: &CheckConfig) -> Result<CheckReport, Diagnostic> {
    let init = build_initial_state(ir)?;

    if let Some((inv_id, desc)) = check_all_invariants(ir, &init)? {
        return Ok(CheckReport {
            states_explored: 1,
            edges_explored: 0,
            reachable_checkpoints: BTreeSet::new(),
            reachable_outcomes: BTreeSet::new(),
            reachable_states: vec![init.clone()],
            violation: Some(Counterexample {
                invariant_id: inv_id,
                business_description: desc,
                trace: vec![TraceStep {
                    event: "Init".to_string(),
                    state_summary: init.format_summary(),
                }],
                violating_state: init,
            }),
            truncated: false,
        });
    }

    let mut visited: BTreeSet<MachineState> = BTreeSet::new();
    let mut parents: BTreeMap<MachineState, (Option<MachineState>, String)> = BTreeMap::new();
    let mut queue: VecDeque<MachineState> = VecDeque::new();
    let mut reachable_checkpoints = BTreeSet::new();
    let mut reachable_outcomes = BTreeSet::new();
    let mut reachable_states = Vec::new();
    let mut edges_explored = 0usize;
    let mut truncated = false;

    visited.insert(init.clone());
    parents.insert(init.clone(), (None, "Init".to_string()));
    queue.push_back(init);

    while let Some(state) = queue.pop_front() {
        if let Some(frame) = &state.active_frame {
            reachable_checkpoints.insert(frame.checkpoint.clone());
        }
        reachable_states.push(state.clone());

        if visited.len() >= cfg.max_states {
            truncated = true;
            break;
        }

        let transitions = next_transitions(ir, &state, cfg)?;
        for (event, outcome_tag, next_state) in transitions {
            edges_explored += 1;
            if let (Some(frame), Some(tag)) = (&state.active_frame, outcome_tag) {
                reachable_outcomes.insert((frame.checkpoint.clone(), tag));
            }

            // Check CALM monotonic fields on every single transition
            if let Some(mono_violation) = check_monotonicity(ir, &state, &next_state) {
                let mut trace = reconstruct_trace(&parents, &state);
                trace.push(TraceStep {
                    event,
                    state_summary: next_state.format_summary(),
                });
                return Ok(CheckReport {
                    states_explored: visited.len(),
                    edges_explored,
                    reachable_checkpoints,
                    reachable_outcomes,
                    reachable_states,
                    violation: Some(Counterexample {
                        invariant_id: "CALM_MONOTONIC".to_string(),
                        business_description: mono_violation,
                        trace,
                        violating_state: next_state,
                    }),
                    truncated: false,
                });
            }

            // Check all declared invariants on every reachable state
            if let Some((inv_id, desc)) = check_all_invariants(ir, &next_state)? {
                let mut trace = reconstruct_trace(&parents, &state);
                trace.push(TraceStep {
                    event,
                    state_summary: next_state.format_summary(),
                });
                return Ok(CheckReport {
                    states_explored: visited.len(),
                    edges_explored,
                    reachable_checkpoints,
                    reachable_outcomes,
                    reachable_states,
                    violation: Some(Counterexample {
                        invariant_id: inv_id,
                        business_description: desc,
                        trace,
                        violating_state: next_state,
                    }),
                    truncated: false,
                });
            }

            if !visited.contains(&next_state) && visited.len() < cfg.max_states {
                visited.insert(next_state.clone());
                parents.insert(next_state.clone(), (Some(state.clone()), event));
                queue.push_back(next_state);
            }
        }
    }

    Ok(CheckReport {
        states_explored: visited.len(),
        edges_explored,
        reachable_checkpoints,
        reachable_outcomes,
        reachable_states,
        violation: None,
        truncated,
    })
}

pub fn build_initial_state(ir: &IrModule) -> Result<MachineState, Diagnostic> {
    let mut fields = BTreeMap::new();
    let empty_locals = BTreeMap::new();
    for sf in &ir.fields {
        let val = eval_expr(&sf.init, ir, &fields, &empty_locals, Some(&sf.ty))?;
        fields.insert(sf.name.clone(), val);
    }
    Ok(MachineState {
        fields,
        active_frame: None,
    })
}

pub fn check_all_invariants(
    ir: &IrModule,
    state: &MachineState,
) -> Result<Option<(String, String)>, Diagnostic> {
    let empty_locals = BTreeMap::new();
    for inv in &ir.invariants {
        let val = eval_expr(
            &inv.expr,
            ir,
            &state.fields,
            &empty_locals,
            Some(&TypeExpr::Bool),
        )?;
        match val {
            Value::Bool(true) => {}
            Value::Bool(false) => {
                return Ok(Some((inv.id.clone(), inv.description.clone())));
            }
            other => {
                return Err(Diagnostic::new(
                    Some(inv.span),
                    "E_EVAL_INV",
                    format!("invariant '{}' evaluated to non-bool value {other}", inv.id),
                ));
            }
        }
    }
    Ok(None)
}

pub(crate) fn check_monotonicity(ir: &IrModule, prev: &MachineState, next: &MachineState) -> Option<String> {
    for sf in &ir.fields {
        if sf.monotonic
            && let (Some(Value::U64(a)), Some(Value::U64(b))) =
                (prev.fields.get(&sf.name), next.fields.get(&sf.name))
            && b < a
        {
            return Some(format!(
                "monotonic field '{}' decreased from {} to {}",
                sf.name, a, b
            ));
        }
    }
    None
}

pub(crate) fn reconstruct_trace(
    parents: &BTreeMap<MachineState, (Option<MachineState>, String)>,
    target: &MachineState,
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

pub(crate) fn next_transitions(
    ir: &IrModule,
    state: &MachineState,
    cfg: &CheckConfig,
) -> Result<Vec<(String, Option<String>, MachineState)>, Diagnostic> {
    let mut out = Vec::new();

    match &state.active_frame {
        None => {
            for flow in &ir.flows {
                let param_tuples = enumerate_params(ir, &flow.params);
                for args in param_tuples {
                    let mut locals = BTreeMap::new();
                    let mut arg_strs = Vec::new();
                    for (p, v) in flow.params.iter().zip(args.iter()) {
                        locals.insert(p.name.clone(), v.clone());
                        arg_strs.push(format!("{v}"));
                    }
                    if let Some(req) = &flow.requires {
                        let ok = eval_expr(req, ir, &state.fields, &locals, Some(&TypeExpr::Bool))?;
                        if ok != Value::Bool(true) {
                            continue;
                        }
                    }
                    let mut fields = state.fields.clone();
                    let next_frame = exec_actions(
                        ir,
                        &flow.name,
                        &flow.start,
                        &mut fields,
                        &mut locals,
                    )?;
                    if exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                        continue;
                    }
                    out.push((
                        format!("call {}({})", flow.name, arg_strs.join(", ")),
                        None,
                        MachineState {
                            fields,
                            active_frame: next_frame,
                        },
                    ));
                }
            }
        }
        Some(frame) => {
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

            // 1. Outcome::Ok (remote applied + response received)
            let ok_values = sample_effect_return(ir, eff, &frame.pending_args, cfg);
            for ret_val in ok_values {
                let mut fields = state.fields.clone();
                let mut locals = frame.locals.clone();
                run_effect_apply(ir, eff, &frame.pending_args, &mut fields)?;
                if let Some((bname, _)) = &cp.bind {
                    locals.insert(bname.clone(), ret_val.clone());
                }
                let next_frame =
                    exec_actions(ir, &frame.flow, &cp.on_ok, &mut fields, &mut locals)?;
                if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                    out.push((
                        format!("@{} {} -> Ok({})", cp.label, eff.name, ret_val),
                        Some("Ok".to_string()),
                        MachineState {
                            fields,
                            active_frame: next_frame,
                        },
                    ));
                }
            }

            // 2. Outcome::Rejected (guaranteed not applied)
            {
                let mut fields = state.fields.clone();
                let mut locals = frame.locals.clone();
                let next_frame = exec_actions(
                    ir,
                    &frame.flow,
                    &cp.on_rejected,
                    &mut fields,
                    &mut locals,
                )?;
                if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                    out.push((
                        format!("@{} {} -> Rejected", cp.label, eff.name),
                        Some("Rejected".to_string()),
                        MachineState {
                            fields,
                            active_frame: next_frame,
                        },
                    ));
                }
            }

            // 3a. Outcome::Ambiguous (dropped before remote applied)
            {
                let mut fields = state.fields.clone();
                let mut locals = frame.locals.clone();
                let next_frame = exec_actions(
                    ir,
                    &frame.flow,
                    &cp.on_ambiguous,
                    &mut fields,
                    &mut locals,
                )?;
                if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                    out.push((
                        format!("@{} {} -> Ambiguous(applied=false)", cp.label, eff.name),
                        Some("Ambiguous(applied=false)".to_string()),
                        MachineState {
                            fields,
                            active_frame: next_frame,
                        },
                    ));
                }
            }

            // 3b. Outcome::Ambiguous (remote APPLIED, response lost!) — mutating effects only
            if eff.kind == EffectKind::Mutating && !eff.apply.is_empty() {
                let mut fields = state.fields.clone();
                let mut locals = frame.locals.clone();
                run_effect_apply(ir, eff, &frame.pending_args, &mut fields)?;
                let next_frame = exec_actions(
                    ir,
                    &frame.flow,
                    &cp.on_ambiguous,
                    &mut fields,
                    &mut locals,
                )?;
                if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                    out.push((
                        format!("@{} {} -> Ambiguous(applied=true)", cp.label, eff.name),
                        Some("Ambiguous(applied=true)".to_string()),
                        MachineState {
                            fields,
                            active_frame: next_frame,
                        },
                    ));
                }
            }

            // 4. Cancel / Crash after remote applied (frame stays parked in durable Outbox)
            if eff.kind == EffectKind::Mutating && !eff.apply.is_empty() {
                let mut fields = state.fields.clone();
                run_effect_apply(ir, eff, &frame.pending_args, &mut fields)?;
                if fields != state.fields && !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                    out.push((
                        format!("@{} {} -> Cancel(applied=true)", cp.label, eff.name),
                        Some("Cancel(applied=true)".to_string()),
                        MachineState {
                            fields,
                            active_frame: Some(frame.clone()),
                        },
                    ));
                }
            }
        }
    }

    Ok(out)
}

fn exceeds_u64_bound(fields: &BTreeMap<String, Value>, max_u64: u64) -> bool {
    fields
        .values()
        .any(|v| matches!(v, Value::U64(n) if *n > max_u64))
}

fn run_effect_apply(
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
    exec_raw_stmts(ir, &eff.apply, fields, &mut locals)
}

fn exec_raw_stmts(
    ir: &IrModule,
    stmts: &[Stmt],
    fields: &mut BTreeMap<String, Value>,
    locals: &mut BTreeMap<String, Value>,
) -> Result<(), Diagnostic> {
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, expr, .. } => {
                let v = eval_expr(expr, ir, fields, locals, None)?;
                locals.insert(name.clone(), v);
            }
            Stmt::Assign { field, expr, .. } => {
                let expected = ir.fields.iter().find(|f| f.name == *field).map(|f| &f.ty);
                let v = eval_expr(expr, ir, fields, locals, expected)?;
                fields.insert(field.clone(), v);
            }
            Stmt::SetInsert { field, expr, .. } => {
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
            Stmt::SetRemove { field, expr, .. } => {
                let elem_ty = ir.fields.iter().find(|f| f.name == *field).and_then(|f| {
                    if let TypeExpr::Set(inner) = &f.ty {
                        Some(inner.as_ref())
                    } else {
                        None
                    }
                });
                let v = eval_expr(expr, ir, fields, locals, elem_ty)?;
                if let Some(Value::Set(set)) = fields.get_mut(field) {
                    set.remove(&v);
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let c = eval_expr(cond, ir, fields, locals, Some(&TypeExpr::Bool))?;
                if c == Value::Bool(true) {
                    exec_raw_stmts(ir, then_body, fields, locals)?;
                } else {
                    exec_raw_stmts(ir, else_body, fields, locals)?;
                }
            }
            Stmt::Perform { .. } | Stmt::Return { .. } => {}
        }
    }
    Ok(())
}

fn exec_actions(
    ir: &IrModule,
    flow_name: &str,
    actions: &[IrAction],
    fields: &mut BTreeMap<String, Value>,
    locals: &mut BTreeMap<String, Value>,
) -> Result<Option<ActiveFrame>, Diagnostic> {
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
            IrAction::SetRemove { field, expr } => {
                let elem_ty = ir.fields.iter().find(|f| f.name == *field).and_then(|f| {
                    if let TypeExpr::Set(inner) = &f.ty {
                        Some(inner.as_ref())
                    } else {
                        None
                    }
                });
                let v = eval_expr(expr, ir, fields, locals, elem_ty)?;
                if let Some(Value::Set(set)) = fields.get_mut(field) {
                    set.remove(&v);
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
                if let Some(frame) = exec_actions(ir, flow_name, branch, fields, locals)? {
                    return Ok(Some(frame));
                }
            }
            IrAction::ParkAt {
                checkpoint,
                captured_locals,
                effect,
                args,
            } => {
                let eff = ir.effects.get(effect);
                let mut eval_args = Vec::with_capacity(args.len());
                for (i, arg) in args.iter().enumerate() {
                    let expected = eff.and_then(|e| e.params.get(i)).map(|p| &p.ty);
                    eval_args.push(eval_expr(arg, ir, fields, locals, expected)?);
                }
                let mut captured = BTreeMap::new();
                for name in captured_locals {
                    if let Some(v) = locals.get(name) {
                        captured.insert(name.clone(), v.clone());
                    }
                }
                return Ok(Some(ActiveFrame {
                    flow: flow_name.to_string(),
                    checkpoint: checkpoint.clone(),
                    locals: captured,
                    pending_effect: effect.clone(),
                    pending_args: eval_args,
                }));
            }
            IrAction::ReturnOk(_) | IrAction::ReturnErr(_) => {
                return Ok(None);
            }
        }
    }
    Ok(None)
}

fn sample_effect_return(
    ir: &IrModule,
    eff: &crate::ast::EffectDecl,
    args: &[Value],
    cfg: &CheckConfig,
) -> Vec<Value> {
    match &eff.ret {
        TypeExpr::Unit => vec![Value::Unit],
        TypeExpr::Bool => vec![Value::Bool(true), Value::Bool(false)],
        TypeExpr::String => vec![Value::Str("ok".to_string())],
        TypeExpr::U64 => {
            // If the effect's first argument is u64 (e.g., bump_fence(fence + 1) -> u64),
            // return that exact value so model checking stays precise and bounded.
            if let Some(Value::U64(n)) = args.first() {
                vec![Value::U64((*n).min(cfg.max_u64_bound))]
            } else {
                vec![Value::U64(1)]
            }
        }
        TypeExpr::Named(ename) => {
            if let Some(variants) = ir.enums.get(ename) {
                variants
                    .iter()
                    .map(|v| Value::Enum {
                        enum_name: ename.clone(),
                        variant: v.clone(),
                    })
                    .collect()
            } else {
                vec![Value::Unit]
            }
        }
        TypeExpr::Option(_) => vec![Value::None],
        TypeExpr::Set(_) => vec![Value::Set(BTreeSet::new())],
    }
}

fn enumerate_params(ir: &IrModule, params: &[crate::ast::Param]) -> Vec<Vec<Value>> {
    let mut acc = vec![Vec::new()];
    for p in params {
        let domain = match &p.ty {
            TypeExpr::Bool => vec![Value::Bool(false), Value::Bool(true)],
            TypeExpr::U64 => vec![Value::U64(1), Value::U64(2)],
            TypeExpr::String => vec![Value::Str("s1".to_string())],
            TypeExpr::Unit => vec![Value::Unit],
            TypeExpr::Named(ename) => ir
                .enums
                .get(ename)
                .map(|vs| {
                    vs.iter()
                        .map(|v| Value::Enum {
                            enum_name: ename.clone(),
                            variant: v.clone(),
                        })
                        .collect()
                })
                .unwrap_or_default(),
            TypeExpr::Option(_) => vec![Value::None],
            TypeExpr::Set(_) => vec![Value::Set(BTreeSet::new())],
        };
        let mut next_acc = Vec::new();
        for prefix in &acc {
            for v in &domain {
                let mut row = prefix.clone();
                row.push(v.clone());
                next_acc.push(row);
            }
        }
        acc = next_acc;
    }
    acc
}

pub fn eval_expr(
    expr: &Expr,
    ir: &IrModule,
    fields: &BTreeMap<String, Value>,
    locals: &BTreeMap<String, Value>,
    expected: Option<&TypeExpr>,
) -> Result<Value, Diagnostic> {
    match expr {
        Expr::Bool(b) => Ok(Value::Bool(*b)),
        Expr::U64(n) => Ok(Value::U64(*n)),
        Expr::Str(s) => Ok(Value::Str(s.clone())),
        Expr::Unit => Ok(Value::Unit),
        Expr::None => Ok(Value::None),
        Expr::Some(inner) => {
            let exp_inner = match expected {
                Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            Ok(Value::Some(Box::new(eval_expr(
                inner, ir, fields, locals, exp_inner,
            )?)))
        }
        Expr::SetLit(elems) => {
            let exp_elem = match expected {
                Some(TypeExpr::Set(t)) => Some(t.as_ref()),
                _ => None,
            };
            let mut set = BTreeSet::new();
            for e in elems {
                set.insert(eval_expr(e, ir, fields, locals, exp_elem)?);
            }
            Ok(Value::Set(set))
        }
        Expr::Ident(name) => {
            if let Some(v) = locals.get(name) {
                return Ok(v.clone());
            }
            if let Some(v) = fields.get(name) {
                return Ok(v.clone());
            }
            if let Some(TypeExpr::Named(ename)) = expected
                && let Some(vs) = ir.enums.get(ename)
                && vs.iter().any(|v| v == name)
            {
                return Ok(Value::Enum {
                    enum_name: ename.clone(),
                    variant: name.clone(),
                });
            }
            // Fallback: unique enum variant lookup
            let mut matches = Vec::new();
            for (ename, vs) in &ir.enums {
                if vs.iter().any(|v| v == name) {
                    matches.push(ename.clone());
                }
            }
            if matches.len() == 1 {
                return Ok(Value::Enum {
                    enum_name: matches[0].clone(),
                    variant: name.clone(),
                });
            }
            Err(Diagnostic::new(
                None,
                "E_EVAL_IDENT",
                format!("cannot evaluate identifier '{name}'"),
            ))
        }
        Expr::EnumVariant { enum_name, variant } => Ok(Value::Enum {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
        }),
        Expr::Unary {
            op: UnaryOp::Not,
            expr,
        } => match eval_expr(expr, ir, fields, locals, Some(&TypeExpr::Bool))? {
            Value::Bool(b) => Ok(Value::Bool(!b)),
            other => Err(Diagnostic::new(
                None,
                "E_EVAL_UNARY",
                format!("expected bool for '!', got {other}"),
            )),
        },
        Expr::Binary { op, left, right } => match op {
            BinOp::And => {
                let l = eval_expr(left, ir, fields, locals, Some(&TypeExpr::Bool))?;
                if l == Value::Bool(false) {
                    return Ok(Value::Bool(false));
                }
                let r = eval_expr(right, ir, fields, locals, Some(&TypeExpr::Bool))?;
                Ok(Value::Bool(r == Value::Bool(true)))
            }
            BinOp::Or => {
                let l = eval_expr(left, ir, fields, locals, Some(&TypeExpr::Bool))?;
                if l == Value::Bool(true) {
                    return Ok(Value::Bool(true));
                }
                let r = eval_expr(right, ir, fields, locals, Some(&TypeExpr::Bool))?;
                Ok(Value::Bool(r == Value::Bool(true)))
            }
            BinOp::Implies => {
                let l = eval_expr(left, ir, fields, locals, Some(&TypeExpr::Bool))?;
                if l == Value::Bool(false) {
                    return Ok(Value::Bool(true));
                }
                let r = eval_expr(right, ir, fields, locals, Some(&TypeExpr::Bool))?;
                Ok(Value::Bool(r == Value::Bool(true)))
            }
            BinOp::Eq => {
                let l = eval_expr(left, ir, fields, locals, None)?;
                let l_ty = value_type(&l);
                let r = eval_expr(right, ir, fields, locals, l_ty.as_ref())?;
                Ok(Value::Bool(l == r))
            }
            BinOp::Ne => {
                let l = eval_expr(left, ir, fields, locals, None)?;
                let l_ty = value_type(&l);
                let r = eval_expr(right, ir, fields, locals, l_ty.as_ref())?;
                Ok(Value::Bool(l != r))
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Add | BinOp::Sub => {
                let l = eval_expr(left, ir, fields, locals, Some(&TypeExpr::U64))?;
                let r = eval_expr(right, ir, fields, locals, Some(&TypeExpr::U64))?;
                match (l, r) {
                    (Value::U64(a), Value::U64(b)) => match op {
                        BinOp::Lt => Ok(Value::Bool(a < b)),
                        BinOp::Le => Ok(Value::Bool(a <= b)),
                        BinOp::Gt => Ok(Value::Bool(a > b)),
                        BinOp::Ge => Ok(Value::Bool(a >= b)),
                        BinOp::Add => Ok(Value::U64(a.saturating_add(b))),
                        BinOp::Sub => Ok(Value::U64(a.saturating_sub(b))),
                        _ => unreachable!(),
                    },
                    (a, b) => Err(Diagnostic::new(
                        None,
                        "E_EVAL_NUM",
                        format!("expected u64 operands, got {a} and {b}"),
                    )),
                }
            }
        },
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            let recv = eval_expr(receiver, ir, fields, locals, None)?;
            match (recv, method.as_str()) {
                (Value::Set(set), "len") => Ok(Value::U64(set.len() as u64)),
                (Value::Set(set), "contains") => {
                    let elem_ty = set.iter().next().and_then(value_type);
                    let target = eval_expr(&args[0], ir, fields, locals, elem_ty.as_ref())?;
                    Ok(Value::Bool(set.contains(&target)))
                }
                (other, m) => Err(Diagnostic::new(
                    None,
                    "E_EVAL_METHOD",
                    format!("cannot invoke '.{m}()' on {other}"),
                )),
            }
        }
    }
}

fn value_type(v: &Value) -> Option<TypeExpr> {
    match v {
        Value::Bool(_) => Some(TypeExpr::Bool),
        Value::U64(_) => Some(TypeExpr::U64),
        Value::Str(_) => Some(TypeExpr::String),
        Value::Unit => Some(TypeExpr::Unit),
        Value::Enum { enum_name, .. } => Some(TypeExpr::Named(enum_name.clone())),
        _ => None,
    }
}
