use std::collections::BTreeMap;
use std::fmt::Write;

use crate::ast::{Diagnostic, TypeExpr};
use crate::checker::{
    ActiveFrame, CheckConfig, MachineState, Value, build_initial_state, eval_expr,
};
use crate::ir::{IrAction, IrModule, to_pascal_case};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceInput {
    StartFlow {
        flow: String,
        args: BTreeMap<String, Value>,
    },
    ResumeOk {
        effect: String,
        value: Option<Value>,
    },
    ResumeRejected,
    ResumeAmbiguous,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceEffect {
    pub kind: String,
    pub args: BTreeMap<String, Value>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceFinished {
    Ok,
    Err(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceVectorStep {
    pub input: TraceInput,
    pub expected_effects: Vec<TraceEffect>,
    pub expected_checkpoint: Option<String>,
    pub expected_state: BTreeMap<String, Value>,
    pub expected_finished: Option<TraceFinished>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceCase {
    pub name: String,
    pub steps: Vec<TraceVectorStep>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceSuite {
    pub module: String,
    pub version: u64,
    pub initial_state: BTreeMap<String, Value>,
    pub cases: Vec<TraceCase>,
}

/// Deterministically generate a language-agnostic differential replay test suite
/// covering the full happy path plus `Rejected` and `Ambiguous` fault branches
/// at every reachable `@label` checkpoint.
pub fn generate_trace_suite(ir: &IrModule, cfg: &CheckConfig) -> Result<TraceSuite, Diagnostic> {
    let init = build_initial_state(ir)?;
    let mut cases = Vec::new();

    for flow in &ir.flows {
        let Some(first_args) = pick_valid_flow_args(ir, flow, &init)? else {
            continue;
        };

        // 1. Happy path: step through every checkpoint with Ok outcomes
        let mut state = init.clone();
        let mut happy_steps = Vec::new();
        let start_input = TraceInput::StartFlow {
            flow: flow.name.clone(),
            args: first_args.clone(),
        };
        let step0 = run_pure_step(ir, &mut state, &start_input)?;
        happy_steps.push(step0);

        let mut ok_prefixes: Vec<(String, MachineState, Vec<TraceVectorStep>)> = Vec::new();

        for _ in 0..32 {
            let Some(frame) = state.primary_frame().cloned() else {
                break;
            };
            ok_prefixes.push((frame.checkpoint.clone(), state.clone(), happy_steps.clone()));

            let eff = &ir.effects[&frame.pending_effect];
            let ret_val = pick_ok_value(ir, eff, &frame.pending_args, cfg);
            let input = TraceInput::ResumeOk {
                effect: eff.name.clone(),
                value: if eff.ret == TypeExpr::Unit {
                    None
                } else {
                    Some(ret_val)
                },
            };
            let step = run_pure_step(ir, &mut state, &input)?;
            happy_steps.push(step);
        }

        cases.push(TraceCase {
            name: format!("{}_happy_path", flow.name),
            steps: happy_steps,
        });

        // 2. For every reached checkpoint, emit explicit Rejected and Ambiguous replay cases
        for (cp_label, mut snap_state, prefix_steps) in ok_prefixes {
            // Rejected branch
            {
                let mut rej_state = snap_state.clone();
                let mut steps = prefix_steps.clone();
                let step = run_pure_step(ir, &mut rej_state, &TraceInput::ResumeRejected)?;
                steps.push(step);
                cases.push(TraceCase {
                    name: format!("{}_at_{}_rejected", flow.name, cp_label),
                    steps,
                });
            }
            // Ambiguous branch
            {
                let mut steps = prefix_steps;
                let step = run_pure_step(ir, &mut snap_state, &TraceInput::ResumeAmbiguous)?;
                steps.push(step);
                cases.push(TraceCase {
                    name: format!("{}_at_{}_ambiguous", flow.name, cp_label),
                    steps,
                });
            }
        }
    }

    Ok(TraceSuite {
        module: ir.name.clone(),
        version: ir.version,
        initial_state: init.fields,
        cases,
    })
}

fn pick_valid_flow_args(
    ir: &IrModule,
    flow: &crate::ir::IrFlow,
    init: &MachineState,
) -> Result<Option<BTreeMap<String, Value>>, Diagnostic> {
    let mut combos: Vec<Vec<Value>> = vec![Vec::new()];
    for p in &flow.params {
        let domain = match &p.ty {
            TypeExpr::Bool => vec![Value::Bool(true), Value::Bool(false)],
            TypeExpr::U64 => vec![Value::U64(1), Value::U64(2)],
            TypeExpr::String => vec![Value::Str("s1".to_string())],
            TypeExpr::Unit => vec![Value::Unit],
            TypeExpr::Named(ename) => {
                if let Some(vs) = ir.enums.get(ename) {
                    vs.iter()
                        .map(|v| Value::Enum {
                            enum_name: ename.clone(),
                            variant: v.clone(),
                        })
                        .collect()
                } else if ir.opaques.contains(ename) {
                    vec![Value::Opaque(ename.clone())]
                } else {
                    Vec::new()
                }
            }
            TypeExpr::Option(_) => vec![Value::None],
            TypeExpr::Secret(inner) => vec![Value::Secret(Box::new(match inner.as_ref() {
                TypeExpr::U64 => Value::U64(1),
                TypeExpr::Bool => Value::Bool(false),
                _ => Value::Str("redacted".to_string()),
            }))],
            TypeExpr::Set(_) => vec![Value::Set(Default::default())],
            TypeExpr::Map(_, _) => vec![Value::Map(Default::default())],
        };
        let mut next = Vec::new();
        for c in &combos {
            for v in &domain {
                let mut row = c.clone();
                row.push(v.clone());
                next.push(row);
            }
        }
        combos = next;
    }

    for combo in combos {
        let mut map = BTreeMap::new();
        for (p, v) in flow.params.iter().zip(combo) {
            map.insert(p.name.clone(), v);
        }
        if let Some(req) = &flow.requires {
            let ok = eval_expr(req, ir, &init.fields, &map, Some(&TypeExpr::Bool))?;
            if ok != Value::Bool(true) {
                continue;
            }
        }
        return Ok(Some(map));
    }
    Ok(None)
}

fn pick_ok_value(
    ir: &IrModule,
    eff: &crate::ast::EffectDecl,
    args: &[Value],
    cfg: &CheckConfig,
) -> Value {
    match &eff.ret {
        TypeExpr::Unit => Value::Unit,
        TypeExpr::Bool => Value::Bool(true),
        TypeExpr::String => Value::Str("ok".to_string()),
        TypeExpr::U64 => {
            if let Some(Value::U64(n)) = args.first() {
                Value::U64((*n).min(cfg.max_u64_bound))
            } else {
                Value::U64(1)
            }
        }
        TypeExpr::Named(ename) => {
            if let Some(v) = ir.enums.get(ename).and_then(|vs| vs.first()) {
                Value::Enum {
                    enum_name: ename.clone(),
                    variant: v.clone(),
                }
            } else if ir.opaques.contains(ename) {
                Value::Opaque(ename.clone())
            } else {
                Value::Unit
            }
        }
        TypeExpr::Option(_) => Value::None,
        TypeExpr::Secret(_) => Value::Secret(Box::new(Value::Str("redacted".to_string()))),
        TypeExpr::Set(_) => Value::Set(Default::default()),
        TypeExpr::Map(_, _) => Value::Map(Default::default()),
    }
}

fn run_pure_step(
    ir: &IrModule,
    state: &mut MachineState,
    input: &TraceInput,
) -> Result<TraceVectorStep, Diagnostic> {
    let mut emitted_effects = Vec::new();
    let mut finished = None;

    match input {
        TraceInput::StartFlow { flow, args } => {
            let f = ir
                .flows
                .iter()
                .find(|x| &x.name == flow)
                .ok_or_else(|| Diagnostic::new(None, "E_TRACE_FLOW", format!("unknown flow '{flow}'")))?;
            let mut locals = args.clone();
            let frame = exec_pure_actions(
                ir,
                &f.name,
                &f.start,
                &mut state.fields,
                &mut locals,
                &mut emitted_effects,
                &mut finished,
            )?;
            state.active_frames = frame.into_iter().collect();
        }
        TraceInput::ResumeOk { value, .. } => {
            let frame = (!state.active_frames.is_empty())
                .then(|| state.active_frames.remove(0))
                .ok_or_else(|| Diagnostic::new(None, "E_TRACE_FRAME", "no active frame"))?;
            let (_, cp) = ir
                .find_checkpoint(&frame.checkpoint)
                .ok_or_else(|| Diagnostic::new(None, "E_TRACE_CP", "unknown checkpoint"))?;
            let mut locals = frame.locals;
            if let (Some((bname, _)), Some(v)) = (&cp.bind, value) {
                locals.insert(bname.clone(), v.clone());
            }
            let next_frame = exec_pure_actions(
                ir,
                &frame.flow,
                &cp.on_ok,
                &mut state.fields,
                &mut locals,
                &mut emitted_effects,
                &mut finished,
            )?;
            state.active_frames = next_frame.into_iter().collect();
        }
        TraceInput::ResumeRejected => {
            let frame = (!state.active_frames.is_empty())
                .then(|| state.active_frames.remove(0))
                .ok_or_else(|| Diagnostic::new(None, "E_TRACE_FRAME", "no active frame"))?;
            let (_, cp) = ir
                .find_checkpoint(&frame.checkpoint)
                .ok_or_else(|| Diagnostic::new(None, "E_TRACE_CP", "unknown checkpoint"))?;
            let mut locals = frame.locals;
            if let Some((err_var, TypeExpr::Named(ename))) = &cp.rejected_bind
                && let Some(v0) = ir.enums.get(ename).and_then(|vs| vs.first())
            {
                locals.insert(
                    err_var.clone(),
                    Value::Enum {
                        enum_name: ename.clone(),
                        variant: v0.clone(),
                    },
                );
            }
            let next_frame = exec_pure_actions(
                ir,
                &frame.flow,
                &cp.on_rejected,
                &mut state.fields,
                &mut locals,
                &mut emitted_effects,
                &mut finished,
            )?;
            state.active_frames = next_frame.into_iter().collect();
        }
        TraceInput::ResumeAmbiguous => {
            let frame = (!state.active_frames.is_empty())
                .then(|| state.active_frames.remove(0))
                .ok_or_else(|| Diagnostic::new(None, "E_TRACE_FRAME", "no active frame"))?;
            let (_, cp) = ir
                .find_checkpoint(&frame.checkpoint)
                .ok_or_else(|| Diagnostic::new(None, "E_TRACE_CP", "unknown checkpoint"))?;
            let mut locals = frame.locals;
            let next_frame = exec_pure_actions(
                ir,
                &frame.flow,
                &cp.on_ambiguous,
                &mut state.fields,
                &mut locals,
                &mut emitted_effects,
                &mut finished,
            )?;
            state.active_frames = next_frame.into_iter().collect();
        }
    }

    let expected_checkpoint = state
        .primary_frame()
        .map(|f| format!("v{}_{}", ir.version, f.checkpoint));

    Ok(TraceVectorStep {
        input: input.clone(),
        expected_effects: emitted_effects,
        expected_checkpoint,
        expected_state: state.fields.clone(),
        expected_finished: finished,
    })
}

fn exec_pure_actions(
    ir: &IrModule,
    flow_name: &str,
    actions: &[IrAction],
    fields: &mut BTreeMap<String, Value>,
    locals: &mut BTreeMap<String, Value>,
    emitted: &mut Vec<TraceEffect>,
    finished: &mut Option<TraceFinished>,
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
                if let Some(frame) =
                    exec_pure_actions(ir, flow_name, branch, fields, locals, emitted, finished)?
                {
                    return Ok(Some(frame));
                }
            }
            IrAction::ParkAt {
                checkpoint,
                captured_locals,
                effect,
                args,
            } => {
                let eff = &ir.effects[effect];
                let mut arg_map = BTreeMap::new();
                let mut eval_args = Vec::new();
                for (p, a) in eff.params.iter().zip(args.iter()) {
                    let v = eval_expr(a, ir, fields, locals, Some(&p.ty))?;
                    arg_map.insert(p.name.clone(), v.clone());
                    eval_args.push(v);
                }
                emitted.push(TraceEffect {
                    kind: to_pascal_case(&eff.name),
                    args: arg_map,
                });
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
                    let mut arg_map = BTreeMap::new();
                    let mut eval_args = Vec::new();
                    for (p, a) in eff.params.iter().zip(b.args.iter()) {
                        let v = eval_expr(a, ir, fields, locals, Some(&p.ty))?;
                        arg_map.insert(p.name.clone(), v.clone());
                        eval_args.push(v);
                    }
                    emitted.push(TraceEffect {
                        kind: to_pascal_case(&eff.name),
                        args: arg_map,
                    });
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
                return Ok(Some(ActiveFrame {
                    flow: flow_name.to_string(),
                    checkpoint: checkpoint.clone(),
                    locals: captured,
                    pending_effect: first_eff,
                    pending_args: first_args,
                    quorum_branches: q_branches,
                }));
            }
            IrAction::ReturnOk(_) => {
                *finished = Some(TraceFinished::Ok);
                return Ok(None);
            }
            IrAction::ReturnErr(msg) => {
                *finished = Some(TraceFinished::Err(msg.clone()));
                return Ok(None);
            }
        }
    }
    Ok(None)
}

/// Zero-dependency deterministic JSON formatter for `TraceSuite`.
pub fn format_trace_suite_json(suite: &TraceSuite) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "{{");
    let _ = writeln!(out, "  \"module\": {},", json_str(&suite.module));
    let _ = writeln!(out, "  \"version\": {},", suite.version);
    let _ = writeln!(
        out,
        "  \"initial_state\": {},",
        json_value_map(&suite.initial_state)
    );
    let _ = writeln!(out, "  \"cases\": [");
    for (ci, case) in suite.cases.iter().enumerate() {
        let _ = writeln!(out, "    {{");
        let _ = writeln!(out, "      \"name\": {},", json_str(&case.name));
        let _ = writeln!(out, "      \"steps\": [");
        for (si, step) in case.steps.iter().enumerate() {
            let _ = writeln!(out, "        {{");
            let _ = writeln!(out, "          \"input\": {},", json_input(&step.input));
            let effs: Vec<String> = step
                .expected_effects
                .iter()
                .map(|e| {
                    format!(
                        "{{\"kind\": {}, \"args\": {}}}",
                        json_str(&e.kind),
                        json_value_map(&e.args)
                    )
                })
                .collect();
            let _ = writeln!(out, "          \"expected_effects\": [{}],", effs.join(", "));
            let cp = match &step.expected_checkpoint {
                Some(s) => json_str(s),
                None => "null".to_string(),
            };
            let _ = writeln!(out, "          \"expected_checkpoint\": {cp},");
            let _ = writeln!(
                out,
                "          \"expected_state\": {},",
                json_value_map(&step.expected_state)
            );
            let fin = match &step.expected_finished {
                None => "null".to_string(),
                Some(TraceFinished::Ok) => "{\"ok\": true}".to_string(),
                Some(TraceFinished::Err(msg)) => {
                    format!("{{\"ok\": false, \"error\": {}}}", json_str(msg))
                }
            };
            let _ = writeln!(out, "          \"expected_finished\": {fin}");
            let comma = if si + 1 < case.steps.len() { "," } else { "" };
            let _ = writeln!(out, "        }}{comma}");
        }
        let _ = writeln!(out, "      ]");
        let comma = if ci + 1 < suite.cases.len() { "," } else { "" };
        let _ = writeln!(out, "    }}{comma}");
    }
    let _ = writeln!(out, "  ]");
    let _ = writeln!(out, "}}");
    out
}

fn json_input(input: &TraceInput) -> String {
    match input {
        TraceInput::StartFlow { flow, args } => format!(
            "{{\"kind\": {}, \"args\": {}}}",
            json_str(&format!("Start{}", to_pascal_case(flow))),
            json_value_map(args)
        ),
        TraceInput::ResumeOk { effect, value } => {
            let outcome = format!("{}Ok", to_pascal_case(effect));
            match value {
                Some(v) => format!(
                    "{{\"kind\": \"Resume\", \"outcome\": {}, \"value\": {}}}",
                    json_str(&outcome),
                    json_value(v)
                ),
                None => format!(
                    "{{\"kind\": \"Resume\", \"outcome\": {}}}",
                    json_str(&outcome)
                ),
            }
        }
        TraceInput::ResumeRejected => {
            "{\"kind\": \"Resume\", \"outcome\": \"Rejected\"}".to_string()
        }
        TraceInput::ResumeAmbiguous => {
            "{\"kind\": \"Resume\", \"outcome\": \"Ambiguous\"}".to_string()
        }
    }
}

fn json_value_map(map: &BTreeMap<String, Value>) -> String {
    let items: Vec<String> = map
        .iter()
        .map(|(k, v)| format!("{}: {}", json_str(k), json_value(v)))
        .collect();
    format!("{{{}}}", items.join(", "))
}

fn json_value(v: &Value) -> String {
    match v {
        Value::Bool(b) => b.to_string(),
        Value::U64(n) => n.to_string(),
        Value::Str(s) => json_str(s),
        Value::Unit | Value::None => "null".to_string(),
        Value::Some(inner) => json_value(inner),
        Value::Secret(_) => json_str("<REDACTED>"),
        Value::Opaque(_) => json_str("<opaque>"),
        Value::Enum { variant, .. } => json_str(variant),
        Value::Set(elems) => {
            let items: Vec<String> = elems.iter().map(json_value).collect();
            format!("[{}]", items.join(", "))
        }
        Value::Map(entries) => {
            let items: Vec<String> = entries
                .iter()
                .map(|(k, val)| format!("{}: {}", json_str(&k.to_string()), json_value(val)))
                .collect();
            format!("{{{}}}", items.join(", "))
        }
        Value::Struct { fields, .. } => json_value_map(fields),
    }
}

fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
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
    out.push('"');
    out
}
