use std::collections::BTreeMap;

use crate::ast::{Diagnostic, FlowDecl, Module, ReturnValue, Stmt, TypeExpr};
use crate::ir::{IrAction, IrCheckpoint, IrFlow, IrModule, to_pascal_case};
use crate::validate::{TypeEnv, infer_expr};

pub fn lower_module(module: &Module, env: &TypeEnv) -> Result<IrModule, Diagnostic> {
    let mut flows = Vec::new();
    for f in &module.flows {
        flows.push(lower_flow(f, env)?);
    }

    Ok(IrModule {
        name: module.name.clone(),
        version: module.version,
        enums: env.enums.clone(),
        state_name: module.state.name.clone(),
        fields: module.state.fields.clone(),
        effects: env.effects.clone(),
        invariants: module.invariants.clone(),
        flows,
        migrations: module.migrations.clone(),
    })
}

fn lower_flow(flow: &FlowDecl, env: &TypeEnv) -> Result<IrFlow, Diagnostic> {
    let mut locals = BTreeMap::new();
    for p in &flow.params {
        locals.insert(p.name.clone(), p.ty.clone());
    }
    let mut checkpoints = Vec::new();
    let start = lower_seq(&flow.body, &[], env, &mut locals, &mut checkpoints)?;
    Ok(IrFlow {
        name: flow.name.clone(),
        params: flow.params.clone(),
        requires: flow.requires.clone(),
        start,
        checkpoints,
    })
}

fn contains_perform(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Perform { .. } => true,
        Stmt::If {
            then_body,
            else_body,
            ..
        } => contains_perform(then_body) || contains_perform(else_body),
        _ => false,
    })
}

fn ends_with_return(actions: &[IrAction]) -> bool {
    matches!(
        actions.last(),
        Some(IrAction::ReturnOk(_) | IrAction::ReturnErr(_) | IrAction::ParkAt { .. })
    )
}

fn lower_seq(
    stmts: &[Stmt],
    tail: &[Stmt],
    env: &TypeEnv,
    locals: &mut BTreeMap<String, TypeExpr>,
    checkpoints: &mut Vec<IrCheckpoint>,
) -> Result<Vec<IrAction>, Diagnostic> {
    let mut actions = Vec::new();

    for (idx, stmt) in stmts.iter().enumerate() {
        let rest_in_block = &stmts[idx + 1..];
        let mut combined_tail = Vec::with_capacity(rest_in_block.len() + tail.len());
        combined_tail.extend_from_slice(rest_in_block);
        combined_tail.extend_from_slice(tail);

        match stmt {
            Stmt::Let { name, expr, span } => {
                let ty = infer_expr(expr, env, locals, None, *span)?;
                locals.insert(name.clone(), ty);
                actions.push(IrAction::Let {
                    name: name.clone(),
                    expr: expr.clone(),
                });
            }
            Stmt::Assign { field, expr, .. } => {
                actions.push(IrAction::Assign {
                    field: field.clone(),
                    expr: expr.clone(),
                });
            }
            Stmt::SetInsert { field, expr, .. } => {
                actions.push(IrAction::SetInsert {
                    field: field.clone(),
                    expr: expr.clone(),
                });
            }
            Stmt::SetRemove { field, expr, .. } => {
                actions.push(IrAction::SetRemove {
                    field: field.clone(),
                    expr: expr.clone(),
                });
            }
            Stmt::Return { value, .. } => {
                match value {
                    ReturnValue::OkUnit => actions.push(IrAction::ReturnOk(None)),
                    ReturnValue::OkExpr(e) => actions.push(IrAction::ReturnOk(Some(e.clone()))),
                    ReturnValue::ErrMsg(msg) => actions.push(IrAction::ReturnErr(msg.clone())),
                }
                return Ok(actions);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let has_perf = contains_perform(then_body) || contains_perform(else_body);
                if has_perf {
                    let mut then_locals = locals.clone();
                    let then_actions = lower_seq(
                        then_body,
                        &combined_tail,
                        env,
                        &mut then_locals,
                        checkpoints,
                    )?;
                    let mut else_locals = locals.clone();
                    let else_actions = lower_seq(
                        else_body,
                        &combined_tail,
                        env,
                        &mut else_locals,
                        checkpoints,
                    )?;
                    actions.push(IrAction::If {
                        cond: cond.clone(),
                        then_actions,
                        else_actions,
                    });
                    return Ok(actions);
                } else {
                    let mut then_locals = locals.clone();
                    let then_actions =
                        lower_seq(then_body, &[], env, &mut then_locals, checkpoints)?;
                    let mut else_locals = locals.clone();
                    let else_actions =
                        lower_seq(else_body, &[], env, &mut else_locals, checkpoints)?;
                    actions.push(IrAction::If {
                        cond: cond.clone(),
                        then_actions,
                        else_actions,
                    });
                }
            }
            Stmt::Perform {
                label,
                bind,
                effect,
                args,
                handlers,
                span,
            } => {
                let eff = env.effects.get(effect).ok_or_else(|| {
                    Diagnostic::new(
                        Some(*span),
                        "E_LOWER_EFFECT",
                        format!("unknown effect '{effect}' during lowering"),
                    )
                })?;

                let live_locals: Vec<(String, TypeExpr)> = locals
                    .iter()
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect();
                let captured_locals: Vec<String> =
                    live_locals.iter().map(|(k, _)| k.clone()).collect();

                // Reserve slot before recursing so checkpoints stay in source order
                let insert_pos = checkpoints.len();

                // Lower on_ok continuation
                let mut ok_locals = locals.clone();
                let bind_typed = bind.as_ref().map(|b| {
                    ok_locals.insert(b.clone(), eff.ret.clone());
                    (b.clone(), eff.ret.clone())
                });
                let on_ok = lower_seq(&combined_tail, &[], env, &mut ok_locals, checkpoints)?;

                // Lower on_rejected continuation
                let mut rej_locals = locals.clone();
                let rej_arm = handlers.iter().find(|h| h.pattern.covers_rejected());
                let on_rejected = if let Some(arm) = rej_arm {
                    let mut a = lower_seq(&arm.body, &[], env, &mut rej_locals, checkpoints)?;
                    if !ends_with_return(&a) {
                        a.push(IrAction::ReturnErr(format!("rejected:{effect}")));
                    }
                    a
                } else {
                    vec![IrAction::ReturnErr(format!("rejected:{effect}"))]
                };

                // Lower on_ambiguous continuation
                let mut amb_locals = locals.clone();
                let amb_arm = handlers.iter().find(|h| h.pattern.covers_ambiguous());
                let on_ambiguous = if let Some(arm) = amb_arm {
                    let mut a = lower_seq(&arm.body, &[], env, &mut amb_locals, checkpoints)?;
                    if !ends_with_return(&a) {
                        a.push(IrAction::ReturnErr(format!("ambiguous:{effect}")));
                    }
                    a
                } else {
                    vec![IrAction::ReturnErr(format!("ambiguous:{effect}"))]
                };

                let cp = IrCheckpoint {
                    label: label.clone(),
                    variant_name: to_pascal_case(label),
                    live_locals,
                    effect: effect.clone(),
                    args: args.clone(),
                    bind: bind_typed,
                    on_ok,
                    on_rejected,
                    on_ambiguous,
                };
                checkpoints.insert(insert_pos, cp);

                actions.push(IrAction::ParkAt {
                    checkpoint: label.clone(),
                    captured_locals,
                    effect: effect.clone(),
                    args: args.clone(),
                });
                return Ok(actions);
            }
        }
    }

    if !tail.is_empty() {
        let mut tail_actions = lower_seq(tail, &[], env, locals, checkpoints)?;
        actions.append(&mut tail_actions);
    } else if !ends_with_return(&actions) {
        actions.push(IrAction::ReturnOk(None));
    }

    Ok(actions)
}
