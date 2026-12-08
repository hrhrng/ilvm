use std::collections::BTreeMap;

use crate::ast::{Diagnostic, FlowDecl, Module, ReturnValue, Stmt, TypeExpr};
use crate::ir::{
    IrAction, IrCheckpoint, IrFlow, IrInterrupt, IrModule, IrQuorumBranch, IrQuorumSpec,
    to_pascal_case,
};
use crate::validate::{TypeEnv, infer_expr};

pub fn lower_module(module: &Module, env: &TypeEnv) -> Result<IrModule, Diagnostic> {
    let mut flows = Vec::new();
    for f in &module.flows {
        flows.push(lower_flow(f, env)?);
    }

    // Attach top-level `on <signal> while @<checkpoint>` interrupts to their target IrCheckpoint
    for intr in &module.interrupts {
        let mut attached = false;
        for flow in &mut flows {
            for cp in &mut flow.checkpoints {
                if cp.label == intr.checkpoint {
                    let mut intr_locals: BTreeMap<String, TypeExpr> =
                        cp.live_locals.iter().cloned().collect();
                    let mut dummy_cps = Vec::new();
                    let mut actions = lower_seq(
                        &intr.body,
                        &[],
                        false,
                        env,
                        &mut intr_locals,
                        &mut dummy_cps,
                    )?;
                    if !ends_with_return(&actions) {
                        actions.push(IrAction::ReturnErr(format!("interrupt:{}", intr.name)));
                    }
                    cp.interrupts.push(IrInterrupt {
                        name: intr.name.clone(),
                        actions,
                    });
                    attached = true;
                    break;
                }
            }
            if attached {
                break;
            }
        }
    }

    Ok(IrModule {
        name: module.name.clone(),
        version: module.version,
        enums: env.enums.clone(),
        structs: env.structs.clone(),
        opaques: env.opaques.clone(),
        functions: env.functions.clone(),
        state_name: module.state.name.clone(),
        fields: module.state.fields.clone(),
        effects: env.effects.clone(),
        invariants: module.invariants.clone(),
        liveness: module.liveness.clone(),
        flows,
        migrations: module.migrations.clone(),
        cluster: module.cluster.clone(),
    })
}

fn lower_flow(flow: &FlowDecl, env: &TypeEnv) -> Result<IrFlow, Diagnostic> {
    let mut locals = BTreeMap::new();
    for p in &flow.params {
        locals.insert(p.name.clone(), p.ty.clone());
    }
    let mut checkpoints = Vec::new();
    let start = lower_seq(&flow.body, &[], true, env, &mut locals, &mut checkpoints)?;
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
        Stmt::Perform { .. } | Stmt::Quorum { .. } => true,
        Stmt::If {
            then_body,
            else_body,
            ..
        } => contains_perform(then_body) || contains_perform(else_body),
        _ => false,
    })
}

fn ends_with_return(actions: &[IrAction]) -> bool {
    match actions.last() {
        Some(
            IrAction::ReturnOk(_)
            | IrAction::ReturnErr(_)
            | IrAction::ParkAt { .. }
            | IrAction::ParkQuorum { .. },
        ) => true,
        Some(IrAction::If {
            then_actions,
            else_actions,
            ..
        }) => ends_with_return(then_actions) && ends_with_return(else_actions),
        _ => false,
    }
}

fn lower_seq(
    stmts: &[Stmt],
    tail: &[Stmt],
    emit_implicit_return: bool,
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
            Stmt::MapInsert {
                field, key, value, ..
            } => {
                actions.push(IrAction::MapInsert {
                    field: field.clone(),
                    key: key.clone(),
                    value: value.clone(),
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
                        emit_implicit_return,
                        env,
                        &mut then_locals,
                        checkpoints,
                    )?;
                    let mut else_locals = locals.clone();
                    let else_actions = lower_seq(
                        else_body,
                        &combined_tail,
                        emit_implicit_return,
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
                        lower_seq(then_body, &[], false, env, &mut then_locals, checkpoints)?;
                    let mut else_locals = locals.clone();
                    let else_actions =
                        lower_seq(else_body, &[], false, env, &mut else_locals, checkpoints)?;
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
                let on_ok =
                    lower_seq(&combined_tail, &[], true, env, &mut ok_locals, checkpoints)?;

                // Lower on_rejected continuation (supporting optional typed `Rejected(code)`)
                let mut rej_locals = locals.clone();
                let rej_arm = handlers.iter().find(|h| h.pattern.covers_rejected());
                let rejected_bind = rej_arm.and_then(|arm| {
                    let var = arm.pattern.rejected_bind()?;
                    let ty = eff.rejects.as_ref()?;
                    rej_locals.insert(var.to_string(), ty.clone());
                    Some((var.to_string(), ty.clone()))
                });
                let on_rejected = if let Some(arm) = rej_arm {
                    let mut a =
                        lower_seq(&arm.body, &[], false, env, &mut rej_locals, checkpoints)?;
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
                    let mut a =
                        lower_seq(&arm.body, &[], false, env, &mut amb_locals, checkpoints)?;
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
                    rejected_bind,
                    quorum: None,
                    interrupts: Vec::new(),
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
            Stmt::Quorum {
                label,
                required,
                branches,
                handlers,
                ..
            } => {
                let live_locals: Vec<(String, TypeExpr)> = locals
                    .iter()
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect();
                let captured_locals: Vec<String> =
                    live_locals.iter().map(|(k, _)| k.clone()).collect();

                let ir_branches: Vec<IrQuorumBranch> = branches
                    .iter()
                    .map(|b| IrQuorumBranch {
                        effect: b.effect.clone(),
                        args: b.args.clone(),
                    })
                    .collect();

                let insert_pos = checkpoints.len();

                // Lower on_ok (`QuorumMet` arm if declared, followed by remaining flow statements)
                let mut ok_locals = locals.clone();
                let met_arm = handlers.iter().find(|h| h.pattern.covers_met());
                let on_ok = if let Some(arm) = met_arm {
                    lower_seq(&arm.body, &combined_tail, true, env, &mut ok_locals, checkpoints)?
                } else {
                    lower_seq(&combined_tail, &[], true, env, &mut ok_locals, checkpoints)?
                };

                // Lower on_rejected (`QuorumFailed`)
                let mut rej_locals = locals.clone();
                let fail_arm = handlers.iter().find(|h| h.pattern.covers_failed());
                let on_rejected = if let Some(arm) = fail_arm {
                    let mut a =
                        lower_seq(&arm.body, &[], false, env, &mut rej_locals, checkpoints)?;
                    if !ends_with_return(&a) {
                        a.push(IrAction::ReturnErr(format!("quorum_failed:{label}")));
                    }
                    a
                } else {
                    vec![IrAction::ReturnErr(format!("quorum_failed:{label}"))]
                };

                // Lower on_ambiguous (`Ambiguous`)
                let mut amb_locals = locals.clone();
                let amb_arm = handlers.iter().find(|h| h.pattern.covers_ambiguous());
                let on_ambiguous = if let Some(arm) = amb_arm {
                    let mut a =
                        lower_seq(&arm.body, &[], false, env, &mut amb_locals, checkpoints)?;
                    if !ends_with_return(&a) {
                        a.push(IrAction::ReturnErr(format!("quorum_ambiguous:{label}")));
                    }
                    a
                } else {
                    vec![IrAction::ReturnErr(format!("quorum_ambiguous:{label}"))]
                };

                let first_eff = ir_branches
                    .first()
                    .map(|b| b.effect.clone())
                    .unwrap_or_default();
                let first_args = ir_branches
                    .first()
                    .map(|b| b.args.clone())
                    .unwrap_or_default();

                let cp = IrCheckpoint {
                    label: label.clone(),
                    variant_name: to_pascal_case(label),
                    live_locals,
                    effect: first_eff,
                    args: first_args,
                    bind: None,
                    rejected_bind: None,
                    quorum: Some(IrQuorumSpec {
                        required: *required,
                        branches: ir_branches.clone(),
                    }),
                    interrupts: Vec::new(),
                    on_ok,
                    on_rejected,
                    on_ambiguous,
                };
                checkpoints.insert(insert_pos, cp);

                actions.push(IrAction::ParkQuorum {
                    checkpoint: label.clone(),
                    captured_locals,
                    required: *required,
                    branches: ir_branches,
                });
                return Ok(actions);
            }
        }
    }

    if !tail.is_empty() {
        let mut tail_actions =
            lower_seq(tail, &[], emit_implicit_return, env, locals, checkpoints)?;
        actions.append(&mut tail_actions);
    } else if emit_implicit_return && !ends_with_return(&actions) {
        actions.push(IrAction::ReturnOk(None));
    }

    Ok(actions)
}
