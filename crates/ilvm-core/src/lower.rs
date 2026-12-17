use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Diagnostic, Expr, FlowDecl, InvariantDecl, Module, QuantifierDomain, ReturnValue, Span,
    StateField, Stmt, TypeExpr, UnaryOp,
};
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

    let mut ir = IrModule {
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
    };
    instrument_guarded_by_locks(&mut ir);
    Ok(ir)
}

/// First-class kernel lowering for `guarded_by(<lock_field>)` Lock-Set discipline (Eraser SOSP'97):
/// For each field `f` with `guarded_by: Some(lock)`, synthesizes a ghost violation latch
/// `__lock_guard_viol_<f>` + invariant `INV_LOCK_GUARD_<f>` and instruments every flow/interrupt
/// action that reads or writes `f` so BFS, Z3 SMT, TLA+, Lean 4, and `observe()` all enforce it
/// uniformly with zero new FlowIR primitives and zero drift on specs without `guarded_by`.
fn instrument_guarded_by_locks(ir: &mut IrModule) {
    let guarded: BTreeMap<String, (String, String)> = ir
        .fields
        .iter()
        .filter_map(|f| {
            let lock = f.guarded_by.as_ref()?;
            let latch = format!("__lock_guard_viol_{}", f.name);
            Some((f.name.clone(), (lock.clone(), latch)))
        })
        .collect();
    if guarded.is_empty() {
        return;
    }

    let synth_span = Span { line: 0, col: 0 };
    for (fname, (lock_name, latch_name)) in &guarded {
        ir.fields.push(StateField {
            name: latch_name.clone(),
            ty: TypeExpr::Bool,
            init: Expr::Bool(false),
            monotonic: false,
            ghost: true,
            lease: false,
            guarded_by: None,
            hidden: false,
            span: synth_span,
        });
        ir.invariants.push(InvariantDecl {
            id: format!("INV_LOCK_GUARD_{fname}"),
            description: format!(
                "field '{fname}' must only be accessed while guarding lock '{lock_name}' is held"
            ),
            expr: Expr::Unary {
                op: UnaryOp::Not,
                expr: Box::new(Expr::Ident(latch_name.clone())),
            },
            span: synth_span,
        });
    }

    for flow in &mut ir.flows {
        let mut init_locals: BTreeSet<String> =
            flow.params.iter().map(|p| p.name.clone()).collect();
        flow.start = instrument_actions(&flow.start, &guarded, &mut init_locals);
        for cp in &mut flow.checkpoints {
            let base_locals: BTreeSet<String> =
                cp.live_locals.iter().map(|(n, _)| n.clone()).collect();
            let mut ok_locals = base_locals.clone();
            if let Some((b, _)) = &cp.bind {
                ok_locals.insert(b.clone());
            }
            cp.on_ok = instrument_actions(&cp.on_ok, &guarded, &mut ok_locals);

            let mut rej_locals = base_locals.clone();
            if let Some((r, _)) = &cp.rejected_bind {
                rej_locals.insert(r.clone());
            }
            cp.on_rejected = instrument_actions(&cp.on_rejected, &guarded, &mut rej_locals);

            let mut amb_locals = base_locals.clone();
            cp.on_ambiguous = instrument_actions(&cp.on_ambiguous, &guarded, &mut amb_locals);

            for intr in &mut cp.interrupts {
                let mut ilocs = base_locals.clone();
                intr.actions = instrument_actions(&intr.actions, &guarded, &mut ilocs);
            }
        }
    }
}

fn collect_expr_field_reads(expr: &Expr, locals: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(name) => {
            if !locals.contains(name) {
                out.insert(name.clone());
            }
        }
        Expr::Unary { expr, .. } | Expr::Some(expr) | Expr::Secret(expr) => {
            collect_expr_field_reads(expr, locals, out);
        }
        Expr::Binary { left, right, .. } => {
            collect_expr_field_reads(left, locals, out);
            collect_expr_field_reads(right, locals, out);
        }
        Expr::FieldAccess { receiver, .. } => {
            collect_expr_field_reads(receiver, locals, out);
        }
        Expr::FnCall { args, .. } => {
            for a in args {
                collect_expr_field_reads(a, locals, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_expr_field_reads(receiver, locals, out);
            for a in args {
                collect_expr_field_reads(a, locals, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_field_reads(cond, locals, out);
            collect_expr_field_reads(then_expr, locals, out);
            collect_expr_field_reads(else_expr, locals, out);
        }
        Expr::SetLit(xs) => {
            for x in xs {
                collect_expr_field_reads(x, locals, out);
            }
        }
        Expr::MapLit(entries) => {
            for (k, v) in entries {
                collect_expr_field_reads(k, locals, out);
                collect_expr_field_reads(v, locals, out);
            }
        }
        Expr::StructLit { fields, .. } => {
            for (_, v) in fields {
                collect_expr_field_reads(v, locals, out);
            }
        }
        Expr::Quantifier {
            var, domain, body, ..
        } => {
            if let QuantifierDomain::Expr(de) = domain {
                collect_expr_field_reads(de, locals, out);
            }
            let mut inner_locals = locals.clone();
            inner_locals.insert(var.clone());
            collect_expr_field_reads(body, &inner_locals, out);
        }
        Expr::Bool(_)
        | Expr::U64(_)
        | Expr::Str(_)
        | Expr::Unit
        | Expr::None
        | Expr::Opaque(_)
        | Expr::EnumVariant { .. } => {}
    }
}

fn push_guard_checks(
    touched: &BTreeSet<String>,
    guarded: &BTreeMap<String, (String, String)>,
    out: &mut Vec<IrAction>,
) {
    for fname in touched {
        if let Some((lock_name, latch_name)) = guarded.get(fname) {
            out.push(IrAction::If {
                cond: Expr::Unary {
                    op: UnaryOp::Not,
                    expr: Box::new(Expr::Ident(lock_name.clone())),
                },
                then_actions: vec![IrAction::Assign {
                    field: latch_name.clone(),
                    expr: Expr::Bool(true),
                }],
                else_actions: Vec::new(),
            });
        }
    }
}

fn instrument_actions(
    actions: &[IrAction],
    guarded: &BTreeMap<String, (String, String)>,
    locals: &mut BTreeSet<String>,
) -> Vec<IrAction> {
    let mut out = Vec::with_capacity(actions.len());
    for act in actions {
        let mut touched = BTreeSet::new();
        match act {
            IrAction::Let { name, expr } => {
                collect_expr_field_reads(expr, locals, &mut touched);
                push_guard_checks(&touched, guarded, &mut out);
                locals.insert(name.clone());
                out.push(act.clone());
            }
            IrAction::Assign { field, expr }
            | IrAction::SetInsert { field, expr }
            | IrAction::SetRemove { field, expr } => {
                touched.insert(field.clone());
                collect_expr_field_reads(expr, locals, &mut touched);
                push_guard_checks(&touched, guarded, &mut out);
                out.push(act.clone());
            }
            IrAction::MapInsert { field, key, value } => {
                touched.insert(field.clone());
                collect_expr_field_reads(key, locals, &mut touched);
                collect_expr_field_reads(value, locals, &mut touched);
                push_guard_checks(&touched, guarded, &mut out);
                out.push(act.clone());
            }
            IrAction::If {
                cond,
                then_actions,
                else_actions,
            } => {
                collect_expr_field_reads(cond, locals, &mut touched);
                push_guard_checks(&touched, guarded, &mut out);
                let mut t_locs = locals.clone();
                let mut e_locs = locals.clone();
                let new_then = instrument_actions(then_actions, guarded, &mut t_locs);
                let new_else = instrument_actions(else_actions, guarded, &mut e_locs);
                out.push(IrAction::If {
                    cond: cond.clone(),
                    then_actions: new_then,
                    else_actions: new_else,
                });
            }
            IrAction::ParkAt { args, .. } => {
                for a in args {
                    collect_expr_field_reads(a, locals, &mut touched);
                }
                push_guard_checks(&touched, guarded, &mut out);
                out.push(act.clone());
            }
            IrAction::ParkQuorum { branches, .. } => {
                for b in branches {
                    for a in &b.args {
                        collect_expr_field_reads(a, locals, &mut touched);
                    }
                }
                push_guard_checks(&touched, guarded, &mut out);
                out.push(act.clone());
            }
            IrAction::ReturnOk(Some(e)) => {
                collect_expr_field_reads(e, locals, &mut touched);
                push_guard_checks(&touched, guarded, &mut out);
                out.push(act.clone());
            }
            IrAction::ReturnOk(None) | IrAction::ReturnErr(_) => {
                out.push(act.clone());
            }
        }
    }
    out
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
        reveals: flow.reveals.clone(),
        requires: flow.requires.clone(),
        start,
        checkpoints,
    })
}

fn contains_perform_or_return(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Perform { .. } | Stmt::Quorum { .. } | Stmt::Return { .. } => true,
        Stmt::If {
            then_body,
            else_body,
            ..
        } => contains_perform_or_return(then_body) || contains_perform_or_return(else_body),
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
                let has_early_exit = contains_perform_or_return(then_body)
                    || contains_perform_or_return(else_body);
                if has_early_exit {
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
