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
                    let expanded_intr = expand_for_loops_in_stmts(&intr.body, env, &intr_locals)?;
                    let mut actions = lower_seq(
                        &expanded_intr,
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

    // Statically unroll any finite `for` loops inside `effect apply { ... }` blocks
    let mut lowered_effects = env.effects.clone();
    for eff in lowered_effects.values_mut() {
        if !eff.apply.is_empty() {
            let eff_locals: BTreeMap<String, TypeExpr> = eff
                .params
                .iter()
                .map(|p| (p.name.clone(), p.ty.clone()))
                .collect();
            eff.apply = expand_for_loops_in_stmts(&eff.apply, env, &eff_locals)?;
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
        effects: lowered_effects,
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
    let expanded_body = expand_for_loops_in_stmts(&flow.body, env, &locals)?;
    let mut checkpoints = Vec::new();
    let start = lower_seq(&expanded_body, &[], true, env, &mut locals, &mut checkpoints)?;
    Ok(IrFlow {
        name: flow.name.clone(),
        params: flow.params.clone(),
        reveals: flow.reveals.clone(),
        requires: flow.requires.clone(),
        start,
        checkpoints,
    })
}

const MAX_FOR_UNROLL_ITERS: usize = 256;

/// Statically unroll every finite `Stmt::For` inside `stmts` into standard `Stmt`s
/// (`Let`, `If`, `Assign`, `SetInsert`, `MapInsert`, `SetRemove`, `Return`),
/// preserving exact lexical scoping and snapshot-on-entry iteration over mutable sets/maps.
pub(crate) fn expand_for_loops_in_stmts(
    stmts: &[Stmt],
    env: &TypeEnv,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<Vec<Stmt>, Diagnostic> {
    let mut counter = 0usize;
    let mut budget = MAX_FOR_UNROLL_ITERS;
    let mut cur_locals = locals.clone();
    expand_for_inner(stmts, env, &mut cur_locals, &mut counter, &mut budget)
}

fn finite_domain_values(ty: &TypeExpr, env: &TypeEnv) -> Option<Vec<Expr>> {
    match ty {
        TypeExpr::Bool => Some(vec![Expr::Bool(false), Expr::Bool(true)]),
        TypeExpr::Named(ename) => env.enums.get(ename).map(|vs| {
            vs.iter()
                .map(|v| Expr::EnumVariant {
                    enum_name: ename.clone(),
                    variant: v.clone(),
                })
                .collect()
        }),
        _ => None,
    }
}

fn expand_for_inner(
    stmts: &[Stmt],
    env: &TypeEnv,
    locals: &mut BTreeMap<String, TypeExpr>,
    counter: &mut usize,
    budget: &mut usize,
) -> Result<Vec<Stmt>, Diagnostic> {
    let mut out = Vec::with_capacity(stmts.len());
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, expr, span } => {
                if let Ok(ty) = infer_expr(expr, env, locals, None, *span) {
                    locals.insert(name.clone(), ty);
                }
                out.push(stmt.clone());
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => {
                let mut tl = locals.clone();
                let tb = expand_for_inner(then_body, env, &mut tl, counter, budget)?;
                let mut el = locals.clone();
                let eb = expand_for_inner(else_body, env, &mut el, counter, budget)?;
                out.push(Stmt::If {
                    cond: cond.clone(),
                    then_body: tb,
                    else_body: eb,
                    span: *span,
                });
            }
            Stmt::Perform {
                label,
                bind,
                effect,
                args,
                handlers,
                span,
            } => {
                let mut new_handlers = Vec::with_capacity(handlers.len());
                let eff_decl = env.effects.get(effect);
                for h in handlers {
                    let mut hl = locals.clone();
                    if let (Some(rv), Some(e)) = (h.pattern.rejected_bind(), eff_decl)
                        && let Some(rty) = &e.rejects
                    {
                        hl.insert(rv.to_string(), rty.clone());
                    }
                    let nb = expand_for_inner(&h.body, env, &mut hl, counter, budget)?;
                    let mut nh = h.clone();
                    nh.body = nb;
                    new_handlers.push(nh);
                }
                if let (Some(b), Some(e)) = (bind, eff_decl) {
                    locals.insert(b.clone(), e.ret.clone());
                }
                out.push(Stmt::Perform {
                    label: label.clone(),
                    bind: bind.clone(),
                    effect: effect.clone(),
                    args: args.clone(),
                    handlers: new_handlers,
                    span: *span,
                });
            }
            Stmt::Quorum {
                label,
                required,
                total,
                branches,
                handlers,
                span,
            } => {
                let mut new_handlers = Vec::with_capacity(handlers.len());
                for h in handlers {
                    let mut hl = locals.clone();
                    let nb = expand_for_inner(&h.body, env, &mut hl, counter, budget)?;
                    let mut nh = h.clone();
                    nh.body = nb;
                    new_handlers.push(nh);
                }
                out.push(Stmt::Quorum {
                    label: label.clone(),
                    required: *required,
                    total: *total,
                    branches: branches.clone(),
                    handlers: new_handlers,
                    span: *span,
                });
            }
            Stmt::For {
                var,
                domain,
                body,
                span,
            } => {
                // Determine whether domain is a pure enum universe or a runtime finite set/map expression.
                let enum_name_opt = match domain {
                    QuantifierDomain::EnumType(ename) => Some(ename.clone()),
                    QuantifierDomain::Expr(dom_expr) => {
                        if let Expr::Ident(name) = dom_expr.as_ref()
                            && !locals.contains_key(name)
                            && !env.fields.contains_key(name)
                            && env.enums.contains_key(name)
                        {
                            Some(name.clone())
                        } else {
                            None
                        }
                    }
                };

                if let Some(ename) = enum_name_opt {
                    let variants = env.enums.get(&ename).ok_or_else(|| {
                        Diagnostic::new(
                            Some(*span),
                            "E_UNKNOWN_TYPE",
                            format!("unknown finite enum type '{ename}' in 'for' loop"),
                        )
                    })?;
                    for v in variants {
                        if *budget == 0 {
                            return Err(Diagnostic::new(
                                Some(*span),
                                "E_FOR_UNROLL_LIMIT",
                                format!(
                                    "finite 'for' loop unrolling exceeded maximum of {MAX_FOR_UNROLL_ITERS} iterations"
                                ),
                            ));
                        }
                        *budget -= 1;
                        let repl = Expr::EnumVariant {
                            enum_name: ename.clone(),
                            variant: v.clone(),
                        };
                        let subst_body = subst_var_in_stmts(body, var, &repl);
                        let mut iter_locals = locals.clone();
                        let mut expanded =
                            expand_for_inner(&subst_body, env, &mut iter_locals, counter, budget)?;
                        out.append(&mut expanded);
                    }
                } else if let QuantifierDomain::Expr(dom_expr) = domain {
                    let dom_ty = infer_expr(dom_expr, env, locals, None, *span)?;
                    let (elem_ty, check_method) = match &dom_ty {
                        TypeExpr::Set(inner) => (inner.as_ref().clone(), "contains"),
                        TypeExpr::Map(k, _) => (k.as_ref().clone(), "contains_key"),
                        other => {
                            return Err(Diagnostic::new(
                                Some(*span),
                                "E_FOR_DOMAIN",
                                format!(
                                    "finite 'for' loop domain must be an enum type, set<Enum|bool>, or map<Enum|bool, V>, got '{other}'"
                                ),
                            ));
                        }
                    };
                    let Some(universe) = finite_domain_values(&elem_ty, env) else {
                        return Err(Diagnostic::new(
                            Some(*span),
                            "E_FOR_DOMAIN",
                            format!(
                                "finite 'for' loop element type '{elem_ty}' is not finite (expected enum or bool)"
                            ),
                        ));
                    };
                    let loop_id = *counter;
                    *counter += 1;
                    // Snapshot membership of every finite universe element into immutable `bool`
                    // locals BEFORE executing any iteration body. This guarantees exact
                    // snapshot-on-entry semantics with zero collection aliasing and zero heap
                    // allocations across Rust, TypeScript, Go, Java, Python, SMT, Lean 4, and TLA+.
                    let mut snap_flags = Vec::with_capacity(universe.len());
                    let mut snap_locals = locals.clone();
                    for (elem_idx, elem_val) in universe.iter().enumerate() {
                        let flag_name = format!("__for_has_{loop_id}_{elem_idx}");
                        out.push(Stmt::Let {
                            name: flag_name.clone(),
                            expr: Expr::MethodCall {
                                receiver: Box::new((**dom_expr).clone()),
                                method: check_method.to_string(),
                                args: vec![elem_val.clone()],
                            },
                            span: *span,
                        });
                        snap_locals.insert(flag_name.clone(), TypeExpr::Bool);
                        snap_flags.push(flag_name);
                    }

                    for (elem_val, flag_name) in universe.into_iter().zip(snap_flags) {
                        if *budget == 0 {
                            return Err(Diagnostic::new(
                                Some(*span),
                                "E_FOR_UNROLL_LIMIT",
                                format!(
                                    "finite 'for' loop unrolling exceeded maximum of {MAX_FOR_UNROLL_ITERS} iterations"
                                ),
                            ));
                        }
                        *budget -= 1;
                        let subst_body = subst_var_in_stmts(body, var, &elem_val);
                        let mut iter_locals = snap_locals.clone();
                        let expanded_then = expand_for_inner(
                            &subst_body,
                            env,
                            &mut iter_locals,
                            counter,
                            budget,
                        )?;
                        out.push(Stmt::If {
                            cond: Expr::Ident(flag_name),
                            then_body: expanded_then,
                            else_body: Vec::new(),
                            span: *span,
                        });
                    }
                }
            }
            _ => out.push(stmt.clone()),
        }
    }
    Ok(out)
}

fn subst_var_in_expr(expr: &Expr, var: &str, repl: &Expr) -> Expr {
    match expr {
        Expr::Ident(name) if name == var => repl.clone(),
        Expr::Bool(_)
        | Expr::U64(_)
        | Expr::Str(_)
        | Expr::Unit
        | Expr::None
        | Expr::Opaque(_)
        | Expr::Ident(_)
        | Expr::EnumVariant { .. } => expr.clone(),
        Expr::Some(inner) => Expr::Some(Box::new(subst_var_in_expr(inner, var, repl))),
        Expr::Secret(inner) => Expr::Secret(Box::new(subst_var_in_expr(inner, var, repl))),
        Expr::SetLit(xs) => Expr::SetLit(xs.iter().map(|x| subst_var_in_expr(x, var, repl)).collect()),
        Expr::MapLit(entries) => Expr::MapLit(
            entries
                .iter()
                .map(|(k, v)| (subst_var_in_expr(k, var, repl), subst_var_in_expr(v, var, repl)))
                .collect(),
        ),
        Expr::StructLit {
            struct_name,
            fields,
        } => Expr::StructLit {
            struct_name: struct_name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), subst_var_in_expr(v, var, repl)))
                .collect(),
        },
        Expr::FieldAccess { receiver, field } => Expr::FieldAccess {
            receiver: Box::new(subst_var_in_expr(receiver, var, repl)),
            field: field.clone(),
        },
        Expr::FnCall { name, args } => Expr::FnCall {
            name: name.clone(),
            args: args.iter().map(|a| subst_var_in_expr(a, var, repl)).collect(),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr::IfExpr {
            cond: Box::new(subst_var_in_expr(cond, var, repl)),
            then_expr: Box::new(subst_var_in_expr(then_expr, var, repl)),
            else_expr: Box::new(subst_var_in_expr(else_expr, var, repl)),
        },
        Expr::Quantifier {
            kind,
            var: qvar,
            domain,
            body,
        } => {
            let new_dom = match domain {
                QuantifierDomain::EnumType(e) => QuantifierDomain::EnumType(e.clone()),
                QuantifierDomain::Expr(de) => {
                    QuantifierDomain::Expr(Box::new(subst_var_in_expr(de, var, repl)))
                }
            };
            let new_body = if qvar == var {
                (**body).clone()
            } else {
                subst_var_in_expr(body, var, repl)
            };
            Expr::Quantifier {
                kind: *kind,
                var: qvar.clone(),
                domain: new_dom,
                body: Box::new(new_body),
            }
        }
        Expr::Unary { op, expr } => Expr::Unary {
            op: *op,
            expr: Box::new(subst_var_in_expr(expr, var, repl)),
        },
        Expr::Binary { op, left, right } => Expr::Binary {
            op: *op,
            left: Box::new(subst_var_in_expr(left, var, repl)),
            right: Box::new(subst_var_in_expr(right, var, repl)),
        },
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => Expr::MethodCall {
            receiver: Box::new(subst_var_in_expr(receiver, var, repl)),
            method: method.clone(),
            args: args.iter().map(|a| subst_var_in_expr(a, var, repl)).collect(),
        },
    }
}

fn subst_var_in_stmts(stmts: &[Stmt], var: &str, repl: &Expr) -> Vec<Stmt> {
    let mut out = Vec::with_capacity(stmts.len());
    let mut shadowed = false;
    for stmt in stmts {
        if shadowed {
            out.push(stmt.clone());
            continue;
        }
        match stmt {
            Stmt::Let { name, expr, span } => {
                let new_expr = subst_var_in_expr(expr, var, repl);
                out.push(Stmt::Let {
                    name: name.clone(),
                    expr: new_expr,
                    span: *span,
                });
                if name == var {
                    shadowed = true;
                }
            }
            Stmt::Assign { field, expr, span } => out.push(Stmt::Assign {
                field: field.clone(),
                expr: subst_var_in_expr(expr, var, repl),
                span: *span,
            }),
            Stmt::SetInsert { field, expr, span } => out.push(Stmt::SetInsert {
                field: field.clone(),
                expr: subst_var_in_expr(expr, var, repl),
                span: *span,
            }),
            Stmt::MapInsert {
                field,
                key,
                value,
                span,
            } => out.push(Stmt::MapInsert {
                field: field.clone(),
                key: subst_var_in_expr(key, var, repl),
                value: subst_var_in_expr(value, var, repl),
                span: *span,
            }),
            Stmt::SetRemove { field, expr, span } => out.push(Stmt::SetRemove {
                field: field.clone(),
                expr: subst_var_in_expr(expr, var, repl),
                span: *span,
            }),
            Stmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => out.push(Stmt::If {
                cond: subst_var_in_expr(cond, var, repl),
                then_body: subst_var_in_stmts(then_body, var, repl),
                else_body: subst_var_in_stmts(else_body, var, repl),
                span: *span,
            }),
            Stmt::For {
                var: inner_var,
                domain,
                body,
                span,
            } => {
                let new_dom = match domain {
                    QuantifierDomain::EnumType(e) => QuantifierDomain::EnumType(e.clone()),
                    QuantifierDomain::Expr(de) => {
                        QuantifierDomain::Expr(Box::new(subst_var_in_expr(de, var, repl)))
                    }
                };
                let new_body = if inner_var == var {
                    body.clone()
                } else {
                    subst_var_in_stmts(body, var, repl)
                };
                out.push(Stmt::For {
                    var: inner_var.clone(),
                    domain: new_dom,
                    body: new_body,
                    span: *span,
                });
            }
            Stmt::Return { value, span } => {
                let new_val = match value {
                    ReturnValue::OkUnit => ReturnValue::OkUnit,
                    ReturnValue::OkExpr(e) => ReturnValue::OkExpr(subst_var_in_expr(e, var, repl)),
                    ReturnValue::ErrMsg(m) => ReturnValue::ErrMsg(m.clone()),
                };
                out.push(Stmt::Return {
                    value: new_val,
                    span: *span,
                });
            }
            Stmt::Perform { .. } | Stmt::Quorum { .. } => out.push(stmt.clone()),
        }
    }
    out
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
            Stmt::For { .. } => {
                // Already statically unrolled by `expand_for_loops_in_stmts` prior to `lower_seq`.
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
