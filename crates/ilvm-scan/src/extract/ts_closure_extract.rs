use std::collections::{BTreeMap, BTreeSet};

use oxc_ast::ast::{
    AssignmentTarget, BinaryOperator, CallExpression, Expression, LogicalOperator,
    Statement, UnaryOperator,
};

use crate::model::{Language, TypeStateMatrix};
use crate::ts_closure::{
    ClosureSlot, collect_closure_slots, extract_effect_on_cleanup_param,
    is_sync_throwing_browser_ctor,
};
use super::annotations::*;
use super::ir_render::*;
use super::py_extract::inline_helper_stmts_with_try_ctx;
use super::ts_extract::*;
use super::util::*;
use super::{
    AbsCond, AbsStmt, ExtractedField, ExtractedFieldDomain, ExtractedFlow, ExtractedFsm,
    MAX_CHECKPOINTS_PER_FLOW, MAX_FLOWS_PER_TYPE, MAX_INLINED_STMTS,
};

struct ClosureLowerEnv<'a, 'b> {
    src: &'a str,
    slots: &'b BTreeMap<String, ClosureSlot>,
    setter_to_slot: &'b BTreeMap<String, String>,
    field_map: &'b BTreeMap<String, ExtractedField>,
    sibling_bodies: &'b BTreeMap<String, Vec<AbsStmt>>,
    current_name: &'b str,
    v06_frontend: bool,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn extract_ts_closure_unit_fsm(
    src: &str,
    program_stmts: &[Statement<'_>],
    matrix: &TypeStateMatrix,
    unit: &crate::ts_closure::TopLevelUnit<'_>,
    workspace_enums: &BTreeMap<String, Vec<String>>,
    ts_object_schemas: &BTreeMap<String, String>,
    used_enums: BTreeMap<String, Vec<String>>,
    mut fields: Vec<ExtractedField>,
    field_map: BTreeMap<String, ExtractedField>,
    matrix_methods: &BTreeMap<&str, &crate::model::MethodFieldSummary>,
    v06_frontend: bool,
) -> Result<ExtractedFsm, String> {
    let slots = collect_closure_slots(unit.stmts, src, workspace_enums, true);
    let mut setter_to_slot: BTreeMap<String, String> = BTreeMap::new();
    for (sname, slot) in &slots {
        if let Some(ref setter) = slot.setter_name {
            setter_to_slot.insert(setter.clone(), sname.clone());
        }
        if slot.bool_initial_true
            && let Some(ef) = fields.iter_mut().find(|f| f.source_name == *sname)
        {
            ef.init_expr = "true".to_string();
        }
    }

    let line_starts: Vec<u32> = std::iter::once(0u32)
        .chain(
            src.bytes()
                .enumerate()
                .filter_map(|(i, b)| (b == b'\n').then_some((i + 1) as u32)),
        )
        .collect();
    let line_of = |off: u32| -> usize {
        match line_starts.binary_search(&off) {
            Ok(i) => i + 1,
            Err(i) => i.max(1),
        }
    };

    // Collect nested transitions using our shared closure transition collector
    // Tuple: (name, line, is_async, is_reentrant_effect_cleanup, is_terminal_cleanup, delegates_to, body_stmts)
    let mut raw_transitions: Vec<ClosureTransitionSlice<'_>> = Vec::new();
    collect_closure_transition_slices(unit.stmts, &line_of, v06_frontend, &mut raw_transitions);

    // Pre-lower sibling closures (1 pass) when `v06_frontend` is enabled so Vue `onScopeDispose(() => stop())`,
    // `onScopeDispose(stop)`, `onWatcherCleanup(stop)`, and `watchEffect(() => start())` inline 1-hop calls.
    let mut sibling_bodies: BTreeMap<String, Vec<AbsStmt>> = BTreeMap::new();
    if v06_frontend {
        let empty_siblings = BTreeMap::new();
        for (tname, _, _, is_reentrant_cleanup, is_terminal_cleanup, delegates_to, body_stmts) in
            &raw_transitions
        {
            if *is_reentrant_cleanup || *is_terminal_cleanup || delegates_to.is_some() {
                continue;
            }
            let env = ClosureLowerEnv {
                src,
                slots: &slots,
                setter_to_slot: &setter_to_slot,
                field_map: &field_map,
                sibling_bodies: &empty_siblings,
                current_name: tname,
                v06_frontend,
            };
            let mut binder = ExtCondBinder::new();
            let mut cp_count = 0usize;
            let mut abs_body = Vec::new();
            let mut ctx = TsTryCtx::default();
            lower_closure_stmts(body_stmts, &env, &mut ctx, &mut binder, &mut cp_count, &mut abs_body);
            if !ctx.deferred_settlements.is_empty() && !ends_with_terminal_return(&abs_body) {
                abs_body.append(&mut ctx.deferred_settlements);
            }
            let abs_body = prune_noop_stmts(abs_body);
            if has_effect_or_assign(&abs_body) {
                sibling_bodies.insert(tname.clone(), abs_body);
            }
        }
    }

    let mut flows = Vec::new();
    let mut has_teardown = false;
    let mut used_flow_names = BTreeSet::new();

    for (
        tname,
        tline,
        is_async,
        is_reentrant_cleanup,
        is_terminal_cleanup,
        delegates_to,
        body_stmts,
    ) in raw_transitions
    {
        let env = ClosureLowerEnv {
            src,
            slots: &slots,
            setter_to_slot: &setter_to_slot,
            field_map: &field_map,
            sibling_bodies: &sibling_bodies,
            current_name: &tname,
            v06_frontend,
        };
        let mut binder = ExtCondBinder::new();
        let mut cp_count = 0usize;
        let mut abs_body = Vec::new();
        let mut ctx = TsTryCtx::default();
        if let Some(ref target) = delegates_to {
            if let Some(sub) = sibling_bodies.get(target) {
                let err_cl = ctx.error_cleanup();
                let cancel_cl = ctx.cancel_cleanup();
                inline_helper_stmts_with_try_ctx(
                    sub,
                    &mut binder,
                    &mut cp_count,
                    &err_cl,
                    &cancel_cl,
                    true,
                    &mut abs_body,
                );
            }
        } else {
            lower_closure_stmts(
                body_stmts,
                &env,
                &mut ctx,
                &mut binder,
                &mut cp_count,
                &mut abs_body,
            );
        }
        if !ctx.deferred_settlements.is_empty() && !ends_with_terminal_return(&abs_body) {
            abs_body.append(&mut ctx.deferred_settlements);
        }
        let abs_body = prune_noop_stmts(abs_body);
        if !has_effect_or_assign(&abs_body) {
            continue;
        }
        let meta = matrix_methods.get(tname.as_str()).copied();
        // React `useEffect`/`useLayoutEffect`/`useIsomorphicLayoutEffect` and Vue `watch`/`watchEffect`
        // cleanups are re-entrant cycle resets (invoked repeatedly on dependency updates), whereas
        // `onScopeDispose`/`onUnmounted` are irreversible unmount teardowns.
        let is_teardown = if is_reentrant_cleanup {
            false
        } else {
            is_terminal_cleanup
                || meta
                    .map(|m| m.is_teardown)
                    .unwrap_or_else(|| is_structural_teardown_body(&abs_body, &fields))
        };
        if is_teardown {
            has_teardown = true;
        }
        let ext_params = retain_used_ext_params(&abs_body, binder.params);
        let base_flow = if is_teardown {
            format!("teardown_{}", sanitize_lower_ident(&tname, "t"))
        } else {
            sanitize_lower_ident(&tname, "t")
        };
        let mut ilvm_name = base_flow;
        let mut suffix = 2usize;
        while !used_flow_names.insert(ilvm_name.clone()) {
            ilvm_name = format!("{}_{suffix}", sanitize_lower_ident(&tname, "t"));
            suffix += 1;
        }
        flows.push(ExtractedFlow {
            source_name: tname,
            ilvm_name,
            line: tline,
            is_async,
            is_teardown,
            is_drop: false,
            is_mut_self: true,
            consumes_self: false,
            consumes_self_terminally: false,
            returns_result: false,
            params: Vec::new(),
            ext_params,
            body: abs_body,
        });
    }

    let mut user_invariants = Vec::new();
    let mut user_liveness = Vec::new();
    let mut used_inv_ids = BTreeSet::new();
    let mut seen_inv_exprs = BTreeSet::new();
    let mut inv_seq = 1usize;
    let mut live_seq = 1usize;
    let u_start = byte_offset_to_line(src, unit.start_offset as usize);
    let u_end = byte_offset_to_line(src, unit.end_offset as usize).max(u_start);
    collect_annotation_invariants(
        src,
        &[(u_start, u_end)],
        &fields,
        &used_enums,
        has_teardown,
        false,
        &mut inv_seq,
        &mut live_seq,
        &mut used_inv_ids,
        &mut seen_inv_exprs,
        &mut user_invariants,
        &mut user_liveness,
    )?;

    let factory_params =
        find_ts_top_level_fn_params(program_stmts, &matrix.type_name, src, ts_object_schemas);
    let factory_default_ok = factory_params.iter().all(|p| p.has_default);

    flows.truncate(MAX_FLOWS_PER_TYPE);
    Ok(ExtractedFsm {
        file: matrix.file.clone(),
        line: matrix.line,
        language: Language::TypeScript,
        type_name: matrix.type_name.clone(),
        module_name: to_snake_module(&matrix.type_name),
        enums: used_enums,
        fields,
        has_teardown,
        ctor_name: Some("ts_factory".to_string()),
        ctor_params: factory_params,
        is_default_constructible: factory_default_ok,
        flows,
        user_invariants,
        user_liveness,
        adopted_fields: BTreeSet::new(),
        overwritten_presence_fields: BTreeSet::new(),
        ilvm_source: String::new(),
    })
}

pub(super) type ClosureTransitionSlice<'a> = (
    String,
    usize,
    bool,
    bool,
    bool,
    Option<String>,
    &'a [Statement<'a>],
);

pub(super) fn collect_closure_transition_slices<'a>(
    stmts: &'a [Statement<'a>],
    line_of: &dyn Fn(u32) -> usize,
    v06_frontend: bool,
    out: &mut Vec<ClosureTransitionSlice<'a>>,
) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(body) = &f.body
                {
                    out.push((
                        id.name.as_str().to_string(),
                        line_of(f.span.start),
                        f.r#async,
                        false,
                        false,
                        None,
                        &body.statements,
                    ));
                }
            }
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let oxc_ast::ast::BindingPattern::BindingIdentifier(bi) = &decl.id
                        && let Some(init) = &decl.init
                        && let Some((is_async, sp, body_stmts)) = closure_fn_body_slice(init)
                    {
                        out.push((
                            bi.name.as_str().to_string(),
                            line_of(sp),
                            is_async,
                            false,
                            false,
                            None,
                            body_stmts,
                        ));
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = &es.expression
                    && let Some(hname) = match &call.callee {
                        Expression::Identifier(id) => Some(id.name.as_str()),
                        Expression::StaticMemberExpression(sm) => Some(sm.property.name.as_str()),
                        _ => None,
                    }
                {
                    if matches!(
                        hname,
                        "useEffect"
                            | "useLayoutEffect"
                            | "useIsomorphicLayoutEffect"
                            | "watch"
                            | "watchEffect"
                    ) {
                        let cb_arg = if hname == "watch" {
                            call.arguments.get(1)
                        } else {
                            call.arguments.first()
                        };
                        if let Some(cb) = cb_arg.and_then(|a| a.as_expression())
                            && let Some((is_async, sp, body_stmts)) = closure_fn_body_slice(cb)
                        {
                            let line = line_of(sp);
                            out.push((
                                format!("{hname}_L{line}"),
                                line,
                                is_async,
                                false,
                                false,
                                None,
                                body_stmts,
                            ));
                            for s in body_stmts {
                                if let Statement::ReturnStatement(r) = s
                                    && let Some(arg) = &r.argument
                                {
                                    if let Some((ca, csp, cstmts)) = closure_fn_body_slice(arg) {
                                        let cline = line_of(csp);
                                        out.push((
                                            format!("{hname}_cleanup_L{cline}"),
                                            cline,
                                            ca,
                                            true,
                                            false,
                                            None,
                                            cstmts,
                                        ));
                                    } else if v06_frontend
                                        && let Some(target) = extract_direct_fn_ident_or_call(arg)
                                    {
                                        let cline = line_of(oxc_span::GetSpan::span(arg).start);
                                        out.push((
                                            format!("{hname}_cleanup_L{cline}"),
                                            cline,
                                            false,
                                            true,
                                            false,
                                            Some(target),
                                            &[],
                                        ));
                                    }
                                }
                            }
                            if v06_frontend {
                                let on_cleanup_param = extract_effect_on_cleanup_param(cb, hname);
                                collect_vue_cleanup_slices(
                                    body_stmts,
                                    hname,
                                    on_cleanup_param,
                                    line_of,
                                    out,
                                );
                            }
                        }
                    } else if matches!(hname, "onScopeDispose" | "onUnmounted" | "onBeforeUnmount")
                        && let Some(cb) = call.arguments.first().and_then(|a| a.as_expression())
                    {
                        if let Some((is_async, sp, body_stmts)) = closure_fn_body_slice(cb) {
                            let line = line_of(sp);
                            out.push((
                                format!("{hname}_cleanup_L{line}"),
                                line,
                                is_async,
                                false,
                                true,
                                None,
                                body_stmts,
                            ));
                        } else if v06_frontend
                            && let Some(target) = extract_direct_fn_ident_or_call(cb)
                        {
                            let line = line_of(oxc_span::GetSpan::span(cb).start);
                            out.push((
                                format!("{hname}_cleanup_L{line}"),
                                line,
                                false,
                                false,
                                true,
                                Some(target),
                                &[],
                            ));
                        }
                    }
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(Expression::ObjectExpression(oe)) = &ret.argument {
                    for prop in &oe.properties {
                        if let oxc_ast::ast::ObjectPropertyKind::ObjectProperty(op) = prop
                            && let oxc_ast::ast::PropertyKey::StaticIdentifier(id) = &op.key
                            && let Some((is_async, sp, body_stmts)) = closure_fn_body_slice(&op.value)
                        {
                            out.push((
                                id.name.as_str().to_string(),
                                line_of(sp),
                                is_async,
                                false,
                                false,
                                None,
                                body_stmts,
                            ));
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn extract_direct_fn_ident_or_call(expr: &Expression<'_>) -> Option<String> {
    match expr {
        Expression::Identifier(id) => Some(id.name.as_str().to_string()),
        Expression::ParenthesizedExpression(p) => extract_direct_fn_ident_or_call(&p.expression),
        Expression::TSAsExpression(a) => extract_direct_fn_ident_or_call(&a.expression),
        Expression::ArrowFunctionExpression(af) => {
            if let Some(e) = af.body.as_expression()
                && let Expression::CallExpression(call) = e
                && let Expression::Identifier(id) = &call.callee
            {
                return Some(id.name.as_str().to_string());
            }
            None
        }
        _ => None,
    }
}

fn collect_vue_cleanup_slices<'a>(
    stmts: &'a [Statement<'a>],
    hname: &str,
    on_cleanup_param: Option<&str>,
    line_of: &dyn Fn(u32) -> usize,
    out: &mut Vec<ClosureTransitionSlice<'a>>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = &es.expression
                    && let Some(cname) = match &call.callee {
                        Expression::Identifier(id) => Some(id.name.as_str()),
                        Expression::StaticMemberExpression(sm) => Some(sm.property.name.as_str()),
                        _ => None,
                    }
                    && (cname == "onWatcherCleanup"
                        || on_cleanup_param.is_some_and(|p| p == cname))
                    && let Some(cb) = call.arguments.first().and_then(|a| a.as_expression())
                {
                    if let Some((ca, csp, cstmts)) = closure_fn_body_slice(cb) {
                        let cline = line_of(csp);
                        out.push((
                            format!("{hname}_cleanup_L{cline}"),
                            cline,
                            ca,
                            true,
                            false,
                            None,
                            cstmts,
                        ));
                    } else if let Some(target) = extract_direct_fn_ident_or_call(cb) {
                        let cline = line_of(oxc_span::GetSpan::span(cb).start);
                        out.push((
                            format!("{hname}_cleanup_L{cline}"),
                            cline,
                            false,
                            true,
                            false,
                            Some(target),
                            &[],
                        ));
                    }
                }
            }
            Statement::BlockStatement(b) => {
                collect_vue_cleanup_slices(&b.body, hname, on_cleanup_param, line_of, out);
            }
            Statement::IfStatement(ifs) => {
                if let Statement::BlockStatement(b) = &ifs.consequent {
                    collect_vue_cleanup_slices(&b.body, hname, on_cleanup_param, line_of, out);
                }
                if let Some(Statement::BlockStatement(b)) = &ifs.alternate {
                    collect_vue_cleanup_slices(&b.body, hname, on_cleanup_param, line_of, out);
                }
            }
            _ => {}
        }
    }
}

pub(super) fn closure_fn_body_slice<'a>(expr: &'a Expression<'a>) -> Option<(bool, u32, &'a [Statement<'a>])> {
    match expr {
        Expression::ParenthesizedExpression(p) => closure_fn_body_slice(&p.expression),
        Expression::TSAsExpression(a) => closure_fn_body_slice(&a.expression),
        Expression::ArrowFunctionExpression(af) => match &af.body {
            oxc_ast::ast::ArrowFunctionBody::FunctionBody(fb) => {
                Some((af.r#async, af.span.start, &fb.statements))
            }
            _ => None,
        },
        Expression::FunctionExpression(fe) => fe
            .body
            .as_ref()
            .map(|fb| (fe.r#async, fe.span.start, fb.statements.as_slice())),
        Expression::CallExpression(call) => {
            let cname = match &call.callee {
                Expression::Identifier(id) => Some(id.name.as_str()),
                Expression::StaticMemberExpression(sm) => Some(sm.property.name.as_str()),
                _ => None,
            };
            if matches!(cname, Some("useCallback" | "useMemo"))
                && let Some(first) = call.arguments.first().and_then(|a| a.as_expression())
            {
                return closure_fn_body_slice(first);
            }
            None
        }
        _ => None,
    }
}

fn lower_closure_stmts<'a>(
    stmts: &'a [Statement<'a>],
    env: &ClosureLowerEnv<'_, '_>,
    ctx: &mut TsTryCtx<'a>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    for stmt in stmts {
        if out.len() >= MAX_INLINED_STMTS {
            break;
        }
        match stmt {
            Statement::BlockStatement(b) => {
                lower_closure_stmts(&b.body, env, ctx, binder, cp_count, out);
            }
            Statement::ExpressionStatement(es) => {
                lower_closure_expr(&es.expression, env, ctx, binder, cp_count, out);
            }
            Statement::FunctionDeclaration(fd) => {
                if env.v06_frontend
                    && let (Some(id), Some(body)) = (&fd.id, &fd.body)
                {
                    ctx.local_callbacks
                        .insert(id.name.to_string(), LocalTsCallback::Stmts(&body.statements));
                }
            }
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init {
                        if let oxc_ast::ast::BindingPattern::BindingIdentifier(id) = &decl.id {
                            if let Some(cb) = ts_local_callback(init) {
                                ctx.local_callbacks.insert(id.name.to_string(), cb);
                                continue;
                            }
                            if env.v06_frontend
                                && matches!(
                                    init,
                                    Expression::NewExpression(ne)
                                        if matches!(&ne.callee, Expression::Identifier(cid) if cid.name == "AbortController")
                                )
                            {
                                ctx.local_abort_vars.insert(id.name.to_string());
                            }
                        }
                        lower_closure_expr(init, env, ctx, binder, cp_count, out);
                    }
                }
            }
            Statement::IfStatement(ifs) => {
                let mut then_body = Vec::new();
                let then_mark = ctx.deferred_settlements.len();
                lower_closure_stmts(
                    std::slice::from_ref(&ifs.consequent),
                    env,
                    ctx,
                    binder,
                    cp_count,
                    &mut then_body,
                );
                if ctx.deferred_settlements.len() > then_mark {
                    let branch_deferred: Vec<AbsStmt> =
                        ctx.deferred_settlements.drain(then_mark..).collect();
                    if !ends_with_terminal_return(&then_body) {
                        then_body.extend(branch_deferred);
                    }
                }
                let mut else_body = Vec::new();
                if let Some(alt) = &ifs.alternate {
                    let else_mark = ctx.deferred_settlements.len();
                    lower_closure_stmts(
                        std::slice::from_ref(alt),
                        env,
                        ctx,
                        binder,
                        cp_count,
                        &mut else_body,
                    );
                    if ctx.deferred_settlements.len() > else_mark {
                        let branch_deferred: Vec<AbsStmt> =
                            ctx.deferred_settlements.drain(else_mark..).collect();
                        if !ends_with_terminal_return(&else_body) {
                            else_body.extend(branch_deferred);
                        }
                    }
                }
                if then_body.is_empty() && else_body.is_empty() {
                    continue;
                }
                if ctx.in_cleanup
                    && is_closure_identity_cleanup_guard(
                        &ifs.test,
                        env.slots,
                        env.field_map,
                        &then_body,
                        &else_body,
                    )
                {
                    out.extend(then_body);
                    continue;
                }
                if let Some(c) = extract_closure_cond(&ifs.test, env, ctx, binder) {
                    if branch_is_meaningful(&c, &then_body, &else_body) {
                        out.push(AbsStmt::If {
                            cond: c,
                            then_body,
                            else_body,
                        });
                    }
                } else {
                    out.extend(then_body);
                    out.extend(else_body);
                }
            }
            Statement::TryStatement(ts) => {
                let mut fin_stmts = Vec::new();
                if let Some(fin) = &ts.finalizer {
                    let mut dummy = *cp_count;
                    let prev_cleanup = ctx.in_cleanup;
                    ctx.in_cleanup = true;
                    lower_closure_stmts(&fin.body, env, ctx, binder, &mut dummy, &mut fin_stmts);
                    ctx.in_cleanup = prev_cleanup;
                }
                let mut catch_stmts = Vec::new();
                if let Some(h) = &ts.handler {
                    let mut dummy = *cp_count;
                    lower_closure_stmts(
                        &h.body.body,
                        env,
                        ctx,
                        binder,
                        &mut dummy,
                        &mut catch_stmts,
                    );
                }
                if !fin_stmts.is_empty() {
                    ctx.finally_stack.push(fin_stmts.clone());
                }
                if !catch_stmts.is_empty() {
                    ctx.catch_stack.push(catch_stmts);
                }
                lower_closure_stmts(&ts.block.body, env, ctx, binder, cp_count, out);
                if ts.handler.is_some() && !ctx.catch_stack.is_empty() {
                    ctx.catch_stack.pop();
                }
                if !fin_stmts.is_empty() {
                    ctx.finally_stack.pop();
                    out.extend(fin_stmts);
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    lower_closure_expr(arg, env, ctx, binder, cp_count, out);
                }
                for f in ctx.finally_stack.iter().rev() {
                    out.extend(f.clone());
                }
                out.extend(ctx.deferred_settlements.clone());
                out.push(AbsStmt::ReturnOk);
            }
            _ => {}
        }
    }
}

fn lower_closure_settlement_cb<'a>(
    arg_expr: &'a Expression<'a>,
    env: &ClosureLowerEnv<'_, '_>,
    ctx: &mut TsTryCtx<'a>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
) {
    let cb = ts_local_callback(arg_expr).or_else(|| {
        if let Expression::Identifier(id) = arg_expr {
            ctx.local_callbacks.get(id.name.as_str()).map(|c| match c {
                LocalTsCallback::Stmts(s) => LocalTsCallback::Stmts(s),
                LocalTsCallback::Expr(e) => LocalTsCallback::Expr(e),
            })
        } else {
            None
        }
    });
    let Some(cb) = cb else { return };
    let mut cb_stmts = Vec::new();
    let mut dummy_cp = *cp_count;
    let prev_cleanup = ctx.in_cleanup;
    ctx.in_cleanup = true;
    match cb {
        LocalTsCallback::Stmts(s) => {
            lower_closure_stmts(s, env, ctx, binder, &mut dummy_cp, &mut cb_stmts);
        }
        LocalTsCallback::Expr(e) => {
            lower_closure_expr(e, env, ctx, binder, &mut dummy_cp, &mut cb_stmts);
        }
    }
    ctx.in_cleanup = prev_cleanup;
    if !cb_stmts.is_empty() {
        ctx.deferred_settlements.extend(cb_stmts);
    }
}

fn lower_closure_expr<'a>(
    expr: &'a Expression<'a>,
    env: &ClosureLowerEnv<'_, '_>,
    ctx: &mut TsTryCtx<'a>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    match expr {
        Expression::AssignmentExpression(ae) => {
            lower_closure_expr(&ae.right, env, ctx, binder, cp_count, out);
            let slot_name = match &ae.left {
                AssignmentTarget::AssignmentTargetIdentifier(id)
                    if env.slots.get(id.name.as_str()).is_some_and(|s| s.box_prop.is_none()) =>
                {
                    Some(id.name.as_str().to_string())
                }
                AssignmentTarget::StaticMemberExpression(sm) => {
                    if let Expression::Identifier(id) = &sm.object
                        && env
                            .slots
                            .get(id.name.as_str())
                            .is_some_and(|s| s.box_prop == Some(sm.property.name.as_str()))
                    {
                        Some(id.name.as_str().to_string())
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some(sname) = slot_name {
                if env.v06_frontend
                    && let Expression::Identifier(rid) = &ae.right
                    && ctx.local_abort_vars.contains(rid.name.as_str())
                {
                    ctx.local_abort_to_slot
                        .insert(rid.name.to_string(), sname.clone());
                }
                if let Some(fld) = env.field_map.get(&sname)
                    && let Some(val) = ts_rhs_for_field(&ae.right, fld)
                {
                    out.push(AbsStmt::Assign {
                        ilvm_field: fld.ilvm_name.clone(),
                        expr: val,
                    });
                }
            }
        }
        Expression::AwaitExpression(aw) => {
            lower_closure_expr(&aw.argument, env, ctx, binder, cp_count, out);
            if *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                *cp_count += 1;
                let line = byte_offset_to_line(env.src, aw.span.start as usize);
                out.push(AbsStmt::IoCheckpoint {
                    line,
                    reason: "await".to_string(),
                    on_error: ctx.error_cleanup(),
                    on_cancel: ctx.cancel_cleanup(),
                });
            }
        }
        Expression::NewExpression(ne) => {
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    lower_closure_expr(e, env, ctx, binder, cp_count, out);
                }
            }
            if env.v06_frontend
                && is_sync_throwing_browser_ctor(expr)
                && *cp_count < MAX_CHECKPOINTS_PER_FLOW
            {
                *cp_count += 1;
                let line = byte_offset_to_line(env.src, ne.span.start as usize);
                out.push(AbsStmt::IoCheckpoint {
                    line,
                    reason: "browser_ctor_throw".to_string(),
                    on_error: ctx.error_cleanup(),
                    on_cancel: ctx.error_cleanup(),
                });
            }
        }
        Expression::UnaryExpression(ue) => {
            lower_closure_expr(&ue.argument, env, ctx, binder, cp_count, out);
        }
        Expression::ParenthesizedExpression(pe) => {
            lower_closure_expr(&pe.expression, env, ctx, binder, cp_count, out);
        }
        Expression::TSAsExpression(a) => {
            lower_closure_expr(&a.expression, env, ctx, binder, cp_count, out);
        }
        Expression::TSNonNullExpression(n) => {
            lower_closure_expr(&n.expression, env, ctx, binder, cp_count, out);
        }
        Expression::TSSatisfiesExpression(s) => {
            lower_closure_expr(&s.expression, env, ctx, binder, cp_count, out);
        }
        Expression::LogicalExpression(le) => {
            lower_closure_expr(&le.left, env, ctx, binder, cp_count, out);
            lower_closure_expr(&le.right, env, ctx, binder, cp_count, out);
        }
        Expression::ConditionalExpression(ce) => {
            lower_closure_expr(&ce.test, env, ctx, binder, cp_count, out);
            lower_closure_expr(&ce.consequent, env, ctx, binder, cp_count, out);
            lower_closure_expr(&ce.alternate, env, ctx, binder, cp_count, out);
        }
        Expression::ChainExpression(ce) => match &ce.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                lower_closure_call(call, env, ctx, binder, cp_count, out);
            }
            oxc_ast::ast::ChainElement::StaticMemberExpression(sm) => {
                lower_closure_expr(&sm.object, env, ctx, binder, cp_count, out);
            }
            _ => {}
        },
        Expression::CallExpression(call) => {
            lower_closure_call(call, env, ctx, binder, cp_count, out);
        }
        _ => {}
    }
}

fn lower_closure_call<'a>(
    call: &'a CallExpression<'a>,
    env: &ClosureLowerEnv<'_, '_>,
    ctx: &mut TsTryCtx<'a>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    // v0.6 frontend: inline immediate async/sync IIFE calls inside effect bodies: `(async () => { ... })()`
    if env.v06_frontend
        && let Some(cb) = ts_local_callback(&call.callee)
    {
        match cb {
            LocalTsCallback::Stmts(s) => lower_closure_stmts(s, env, ctx, binder, cp_count, out),
            LocalTsCallback::Expr(e) => lower_closure_expr(e, env, ctx, binder, cp_count, out),
        }
        return;
    }

    if let Expression::Identifier(id) = &call.callee {
        let name = id.name.as_str();
        if matches!(name, "clearTimeout" | "clearInterval" | "cancelAnimationFrame") {
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression()
                    && let Some(sname) = extract_closure_slot_read(e, env.slots)
                    && let Some(fld) = env.field_map.get(&sname)
                {
                    out.push(AbsStmt::Assign {
                        ilvm_field: fld.ilvm_name.clone(),
                        expr: "false".to_string(),
                    });
                }
            }
            return;
        } else if let Some(sname) = env.setter_to_slot.get(name)
            && let Some(fld) = env.field_map.get(sname)
            && let Some(first) = call.arguments.first().and_then(|a| a.as_expression())
            && let Some(val) = ts_rhs_for_field(first, fld)
        {
            out.push(AbsStmt::Assign {
                ilvm_field: fld.ilvm_name.clone(),
                expr: val,
            });
            return;
        } else if env.v06_frontend {
            // Invoke local inner helper callback declared inside an effect (`async function load() { ... }; load();`)
            if let Some(cb) = ctx.local_callbacks.get(name).map(|c| match c {
                LocalTsCallback::Stmts(s) => LocalTsCallback::Stmts(s),
                LocalTsCallback::Expr(e) => LocalTsCallback::Expr(e),
            }) {
                match cb {
                    LocalTsCallback::Stmts(s) => {
                        lower_closure_stmts(s, env, ctx, binder, cp_count, out);
                    }
                    LocalTsCallback::Expr(e) => {
                        lower_closure_expr(e, env, ctx, binder, cp_count, out);
                    }
                }
                return;
            }
            // 1-hop sibling closure inlining (e.g. `onScopeDispose(() => { stop(); })`, `watchEffect(() => { start(); })`)
            if name != env.current_name
                && let Some(sub) = env.sibling_bodies.get(name)
            {
                let err_cl = ctx.error_cleanup();
                let cancel_cl = ctx.cancel_cleanup();
                inline_helper_stmts_with_try_ctx(
                    sub,
                    binder,
                    cp_count,
                    &err_cl,
                    &cancel_cl,
                    true,
                    out,
                );
                return;
            }
        }
    } else if let Expression::StaticMemberExpression(sm) = &call.callee {
        let mname = sm.property.name.as_str();
        if env.v06_frontend
            && matches!(mname, "clearTimeout" | "clearInterval" | "cancelAnimationFrame")
        {
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression()
                    && let Some(sname) = extract_closure_slot_read(e, env.slots)
                    && let Some(fld) = env.field_map.get(&sname)
                {
                    out.push(AbsStmt::Assign {
                        ilvm_field: fld.ilvm_name.clone(),
                        expr: "false".to_string(),
                    });
                }
            }
            return;
        }
        if mname == "finally" {
            lower_closure_expr(&sm.object, env, ctx, binder, cp_count, out);
            if let Some(cb_arg) = call.arguments.first().and_then(|a| a.as_expression()) {
                lower_closure_settlement_cb(cb_arg, env, ctx, binder, cp_count);
            }
            return;
        }
        if mname == "then" {
            lower_closure_expr(&sm.object, env, ctx, binder, cp_count, out);
            if let (Some(ok_arg), Some(err_arg)) = (
                call.arguments.first().and_then(|a| a.as_expression()),
                call.arguments.get(1).and_then(|a| a.as_expression()),
            ) && let (Expression::Identifier(id1), Expression::Identifier(id2)) = (ok_arg, err_arg)
                && id1.name == id2.name
            {
                lower_closure_settlement_cb(ok_arg, env, ctx, binder, cp_count);
                return;
            }
            return;
        }
        if mname == "catch" {
            lower_closure_expr(&sm.object, env, ctx, binder, cp_count, out);
            return;
        }
        if let Some(sname) = extract_closure_slot_read(&sm.object, env.slots)
            && let Some(fld) = env.field_map.get(&sname)
        {
            match mname {
                "set" | "add" | "push" => {
                    out.push(AbsStmt::Assign {
                        ilvm_field: fld.ilvm_name.clone(),
                        expr: "true".to_string(),
                    });
                }
                "clear" | "abort" | "close" | "cancel" | "dispose" | "disconnect" | "delete"
                | "stop" => {
                    out.push(AbsStmt::Assign {
                        ilvm_field: fld.ilvm_name.clone(),
                        expr: "false".to_string(),
                    });
                }
                _ => {}
            }
        } else {
            lower_closure_expr(&sm.object, env, ctx, binder, cp_count, out);
        }
    }
    for arg in &call.arguments {
        if let Some(e) = arg.as_expression() {
            lower_closure_expr(e, env, ctx, binder, cp_count, out);
        }
    }
}

pub(super) fn extract_closure_slot_read(
    expr: &Expression<'_>,
    slots: &BTreeMap<String, ClosureSlot>,
) -> Option<String> {
    match expr {
        Expression::Identifier(id)
            if slots.get(id.name.as_str()).is_some_and(|s| s.box_prop.is_none()) =>
        {
            Some(id.name.as_str().to_string())
        }
        Expression::StaticMemberExpression(sm) => {
            if let Expression::Identifier(id) = &sm.object
                && slots
                    .get(id.name.as_str())
                    .is_some_and(|s| s.box_prop == Some(sm.property.name.as_str()))
            {
                Some(id.name.as_str().to_string())
            } else {
                None
            }
        }
        Expression::ParenthesizedExpression(p) => extract_closure_slot_read(&p.expression, slots),
        Expression::TSNonNullExpression(n) => extract_closure_slot_read(&n.expression, slots),
        _ => None,
    }
}

fn extract_abort_signal_slot_field(
    expr: &Expression<'_>,
    env: &ClosureLowerEnv<'_, '_>,
    ctx: &TsTryCtx<'_>,
) -> Option<String> {
    if !env.v06_frontend {
        return None;
    }
    match expr {
        Expression::ParenthesizedExpression(p) => extract_abort_signal_slot_field(&p.expression, env, ctx),
        // `ac.signal.aborted` or `controller.signal.aborted`
        Expression::StaticMemberExpression(sm) if sm.property.name == "aborted" => {
            if let Expression::StaticMemberExpression(sig) = &sm.object
                && sig.property.name == "signal"
            {
                if let Some(sname) = extract_closure_slot_read(&sig.object, env.slots)
                    && let Some(fld) = env.field_map.get(&sname)
                {
                    return Some(fld.ilvm_name.clone());
                }
                if let Expression::Identifier(id) = &sig.object
                    && let Some(sname) = ctx.local_abort_to_slot.get(id.name.as_str())
                    && let Some(fld) = env.field_map.get(sname)
                {
                    return Some(fld.ilvm_name.clone());
                }
            }
            None
        }
        // `controller !== ac` or `ac !== controller`
        Expression::BinaryExpression(be)
            if matches!(
                be.operator,
                BinaryOperator::Inequality | BinaryOperator::StrictInequality
            ) =>
        {
            let matched_slot = if let Expression::Identifier(id) = &be.right
                && let Some(sname) = ctx.local_abort_to_slot.get(id.name.as_str())
                && extract_closure_slot_read(&be.left, env.slots).as_deref() == Some(sname.as_str())
            {
                Some(sname.as_str())
            } else if let Expression::Identifier(id) = &be.left
                && let Some(sname) = ctx.local_abort_to_slot.get(id.name.as_str())
                && extract_closure_slot_read(&be.right, env.slots).as_deref() == Some(sname.as_str())
            {
                Some(sname.as_str())
            } else {
                None
            };
            matched_slot.and_then(|s| env.field_map.get(s).map(|f| f.ilvm_name.clone()))
        }
        _ => None,
    }
}

fn extract_closure_cond(
    expr: &Expression<'_>,
    env: &ClosureLowerEnv<'_, '_>,
    ctx: &TsTryCtx<'_>,
    binder: &mut ExtCondBinder,
) -> Option<AbsCond> {
    if let Some(ilvm_field) = extract_abort_signal_slot_field(expr, env, ctx) {
        let span = oxc_span::GetSpan::span(expr);
        let slice = env
            .src
            .get(span.start as usize..span.end as usize)
            .unwrap_or("aborted");
        let absent = AbsCond::FieldBool {
            ilvm_field,
            expected: false,
        };
        if let Some(ext) = binder.bind(slice.to_string()) {
            return Some(AbsCond::Or(Box::new(absent), Box::new(ext)));
        }
        return Some(absent);
    }
    match expr {
        Expression::ParenthesizedExpression(p) => {
            extract_closure_cond(&p.expression, env, ctx, binder)
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            let inner = extract_closure_cond(&u.argument, env, ctx, binder)?;
            Some(AbsCond::Not(Box::new(inner)))
        }
        Expression::LogicalExpression(le) => {
            let l = extract_closure_cond(&le.left, env, ctx, binder)?;
            let r = extract_closure_cond(&le.right, env, ctx, binder)?;
            match le.operator {
                LogicalOperator::And => Some(AbsCond::And(Box::new(l), Box::new(r))),
                LogicalOperator::Or => Some(AbsCond::Or(Box::new(l), Box::new(r))),
                LogicalOperator::Coalesce => Some(l),
            }
        }
        Expression::BinaryExpression(be) => {
            let is_eq = matches!(
                be.operator,
                BinaryOperator::Equality | BinaryOperator::StrictEquality
            );
            let is_ne = matches!(
                be.operator,
                BinaryOperator::Inequality | BinaryOperator::StrictInequality
            );
            if (is_eq || is_ne)
                && let Some(sname) = extract_closure_slot_read(&be.left, env.slots)
                && let Some(fld) = env.field_map.get(&sname)
                && let Some(val) = ts_rhs_for_field(&be.right, fld)
            {
                return match &fld.domain {
                    ExtractedFieldDomain::Enum { .. } => {
                        if is_eq {
                            Some(AbsCond::FieldEnumEq {
                                ilvm_field: fld.ilvm_name.clone(),
                                variant: val,
                            })
                        } else {
                            Some(AbsCond::FieldEnumNe {
                                ilvm_field: fld.ilvm_name.clone(),
                                variant: val,
                            })
                        }
                    }
                    _ => {
                        let b = val == "true";
                        Some(AbsCond::FieldBool {
                            ilvm_field: fld.ilvm_name.clone(),
                            expected: if is_eq { b } else { !b },
                        })
                    }
                };
            }
            let span = oxc_span::GetSpan::span(expr);
            let slice = env
                .src
                .get(span.start as usize..span.end as usize)
                .unwrap_or("ext");
            binder.bind(slice.to_string())
        }
        _ => {
            if let Some(sname) = extract_closure_slot_read(expr, env.slots)
                && let Some(fld) = env.field_map.get(&sname)
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: true,
                });
            }
            let span = oxc_span::GetSpan::span(expr);
            let slice = env
                .src
                .get(span.start as usize..span.end as usize)
                .unwrap_or("ext");
            binder.bind(slice.to_string())
        }
    }
}

pub(super) fn to_pascal_ident(s: &str) -> String {
    let mut out = String::new();
    let mut cap = true;
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() {
            if cap {
                out.push(ch.to_ascii_uppercase());
                cap = false;
            } else {
                out.push(ch);
            }
        } else {
            cap = true;
        }
    }
    if out.is_empty() {
        "State".to_string()
    } else {
        out
    }
}

