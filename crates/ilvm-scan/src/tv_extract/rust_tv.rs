//! Independent Rust AST Translation-Validation extractor backed by `syn::parse_file`.
//!
//! Extracts the ACTUAL emitted `NodeIdSet`/`<Enum>Set` bitmask ops, `<State>::initial()`,
//! `check_state_invariants()`, `Machine::step_into()`, `branch_outcome_matches_frame()`, and
//! `InMemoryPort::execute()` directly from the parsed Rust syntax tree — zero peeking at
//! `IrModule` transition bodies.

use std::collections::{BTreeMap, BTreeSet};

use ilvm_core::tv::{
    TvBinOp, TvBitmaskOp, TvBitmaskSetImpl, TvEffectApply, TvExpr, TvExtractedModel, TvFlowArm,
    TvFrameCtor, TvInvariantCheck, TvLanguage, TvOutcomeKind, TvQuorumArm, TvResumeArm, TvStmt,
    TvTypeSchema,
};
use syn::{
    BinOp, Expr, ExprAssign, ExprBinary, ExprBlock, ExprCall, ExprCast, ExprField, ExprIf,
    ExprLit, ExprMacro, ExprMatch, ExprMethodCall, ExprParen, ExprPath, ExprReference, ExprReturn,
    ExprStruct, ExprUnary, ImplItem, Item, Lit, Member, Pat, Stmt, Type, UnOp,
};

pub fn extract_rust_tv(
    source_label: &str,
    src: &str,
    schema: &TvTypeSchema,
) -> Result<TvExtractedModel, String> {
    let file = syn::parse_file(src).map_err(|e| format!("syn Rust parse error: {e}"))?;

    let mut model = TvExtractedModel {
        language: TvLanguage::Rust,
        source_label: source_label.to_string(),
        bitmask_sets: Vec::new(),
        initial_fields: BTreeMap::new(),
        invariants: Vec::new(),
        flow_arms: Vec::new(),
        resume_arms: Vec::new(),
        interrupt_arms: Vec::new(),
        quorum_arms: Vec::new(),
        effect_applies: Vec::new(),
        parse_warnings: Vec::new(),
    };

    // Map checkpoint_label -> (branch_count, checks_bounds, checks_dup_bit) from `branch_outcome_matches_frame`
    let mut quorum_meta: BTreeMap<String, (usize, bool, bool)> = BTreeMap::new();

    for item in &file.items {
        match item {
            Item::Fn(func) => {
                let fname = func.sig.ident.to_string();
                if fname == "check_state_invariants" {
                    extract_invariants_fn(&func.block.stmts, schema, &mut model.invariants);
                } else if fname == "branch_outcome_matches_frame" {
                    extract_quorum_meta_fn(&func.block.stmts, schema, &mut quorum_meta);
                }
            }
            Item::Impl(imp) => {
                let self_name = type_last_ident(&imp.self_ty);
                let trait_name = imp
                    .trait_
                    .as_ref()
                    .and_then(|(_, p, _)| p.segments.last().map(|s| s.ident.to_string()));

                if let Some(sn) = &self_name {
                    // 1. `<Enum>Set` bitmask set impl
                    if imp.trait_.is_none()
                        && let Some(ename) = sn.strip_suffix("Set")
                        && schema.enums.contains_key(ename)
                    {
                        model
                            .bitmask_sets
                            .push(extract_bitmask_impl(ename, &imp.items));
                    }
                    // 2. `<State>::initial()`
                    if imp.trait_.is_none() && sn == &schema.state_name {
                        for it in &imp.items {
                            if let ImplItem::Fn(m) = it
                                && m.sig.ident == "initial"
                            {
                                extract_initial_state(
                                    &m.block.stmts,
                                    schema,
                                    &mut model.initial_fields,
                                );
                            }
                        }
                    }
                    // 3. `Machine::step_into`
                    if imp.trait_.is_none() && sn == "Machine" {
                        for it in &imp.items {
                            if let ImplItem::Fn(m) = it
                                && m.sig.ident == "step_into"
                            {
                                extract_step_into(
                                    &m.block.stmts,
                                    schema,
                                    &quorum_meta,
                                    &mut model,
                                );
                            }
                        }
                    }
                    // 4. `impl <State>Port for InMemoryPort`
                    if sn == "InMemoryPort"
                        && trait_name
                            .as_deref()
                            .is_some_and(|t| t == format!("{}Port", schema.state_name))
                    {
                        for it in &imp.items {
                            if let ImplItem::Fn(m) = it
                                && m.sig.ident == "execute"
                            {
                                extract_inmemory_port(
                                    &m.block.stmts,
                                    schema,
                                    &mut model.effect_applies,
                                );
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // Backfill quorum metadata if `branch_outcome_matches_frame` came after `impl Machine`
    for qa in &mut model.quorum_arms {
        if let Some(&(n, cb, cd)) = quorum_meta.get(&qa.checkpoint_label) {
            if qa.branch_count == 0 {
                qa.branch_count = n;
            }
            qa.checks_bounds = cb;
            qa.checks_dup_bit = cd;
        }
    }

    Ok(model)
}

fn type_last_ident(ty: &Type) -> Option<String> {
    if let Type::Path(tp) = ty {
        tp.path.segments.last().map(|s| s.ident.to_string())
    } else {
        None
    }
}

fn path_segments(p: &syn::Path) -> Vec<String> {
    p.segments.iter().map(|s| s.ident.to_string()).collect()
}

fn unwrap_parens(mut e: &Expr) -> &Expr {
    loop {
        match e {
            Expr::Paren(ExprParen { expr, .. }) => e = expr,
            Expr::Group(g) => e = &g.expr,
            _ => return e,
        }
    }
}

fn expr_to_compact_str(_e: &Expr) -> String {
    "unrecognized_rust_expr".to_string()
}

fn extract_bitmask_impl(enum_name: &str, items: &[ImplItem]) -> TvBitmaskSetImpl {
    let mut insert_op = TvBitmaskOp::NoOp;
    let mut remove_op = TvBitmaskOp::NoOp;
    let mut contains_op = TvBitmaskOp::Corrupted("missing_contains".to_string());
    let mut len_uses_popcnt = false;

    for it in items {
        let ImplItem::Fn(m) = it else { continue };
        let mname = m.sig.ident.to_string();
        match mname.as_str() {
            "insert" => {
                insert_op = classify_bitmask_mut_method(&m.block.stmts);
            }
            "remove" => {
                remove_op = classify_bitmask_mut_method(&m.block.stmts);
            }
            "contains" => {
                contains_op = classify_bitmask_contains_method(&m.block.stmts);
            }
            "len" => {
                len_uses_popcnt = m.block.stmts.iter().any(|s| {
                    if let Stmt::Expr(e, _) = s {
                        expr_contains_method(e, "count_ones")
                    } else {
                        false
                    }
                });
            }
            _ => {}
        }
    }

    TvBitmaskSetImpl {
        enum_name: enum_name.to_string(),
        insert_op,
        remove_op,
        contains_op,
        len_uses_popcnt,
    }
}

fn is_self_zero(e: &Expr) -> bool {
    if let Expr::Field(ExprField { base, member, .. }) = unwrap_parens(e)
        && let Expr::Path(p) = unwrap_parens(base)
        && p.path.is_ident("self")
        && let Member::Unnamed(idx) = member
    {
        return idx.index == 0;
    }
    false
}

fn is_one_shl_tag(e: &Expr) -> bool {
    if let Expr::Binary(ExprBinary {
        left,
        op: BinOp::Shl(_),
        right,
        ..
    }) = unwrap_parens(e)
    {
        let lhs_one = matches!(
            unwrap_parens(left),
            Expr::Lit(ExprLit {
                lit: Lit::Int(i),
                ..
            }) if i.base10_parse::<u64>().ok() == Some(1)
        );
        let rhs_u8 = matches!(unwrap_parens(right), Expr::Cast(ExprCast { .. }));
        return lhs_one && rhs_u8;
    }
    false
}

fn is_ident(e: &Expr, name: &str) -> bool {
    matches!(unwrap_parens(e), Expr::Path(p) if p.path.is_ident(name))
}

fn classify_bitmask_mut_method(stmts: &[Stmt]) -> TvBitmaskOp {
    let mut mask_var: Option<String> = None;
    let mut op_found: Option<TvBitmaskOp> = None;

    for st in stmts {
        match st {
            Stmt::Local(loc) => {
                if let Pat::Ident(pi) = &loc.pat
                    && let Some(init) = &loc.init
                    && is_one_shl_tag(&init.expr)
                {
                    mask_var = Some(pi.ident.to_string());
                }
            }
            Stmt::Expr(e, _) => {
                match unwrap_parens(e) {
                    Expr::Binary(ExprBinary {
                        left, op, right, ..
                    }) if is_self_zero(left) => {
                        let rhs = unwrap_parens(right);
                        let is_mask = is_one_shl_tag(rhs)
                            || mask_var.as_deref().is_some_and(|mv| is_ident(rhs, mv));
                        let is_not_mask = matches!(
                            rhs,
                            Expr::Unary(ExprUnary {
                                op: UnOp::Not(_),
                                expr,
                                ..
                            }) if is_one_shl_tag(expr)
                                || mask_var.as_deref().is_some_and(|mv| is_ident(expr, mv))
                        );
                        op_found = Some(match op {
                            BinOp::BitOrAssign(_) if is_mask => TvBitmaskOp::BitOrMask,
                            BinOp::BitAndAssign(_) if is_not_mask => TvBitmaskOp::BitAndNotMask,
                            BinOp::BitXorAssign(_) if is_mask => TvBitmaskOp::BitXorMask,
                            _ => TvBitmaskOp::Corrupted(expr_to_compact_str(e)),
                        });
                    }
                    Expr::Assign(ExprAssign { left, right, .. }) if is_self_zero(left) => {
                        let rhs = unwrap_parens(right);
                        if is_self_zero(rhs) {
                            op_found = Some(TvBitmaskOp::NoOp);
                        } else if let Expr::Binary(ExprBinary {
                            left: bl,
                            op,
                            right: br,
                            ..
                        }) = rhs
                            && is_self_zero(bl)
                        {
                            let is_mask = is_one_shl_tag(br)
                                || mask_var.as_deref().is_some_and(|mv| is_ident(br, mv));
                            let is_not_mask = matches!(
                                unwrap_parens(br),
                                Expr::Unary(ExprUnary {
                                    op: UnOp::Not(_),
                                    expr,
                                    ..
                                }) if is_one_shl_tag(expr)
                                    || mask_var.as_deref().is_some_and(|mv| is_ident(expr, mv))
                            );
                            op_found = Some(match op {
                                BinOp::BitOr(_) if is_mask => TvBitmaskOp::BitOrMask,
                                BinOp::BitAnd(_) if is_not_mask => TvBitmaskOp::BitAndNotMask,
                                BinOp::BitXor(_) if is_mask => TvBitmaskOp::BitXorMask,
                                _ => TvBitmaskOp::Corrupted(expr_to_compact_str(e)),
                            });
                        } else {
                            op_found = Some(TvBitmaskOp::Corrupted(expr_to_compact_str(e)));
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }

    op_found.unwrap_or(TvBitmaskOp::NoOp)
}

fn classify_bitmask_contains_method(stmts: &[Stmt]) -> TvBitmaskOp {
    for st in stmts {
        let e = match st {
            Stmt::Expr(e, _) => e,
            _ => continue,
        };
        if let Expr::Binary(ExprBinary {
            left,
            op: BinOp::Ne(_),
            right,
            ..
        }) = unwrap_parens(e)
        {
            let rhs_zero = matches!(
                unwrap_parens(right),
                Expr::Lit(ExprLit {
                    lit: Lit::Int(i),
                    ..
                }) if i.base10_parse::<u64>().ok() == Some(0)
            );
            if rhs_zero
                && let Expr::Binary(ExprBinary {
                    left: bl,
                    op: BinOp::BitAnd(_),
                    right: br,
                    ..
                }) = unwrap_parens(left)
                && is_self_zero(bl)
                && is_one_shl_tag(br)
            {
                return TvBitmaskOp::BitTestMask;
            }
        }
    }
    TvBitmaskOp::Corrupted("unexpected_contains_expr".to_string())
}

fn expr_contains_method(e: &Expr, method: &str) -> bool {
    match unwrap_parens(e) {
        Expr::MethodCall(mc) => {
            mc.method == method || expr_contains_method(&mc.receiver, method)
        }
        Expr::Cast(c) => expr_contains_method(&c.expr, method),
        _ => false,
    }
}

fn extract_initial_state(
    stmts: &[Stmt],
    schema: &TvTypeSchema,
    out: &mut BTreeMap<String, TvExpr>,
) {
    let empty_locals = BTreeSet::new();
    for st in stmts {
        let e = match st {
            Stmt::Expr(e, _) => unwrap_parens(e),
            _ => continue,
        };
        if let Expr::Struct(ExprStruct { fields, .. }) = e {
            for fv in fields {
                if let Member::Named(id) = &fv.member {
                    let fname = id.to_string();
                    out.insert(
                        fname,
                        lift_rust_expr(&fv.expr, schema, &empty_locals),
                    );
                }
            }
        }
    }
}

fn extract_invariants_fn(
    stmts: &[Stmt],
    schema: &TvTypeSchema,
    out: &mut Vec<TvInvariantCheck>,
) {
    let empty_locals = BTreeSet::new();
    for st in stmts {
        let Stmt::Expr(Expr::If(ExprIf { cond, then_branch, .. }), _) = st else {
            continue;
        };
        // `if !(<inv_expr>) { return Err(("INV_...", "...")); }`
        if let Expr::Unary(ExprUnary {
            op: UnOp::Not(_),
            expr: inner,
            ..
        }) = unwrap_parens(cond)
            && let Some(inv_id) = extract_err_tuple_first_str(&then_branch.stmts)
        {
            out.push(TvInvariantCheck {
                id: inv_id,
                expr: lift_rust_expr(inner, schema, &empty_locals),
            });
        }
    }
}

fn extract_err_tuple_first_str(stmts: &[Stmt]) -> Option<String> {
    for st in stmts {
        if let Stmt::Expr(Expr::Return(ExprReturn { expr: Some(re), .. }), _) = st
            && let Expr::Call(ExprCall { func, args, .. }) = unwrap_parens(re)
            && is_ident(func, "Err")
            && let Some(first) = args.first()
            && let Expr::Tuple(tup) = unwrap_parens(first)
            && let Some(Expr::Lit(ExprLit {
                lit: Lit::Str(s), ..
            })) = tup.elems.first().map(unwrap_parens)
        {
            return Some(s.value());
        }
    }
    None
}

fn extract_quorum_meta_fn(
    stmts: &[Stmt],
    schema: &TvTypeSchema,
    out: &mut BTreeMap<String, (usize, bool, bool)>,
) {
    for st in stmts {
        let Stmt::Expr(Expr::Match(ExprMatch { arms, .. }), _) = st else {
            continue;
        };
        for arm in arms {
            if let Some((cp_label, _)) = parse_checkpoint_pat(&arm.pat, schema) {
                let mut branch_count = 0usize;
                let mut checks_bounds = false;
                let mut checks_dup_bit = false;
                if let Expr::Block(ExprBlock { block, .. }) = unwrap_parens(&arm.body) {
                    for bs in &block.stmts {
                        if let Stmt::Expr(Expr::If(ExprIf { cond, .. }), _) = bs {
                            if let Expr::Binary(ExprBinary {
                                op: BinOp::Ge(_),
                                right,
                                ..
                            }) = unwrap_parens(cond)
                                && let Expr::Lit(ExprLit {
                                    lit: Lit::Int(n), ..
                                }) = unwrap_parens(right)
                                && let Ok(v) = n.base10_parse::<usize>()
                            {
                                branch_count = v;
                                checks_bounds = true;
                            }
                            if let Expr::Binary(ExprBinary {
                                left,
                                op: BinOp::Ne(_),
                                right,
                                ..
                            }) = unwrap_parens(cond)
                                && matches!(
                                    unwrap_parens(right),
                                    Expr::Lit(ExprLit { lit: Lit::Int(z), .. }) if z.base10_parse::<u64>().ok() == Some(0)
                                )
                                && matches!(
                                    unwrap_parens(left),
                                    Expr::Binary(ExprBinary { op: BinOp::BitAnd(_), .. })
                                )
                            {
                                checks_dup_bit = true;
                            }
                        }
                    }
                }
                out.insert(cp_label, (branch_count, checks_bounds, checks_dup_bit));
            }
        }
    }
}

fn parse_checkpoint_pat(pat: &Pat, schema: &TvTypeSchema) -> Option<(String, Vec<String>)> {
    match pat {
        Pat::Struct(ps) => {
            let segs = path_segments(&ps.path);
            let variant = segs.last()?;
            let cp = schema.cp_variants.get(variant)?.clone();
            let mut vars = Vec::new();
            for fp in &ps.fields {
                if let Member::Named(id) = &fp.member {
                    let s = id.to_string();
                    if !s.starts_with("quorum_") {
                        vars.push(s);
                    }
                }
            }
            Some((cp, vars))
        }
        Pat::Path(pp) => {
            let segs = path_segments(&pp.path);
            let variant = segs.last()?;
            let cp = schema.cp_variants.get(variant)?.clone();
            Some((cp, Vec::new()))
        }
        Pat::TupleStruct(pts) => {
            let segs = path_segments(&pts.path);
            if segs.last().map(String::as_str) == Some("Some")
                && let Some(inner) = pts.elems.first()
            {
                return parse_checkpoint_pat(inner, schema);
            }
            None
        }
        _ => None,
    }
}

fn extract_step_into(
    stmts: &[Stmt],
    schema: &TvTypeSchema,
    quorum_meta: &BTreeMap<String, (usize, bool, bool)>,
    model: &mut TvExtractedModel,
) {
    for st in stmts {
        let Stmt::Expr(Expr::Match(ExprMatch { expr, arms, .. }), _) = st else {
            continue;
        };
        if !is_ident(expr, "input") {
            continue;
        }
        for arm in arms {
            match &arm.pat {
                Pat::Struct(ps) => {
                    let segs = path_segments(&ps.path);
                    let Some(vname) = segs.last() else { continue };
                    if vname == "ResumeBranch" {
                        extract_resume_branch_arm(&arm.body, schema, quorum_meta, model);
                    } else if let Some(flow_name) = schema.flow_variants.get(vname) {
                        let params: Vec<String> = ps
                            .fields
                            .iter()
                            .filter_map(|fp| match &fp.member {
                                Member::Named(id) => Some(id.to_string()),
                                _ => None,
                            })
                            .collect();
                        let flow_arm = extract_flow_arm(flow_name, params, &arm.body, schema);
                        model.flow_arms.push(flow_arm);
                    }
                }
                Pat::Path(pp) => {
                    let segs = path_segments(&pp.path);
                    let Some(vname) = segs.last() else { continue };
                    if let Some(flow_name) = schema.flow_variants.get(vname) {
                        let flow_arm = extract_flow_arm(flow_name, Vec::new(), &arm.body, schema);
                        model.flow_arms.push(flow_arm);
                    } else if let Some(intr_name) = schema.interrupt_variants.get(vname) {
                        extract_interrupt_arm(intr_name, &arm.body, schema, &mut model.interrupt_arms);
                    }
                }
                Pat::TupleStruct(pts) => {
                    let segs = path_segments(&pts.path);
                    let Some(vname) = segs.last() else { continue };
                    if vname == "Resume" {
                        extract_resume_arm(&arm.body, schema, &mut model.resume_arms);
                    }
                }
                _ => {}
            }
        }
    }
}

fn extract_flow_arm(
    flow_name: &str,
    params: Vec<String>,
    body: &Expr,
    schema: &TvTypeSchema,
) -> TvFlowArm {
    let mut requires_idle = false;
    let mut guards = Vec::new();
    let mut locals: BTreeSet<String> = params.iter().cloned().collect();
    let mut out_stmts = Vec::new();

    let raw_stmts: &[Stmt] = match unwrap_parens(body) {
        Expr::Block(ExprBlock { block, .. }) => &block.stmts,
        _ => &[],
    };

    for st in raw_stmts {
        if let Stmt::Expr(Expr::If(ExprIf {
            cond,
            then_branch,
            else_branch: None,
            ..
        }), _) = st
        {
            if is_return_err_block(&then_branch.stmts) {
                // Active frame check: `if self.active_frame.is_some() { return Err(...); }`
                if expr_contains_method(cond, "is_some") && is_self_active_frame_method(cond) {
                    requires_idle = true;
                    continue;
                }
                // Precondition guard: `if !(<cond>) { return Err(...); }`
                if let Expr::Unary(ExprUnary {
                    op: UnOp::Not(_),
                    expr: inner,
                    ..
                }) = unwrap_parens(cond)
                {
                    guards.push(lift_rust_expr(inner, schema, &locals));
                    continue;
                }
                // Non-negated early error guard `if cond { return Err(...); }` -> guard is `!cond`
                guards.push(TvExpr::Not(Box::new(lift_rust_expr(cond, schema, &locals))));
                continue;
            }
        }
        lift_rust_stmt(st, schema, &mut locals, &mut out_stmts);
    }

    TvFlowArm {
        flow_name: flow_name.to_string(),
        requires_idle,
        params,
        guards,
        stmts: out_stmts,
    }
}

fn is_self_active_frame_method(e: &Expr) -> bool {
    if let Expr::MethodCall(mc) = unwrap_parens(e)
        && let Expr::Field(ef) = unwrap_parens(&mc.receiver)
        && matches!(&ef.member, Member::Named(id) if id == "active_frame")
    {
        return true;
    }
    false
}

fn is_return_err_block(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| {
        matches!(
            s,
            Stmt::Expr(Expr::Return(ExprReturn { expr: Some(re), .. }), _)
                if matches!(unwrap_parens(re), Expr::Call(ExprCall { func, .. }) if is_ident(func, "Err"))
        )
    })
}

fn extract_resume_arm(body: &Expr, schema: &TvTypeSchema, out: &mut Vec<TvResumeArm>) {
    let raw_stmts: &[Stmt] = match unwrap_parens(body) {
        Expr::Block(ExprBlock { block, .. }) => &block.stmts,
        _ => return,
    };
    for st in raw_stmts {
        let Stmt::Expr(Expr::Match(ExprMatch { expr, arms, .. }), _) = st else {
            continue;
        };
        if !is_ident(expr, "frame") {
            continue;
        }
        for cp_arm in arms {
            let Some((cp_label, cap_vars)) = parse_checkpoint_pat(&cp_arm.pat, schema) else {
                continue;
            };
            let inner_stmts: &[Stmt] = match unwrap_parens(&cp_arm.body) {
                Expr::Block(ExprBlock { block, .. }) => &block.stmts,
                _ => continue,
            };
            for ist in inner_stmts {
                let Stmt::Expr(Expr::Match(ExprMatch {
                    expr: mexpr,
                    arms: oarms,
                    ..
                }), _) = ist
                else {
                    continue;
                };
                if !is_ident(mexpr, "outcome") {
                    continue;
                }
                for oarm in oarms {
                    let Some(okind) = parse_outcome_pat(&oarm.pat, schema) else {
                        continue;
                    };
                    let mut locals: BTreeSet<String> = cap_vars.iter().cloned().collect();
                    match &okind {
                        TvOutcomeKind::EffectOk {
                            bind_var: Some(b), ..
                        }
                        | TvOutcomeKind::StaleRead { bind_var: Some(b) } => {
                            locals.insert(b.clone());
                        }
                        TvOutcomeKind::Rejected {
                            code_var: Some(c), ..
                        } => {
                            locals.insert(c.clone());
                        }
                        _ => {}
                    }
                    let mut lifted = Vec::new();
                    lift_rust_expr_as_stmts(&oarm.body, schema, &mut locals, &mut lifted);
                    out.push(TvResumeArm {
                        checkpoint_label: cp_label.clone(),
                        captured_vars: cap_vars.clone(),
                        outcome: okind,
                        stmts: lifted,
                    });
                }
            }
        }
    }
}

fn extract_interrupt_arm(
    intr_name: &str,
    body: &Expr,
    schema: &TvTypeSchema,
    out: &mut Vec<TvResumeArm>,
) {
    let raw_stmts: &[Stmt] = match unwrap_parens(body) {
        Expr::Block(ExprBlock { block, .. }) => &block.stmts,
        _ => return,
    };
    for st in raw_stmts {
        let Stmt::Expr(Expr::Match(ExprMatch { arms, .. }), _) = st else {
            continue;
        };
        for arm in arms {
            let Some((cp_label, cap_vars)) = parse_checkpoint_pat(&arm.pat, schema) else {
                continue;
            };
            let mut locals: BTreeSet<String> = cap_vars.iter().cloned().collect();
            let mut lifted = Vec::new();
            lift_rust_expr_as_stmts(&arm.body, schema, &mut locals, &mut lifted);
            out.push(TvResumeArm {
                checkpoint_label: cp_label,
                captured_vars: cap_vars,
                outcome: TvOutcomeKind::Interrupt {
                    name: intr_name.to_string(),
                },
                stmts: lifted,
            });
        }
    }
}

fn extract_resume_branch_arm(
    body: &Expr,
    schema: &TvTypeSchema,
    quorum_meta: &BTreeMap<String, (usize, bool, bool)>,
    model: &mut TvExtractedModel,
) {
    let raw_stmts: &[Stmt] = match unwrap_parens(body) {
        Expr::Block(ExprBlock { block, .. }) => &block.stmts,
        _ => return,
    };
    for st in raw_stmts {
        let Stmt::Expr(Expr::Match(ExprMatch { expr, arms, .. }), _) = st else {
            continue;
        };
        if !is_ident(expr, "frame") {
            continue;
        }
        for cp_arm in arms {
            let Some((cp_label, cap_vars)) = parse_checkpoint_pat(&cp_arm.pat, schema) else {
                continue;
            };
            let inner_stmts: &[Stmt] = match unwrap_parens(&cp_arm.body) {
                Expr::Block(ExprBlock { block, .. }) => &block.stmts,
                _ => continue,
            };
            let mut required_k = 0u64;
            let mut branch_count = quorum_meta.get(&cp_label).map(|t| t.0).unwrap_or(0);
            let checks_bounds = quorum_meta.get(&cp_label).map(|t| t.1).unwrap_or(false);
            let checks_dup_bit = quorum_meta.get(&cp_label).map(|t| t.2).unwrap_or(false);
            let mut on_met_stmts = Vec::new();
            let mut on_amb_stmts = Vec::new();
            let mut on_fail_stmts = Vec::new();

            for ist in inner_stmts {
                // `let __pend_cnt = 3usize.saturating_sub(__done_cnt);`
                if let Stmt::Local(loc) = ist
                    && let Pat::Ident(pi) = &loc.pat
                    && pi.ident == "__pend_cnt"
                    && let Some(init) = &loc.init
                    && let Expr::MethodCall(mc) = unwrap_parens(&init.expr)
                    && let Expr::Lit(ExprLit {
                        lit: Lit::Int(n), ..
                    }) = unwrap_parens(&mc.receiver)
                    && let Ok(v) = n.base10_parse::<usize>()
                {
                    branch_count = v;
                }
                if let Stmt::Expr(Expr::If(ExprIf {
                    cond,
                    then_branch,
                    else_branch,
                    ..
                }), _) = ist
                {
                    // `if __ok_cnt >= K { <met> } else if __ok_cnt + __pend_cnt < K { if quorum_amb_mask != 0 { <amb> } else { <fail> } } else { ... }`
                    if let Expr::Binary(ExprBinary {
                        left,
                        op: BinOp::Ge(_),
                        right,
                        ..
                    }) = unwrap_parens(cond)
                        && is_ident(left, "__ok_cnt")
                        && let Expr::Lit(ExprLit {
                            lit: Lit::Int(k), ..
                        }) = unwrap_parens(right)
                        && let Ok(kv) = k.base10_parse::<u64>()
                    {
                        required_k = kv;
                        let mut loc_met: BTreeSet<String> = cap_vars.iter().cloned().collect();
                        for s in &then_branch.stmts {
                            lift_rust_stmt(s, schema, &mut loc_met, &mut on_met_stmts);
                        }
                        if let Some((_, eb)) = else_branch
                            && let Expr::If(ExprIf {
                                then_branch: fail_or_amb,
                                ..
                            }) = unwrap_parens(eb)
                        {
                            for fs in &fail_or_amb.stmts {
                                if let Stmt::Expr(Expr::If(ExprIf {
                                    then_branch: amb_b,
                                    else_branch: Some((_, fail_b)),
                                    ..
                                }), _) = fs
                                {
                                    let mut loc_amb: BTreeSet<String> =
                                        cap_vars.iter().cloned().collect();
                                    for s in &amb_b.stmts {
                                        lift_rust_stmt(s, schema, &mut loc_amb, &mut on_amb_stmts);
                                    }
                                    let mut loc_fail: BTreeSet<String> =
                                        cap_vars.iter().cloned().collect();
                                    lift_rust_expr_as_stmts(
                                        fail_b,
                                        schema,
                                        &mut loc_fail,
                                        &mut on_fail_stmts,
                                    );
                                }
                            }
                        }
                    }
                }
            }

            model.quorum_arms.push(TvQuorumArm {
                checkpoint_label: cp_label,
                captured_vars: cap_vars,
                required_k,
                branch_count,
                checks_bounds,
                checks_dup_bit,
                on_met_stmts,
                on_amb_stmts,
                on_fail_stmts,
            });
        }
    }
}

fn parse_outcome_pat(pat: &Pat, schema: &TvTypeSchema) -> Option<TvOutcomeKind> {
    match pat {
        Pat::Path(pp) => {
            let v = path_segments(&pp.path).pop()?;
            if v == "Rejected" {
                Some(TvOutcomeKind::Rejected {
                    effect_name: None,
                    code_var: None,
                })
            } else if v == "Ambiguous" {
                Some(TvOutcomeKind::Ambiguous)
            } else if v == "Cancel" {
                Some(TvOutcomeKind::Cancel)
            } else if let Some(ename) = schema.outcome_ok_variants.get(&v) {
                Some(TvOutcomeKind::EffectOk {
                    effect_name: ename.clone(),
                    bind_var: None,
                })
            } else {
                None
            }
        }
        Pat::TupleStruct(pts) => {
            let v = path_segments(&pts.path).pop()?;
            let bind_var = pts.elems.first().and_then(|p| match p {
                Pat::Ident(pi) if pi.ident != "_" => Some(pi.ident.to_string()),
                _ => None,
            });
            if v == "StaleRead" {
                Some(TvOutcomeKind::StaleRead { bind_var })
            } else if let Some(ename) = schema.outcome_ok_variants.get(&v) {
                Some(TvOutcomeKind::EffectOk {
                    effect_name: ename.clone(),
                    bind_var,
                })
            } else if let Some(ename) = schema.outcome_rej_variants.get(&v) {
                Some(TvOutcomeKind::Rejected {
                    effect_name: Some(ename.clone()),
                    code_var: bind_var,
                })
            } else {
                None
            }
        }
        _ => None,
    }
}

fn extract_inmemory_port(
    stmts: &[Stmt],
    schema: &TvTypeSchema,
    out: &mut Vec<TvEffectApply>,
) {
    fn walk_for_match(stmts: &[Stmt], schema: &TvTypeSchema, out: &mut Vec<TvEffectApply>) {
        for st in stmts {
            match st {
                Stmt::Expr(Expr::If(ExprIf { then_branch, .. }), _) => {
                    walk_for_match(&then_branch.stmts, schema, out);
                }
                Stmt::Expr(Expr::Match(ExprMatch { expr, arms, .. }), _)
                    if is_ident(expr, "effect")
                        || matches!(
                            unwrap_parens(expr),
                            Expr::Reference(ExprReference { expr: inner, .. }) if is_ident(inner, "effect")
                        ) =>
                {
                    for arm in arms {
                        let (eff_name, params) = match &arm.pat {
                            Pat::Struct(ps) => {
                                let Some(v) = path_segments(&ps.path).pop() else {
                                    continue;
                                };
                                let Some(en) = schema.effect_variants.get(&v) else {
                                    continue;
                                };
                                let params: Vec<String> = ps
                                    .fields
                                    .iter()
                                    .filter_map(|fp| match &fp.member {
                                        Member::Named(id) => Some(id.to_string()),
                                        _ => None,
                                    })
                                    .collect();
                                (en.clone(), params)
                            }
                            Pat::Path(pp) => {
                                let Some(v) = path_segments(&pp.path).pop() else {
                                    continue;
                                };
                                let Some(en) = schema.effect_variants.get(&v) else {
                                    continue;
                                };
                                (en.clone(), Vec::new())
                            }
                            _ => continue,
                        };
                        let mut locals: BTreeSet<String> = params.iter().cloned().collect();
                        let mut apply_on_ok = Vec::new();
                        lift_rust_expr_as_stmts(&arm.body, schema, &mut locals, &mut apply_on_ok);
                        if !apply_on_ok.is_empty() {
                            out.push(TvEffectApply {
                                effect_name: eff_name,
                                params,
                                apply_on_ok,
                                apply_on_ambiguous: Vec::new(),
                            });
                        }
                    }
                }
                _ => {}
            }
        }
    }
    walk_for_match(stmts, schema, out);
}

fn lift_rust_expr_as_stmts(
    expr: &Expr,
    schema: &TvTypeSchema,
    locals: &mut BTreeSet<String>,
    out: &mut Vec<TvStmt>,
) {
    match unwrap_parens(expr) {
        Expr::Block(ExprBlock { block, .. }) => {
            for s in &block.stmts {
                lift_rust_stmt(s, schema, locals, out);
            }
        }
        other => {
            lift_rust_stmt(&Stmt::Expr(other.clone(), None), schema, locals, out);
        }
    }
}

fn lift_rust_stmt(
    st: &Stmt,
    schema: &TvTypeSchema,
    locals: &mut BTreeSet<String>,
    out: &mut Vec<TvStmt>,
) {
    match st {
        Stmt::Local(loc) => {
            if let Pat::Ident(pi) = &loc.pat
                && let Some(init) = &loc.init
            {
                let name = pi.ident.to_string();
                if name.starts_with("__") || name == "finished" {
                    return;
                }
                let e = lift_rust_expr(&init.expr, schema, locals);
                locals.insert(name.clone());
                out.push(TvStmt::Let { name, expr: e });
            }
        }
        Stmt::Expr(e, _) => match unwrap_parens(e) {
            Expr::Assign(ExprAssign { left, right, .. }) => {
                // `self.state.<field> = <rhs>` or `state.<field> = <rhs>`
                if let Some(field) = extract_state_field_access(left, schema) {
                    let rhs = lift_rust_expr(right, schema, locals);
                    out.push(TvStmt::AssignField { field, expr: rhs });
                } else if is_self_active_frame(left) {
                    let frame = lift_rust_frame_option(right, schema, locals);
                    out.push(TvStmt::SetFrame { frame });
                } else if is_ident(left, "finished") {
                    out.push(TvStmt::SetFinished);
                }
            }
            Expr::MethodCall(mc) => {
                let mname = mc.method.to_string();
                if let Some(field) = extract_state_field_access(&mc.receiver, schema) {
                    if mname == "insert" && mc.args.len() == 1 {
                        let elem = lift_rust_expr(&mc.args[0], schema, locals);
                        out.push(TvStmt::SetInsert { field, elem });
                    } else if mname == "remove" && mc.args.len() == 1 {
                        let elem = lift_rust_expr(&mc.args[0], schema, locals);
                        out.push(TvStmt::SetRemove { field, elem });
                    } else if mname == "insert" && mc.args.len() == 2 {
                        let key = lift_rust_expr(&mc.args[0], schema, locals);
                        let val = lift_rust_expr(&mc.args[1], schema, locals);
                        out.push(TvStmt::MapInsert { field, key, val });
                    }
                }
            }
            Expr::Call(ExprCall { func, args, .. }) if is_ident(func, "emit") => {
                if let Some(arg0) = args.first()
                    && let Some((eff_name, eff_args)) = lift_rust_effect_ctor(arg0, schema, locals)
                {
                    out.push(TvStmt::EmitEffect {
                        effect_name: eff_name,
                        args: eff_args,
                    });
                }
            }
            Expr::If(ExprIf {
                cond,
                then_branch,
                else_branch,
                ..
            }) => {
                let c = lift_rust_expr(cond, schema, locals);
                let mut then_locals = locals.clone();
                let mut then_stmts = Vec::new();
                for s in &then_branch.stmts {
                    lift_rust_stmt(s, schema, &mut then_locals, &mut then_stmts);
                }
                let mut else_stmts = Vec::new();
                if let Some((_, eb)) = else_branch {
                    let mut else_locals = locals.clone();
                    lift_rust_expr_as_stmts(eb, schema, &mut else_locals, &mut else_stmts);
                }
                out.push(TvStmt::If {
                    cond: c,
                    then_stmts,
                    else_stmts,
                });
            }
            Expr::Return(ExprReturn { expr: Some(re), .. }) => {
                if let Expr::Call(ExprCall { func, .. }) = unwrap_parens(re)
                    && is_ident(func, "Err")
                {
                    out.push(TvStmt::Reject("return_err".to_string()));
                }
            }
            Expr::Block(ExprBlock { block, .. }) => {
                for s in &block.stmts {
                    lift_rust_stmt(s, schema, locals, out);
                }
            }
            _ => {}
        },
        _ => {}
    }
}

fn is_self_active_frame(e: &Expr) -> bool {
    if let Expr::Field(ef) = unwrap_parens(e)
        && let Expr::Path(p) = unwrap_parens(&ef.base)
        && p.path.is_ident("self")
        && let Member::Named(id) = &ef.member
    {
        return id == "active_frame";
    }
    false
}

fn extract_state_field_access(e: &Expr, schema: &TvTypeSchema) -> Option<String> {
    if let Expr::Field(ef) = unwrap_parens(e)
        && let Member::Named(id) = &ef.member
    {
        let fname = id.to_string();
        if !schema.fields.contains_key(&fname) {
            return None;
        }
        match unwrap_parens(&ef.base) {
            // `state.<field>`
            Expr::Path(p) if p.path.is_ident("state") => return Some(fname),
            // `self.state.<field>`
            Expr::Field(inner)
                if matches!(unwrap_parens(&inner.base), Expr::Path(p) if p.path.is_ident("self"))
                    && matches!(&inner.member, Member::Named(sid) if sid == "state") =>
            {
                return Some(fname);
            }
            _ => {}
        }
    }
    None
}

fn lift_rust_frame_option(
    e: &Expr,
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
) -> Option<TvFrameCtor> {
    match unwrap_parens(e) {
        Expr::Path(p) if p.path.is_ident("None") => None,
        Expr::Call(ExprCall { func, args, .. }) if is_ident(func, "Some") => {
            let inner = args.first().map(unwrap_parens)?;
            match inner {
                Expr::Struct(es) => {
                    let v = path_segments(&es.path).pop()?;
                    let cp = schema.cp_variants.get(&v)?.clone();
                    let mut fields = Vec::new();
                    let mut is_quorum = false;
                    for fv in &es.fields {
                        if let Member::Named(id) = &fv.member {
                            let nm = id.to_string();
                            if nm.starts_with("quorum_") {
                                is_quorum = true;
                            } else {
                                fields.push((nm, lift_rust_expr(&fv.expr, schema, locals)));
                            }
                        }
                    }
                    Some(TvFrameCtor {
                        checkpoint_label: cp,
                        fields,
                        is_quorum,
                    })
                }
                Expr::Path(pp) => {
                    let v = path_segments(&pp.path).pop()?;
                    let cp = schema.cp_variants.get(&v)?.clone();
                    Some(TvFrameCtor {
                        checkpoint_label: cp,
                        fields: Vec::new(),
                        is_quorum: false,
                    })
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn lift_rust_effect_ctor(
    e: &Expr,
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
) -> Option<(String, Vec<(String, TvExpr)>)> {
    match unwrap_parens(e) {
        Expr::Struct(es) => {
            let v = path_segments(&es.path).pop()?;
            let ename = schema.effect_variants.get(&v)?.clone();
            let mut args = Vec::new();
            for fv in &es.fields {
                if let Member::Named(id) = &fv.member {
                    args.push((id.to_string(), lift_rust_expr(&fv.expr, schema, locals)));
                }
            }
            Some((ename, args))
        }
        Expr::Path(pp) => {
            let v = path_segments(&pp.path).pop()?;
            let ename = schema.effect_variants.get(&v)?.clone();
            Some((ename, Vec::new()))
        }
        _ => None,
    }
}

fn lift_rust_expr(e: &Expr, schema: &TvTypeSchema, locals: &BTreeSet<String>) -> TvExpr {
    match unwrap_parens(e) {
        Expr::Reference(ExprReference { expr, .. }) => lift_rust_expr(expr, schema, locals),
        Expr::Cast(ExprCast { expr, .. }) => lift_rust_expr(expr, schema, locals),
        Expr::Lit(ExprLit { lit, .. }) => match lit {
            Lit::Bool(b) => TvExpr::BoolLit(b.value),
            Lit::Int(i) => TvExpr::IntLit(i.base10_parse::<u64>().unwrap_or(0)),
            Lit::Str(s) => TvExpr::StrLit(s.value()),
            _ => TvExpr::Unrecognized(expr_to_compact_str(e)),
        },
        Expr::Unary(ExprUnary {
            op: UnOp::Not(_),
            expr,
            ..
        }) => TvExpr::Not(Box::new(lift_rust_expr(expr, schema, locals))),
        Expr::Unary(ExprUnary {
            op: UnOp::Deref(_),
            expr,
            ..
        }) => lift_rust_expr(expr, schema, locals),
        Expr::Binary(ExprBinary {
            left, op, right, ..
        }) => {
            let b = match op {
                BinOp::Eq(_) => TvBinOp::Eq,
                BinOp::Ne(_) => TvBinOp::Ne,
                BinOp::Lt(_) => TvBinOp::Lt,
                BinOp::Le(_) => TvBinOp::Le,
                BinOp::Gt(_) => TvBinOp::Gt,
                BinOp::Ge(_) => TvBinOp::Ge,
                BinOp::And(_) => TvBinOp::And,
                BinOp::Or(_) => TvBinOp::Or,
                BinOp::Add(_) => TvBinOp::Add,
                BinOp::Sub(_) => TvBinOp::Sub,
                _ => return TvExpr::Unrecognized(expr_to_compact_str(e)),
            };
            TvExpr::BinOp {
                op: b,
                lhs: Box::new(lift_rust_expr(left, schema, locals)),
                rhs: Box::new(lift_rust_expr(right, schema, locals)),
            }
        }
        Expr::Field(ef) => {
            if let Some(sf) = extract_state_field_access(e, schema) {
                return TvExpr::StateField(sf);
            }
            if let Member::Named(id) = &ef.member {
                return TvExpr::FieldAccess {
                    base: Box::new(lift_rust_expr(&ef.base, schema, locals)),
                    field: id.to_string(),
                };
            }
            TvExpr::Unrecognized(expr_to_compact_str(e))
        }
        Expr::Path(ExprPath { path, .. }) => {
            let segs = path_segments(path);
            if segs.len() == 1 {
                let id = &segs[0];
                if id == "None" {
                    return TvExpr::NoneLit;
                }
                if locals.contains(id) {
                    return TvExpr::LocalVar(id.clone());
                }
                if schema.fields.contains_key(id) {
                    return TvExpr::StateField(id.clone());
                }
                return TvExpr::LocalVar(id.clone());
            }
            if segs.len() == 2 {
                if let Some((en, var)) = schema.resolve_enum_variant(Some(&segs[0]), &segs[1]) {
                    return TvExpr::EnumLit {
                        enum_name: en,
                        variant: var,
                    };
                }
            }
            TvExpr::Unrecognized(segs.join("::"))
        }
        Expr::Struct(es) => {
            let segs = path_segments(&es.path);
            let sname = segs.last().cloned().unwrap_or_default();
            if schema.structs.contains_key(&sname) {
                let mut fields = Vec::new();
                for fv in &es.fields {
                    if let Member::Named(id) = &fv.member {
                        fields.push((id.to_string(), lift_rust_expr(&fv.expr, schema, locals)));
                    }
                }
                return TvExpr::StructLit {
                    struct_name: sname,
                    fields,
                };
            }
            TvExpr::Unrecognized(expr_to_compact_str(e))
        }
        Expr::Call(ExprCall { func, args, .. }) => {
            if let Expr::Path(ep) = unwrap_parens(func) {
                let segs = path_segments(&ep.path);
                if segs.len() == 1 {
                    let f = &segs[0];
                    if f == "Some" && args.len() == 1 {
                        return TvExpr::SomeExpr(Box::new(lift_rust_expr(
                            &args[0], schema, locals,
                        )));
                    }
                    if let Some(canon_fn) = schema.fn_aliases.get(f) {
                        return TvExpr::FnCall {
                            name: canon_fn.clone(),
                            args: args
                                .iter()
                                .map(|a| lift_rust_expr(a, schema, locals))
                                .collect(),
                        };
                    }
                } else if segs.len() == 2 {
                    let ty = &segs[0];
                    let meth = &segs[1];
                    if ty == "String" && meth == "from" && args.len() == 1 {
                        return lift_rust_expr(&args[0], schema, locals);
                    }
                    if ty == "Secret" && meth == "new" && args.len() == 1 {
                        return TvExpr::SecretWrap(Box::new(lift_rust_expr(
                            &args[0], schema, locals,
                        )));
                    }
                    if ty == "BTreeMap" && meth == "new" {
                        return TvExpr::MapEmpty;
                    }
                    if let Some(ename) = ty.strip_suffix("Set")
                        && schema.enums.contains_key(ename)
                    {
                        if meth == "new" {
                            return TvExpr::SetEmpty {
                                enum_name: ename.to_string(),
                            };
                        }
                        if meth == "from_array" && args.len() == 1 {
                            if let Expr::Array(arr) = unwrap_parens(&args[0]) {
                                let elems = arr
                                    .elems
                                    .iter()
                                    .map(|x| lift_rust_expr(x, schema, locals))
                                    .collect();
                                return TvExpr::SetLit {
                                    enum_name: ename.to_string(),
                                    elems,
                                };
                            }
                        }
                    }
                }
            }
            TvExpr::Unrecognized(expr_to_compact_str(e))
        }
        Expr::MethodCall(ExprMethodCall {
            receiver,
            method,
            args,
            ..
        }) => {
            let m = method.to_string();
            match m.as_str() {
                "clone" | "to_string" | "into" | "expose_for_authorized_effect" => {
                    lift_rust_expr(receiver, schema, locals)
                }
                "saturating_add" if args.len() == 1 => TvExpr::BinOp {
                    op: TvBinOp::Add,
                    lhs: Box::new(lift_rust_expr(receiver, schema, locals)),
                    rhs: Box::new(lift_rust_expr(&args[0], schema, locals)),
                },
                "saturating_sub" if args.len() == 1 => TvExpr::BinOp {
                    op: TvBinOp::Sub,
                    lhs: Box::new(lift_rust_expr(receiver, schema, locals)),
                    rhs: Box::new(lift_rust_expr(&args[0], schema, locals)),
                },
                "contains" if args.len() == 1 => TvExpr::SetContains {
                    target: Box::new(lift_rust_expr(receiver, schema, locals)),
                    elem: Box::new(lift_rust_expr(&args[0], schema, locals)),
                },
                "contains_key" if args.len() == 1 => TvExpr::MapContainsKey {
                    target: Box::new(lift_rust_expr(receiver, schema, locals)),
                    key: Box::new(lift_rust_expr(&args[0], schema, locals)),
                },
                "get" if args.len() == 1 => TvExpr::MapGet {
                    target: Box::new(lift_rust_expr(receiver, schema, locals)),
                    key: Box::new(lift_rust_expr(&args[0], schema, locals)),
                },
                "len" if args.is_empty() => {
                    TvExpr::SetLen(Box::new(lift_rust_expr(receiver, schema, locals)))
                }
                "is_some" if args.is_empty() => {
                    TvExpr::OptionIsSome(Box::new(lift_rust_expr(receiver, schema, locals)))
                }
                "is_none" if args.is_empty() => {
                    TvExpr::OptionIsNone(Box::new(lift_rust_expr(receiver, schema, locals)))
                }
                "copied" | "cloned" if args.is_empty() => lift_rust_expr(receiver, schema, locals),
                "all" | "any" if args.len() == 1 => {
                    if let Expr::Closure(cl) = unwrap_parens(&args[0])
                        && cl.inputs.len() == 1
                        && let Some(var) = extract_rust_pat_ident(&cl.inputs[0])
                        && let Some(domain) = extract_rust_iter_domain(receiver, schema, locals)
                    {
                        let mut q_locals = locals.clone();
                        q_locals.insert(var.clone());
                        let body = lift_rust_expr(&cl.body, schema, &q_locals);
                        return TvExpr::Quantifier {
                            is_forall: m == "all",
                            var,
                            domain: Box::new(domain),
                            body: Box::new(body),
                        };
                    }
                    TvExpr::Unrecognized(format!(".{m}(...)"))
                }
                _ => TvExpr::Unrecognized(format!(".{m}(...)")),
            }
        }
        Expr::If(ExprIf {
            cond,
            then_branch,
            else_branch: Some((_, eb)),
            ..
        }) => {
            let te = then_branch
                .stmts
                .last()
                .and_then(|s| match s {
                    Stmt::Expr(ex, _) => Some(lift_rust_expr(ex, schema, locals)),
                    _ => None,
                })
                .unwrap_or_else(|| TvExpr::Unrecognized("empty_if_then".to_string()));
            let ee = match unwrap_parens(eb) {
                Expr::Block(b) => b
                    .block
                    .stmts
                    .last()
                    .and_then(|s| match s {
                        Stmt::Expr(ex, _) => Some(lift_rust_expr(ex, schema, locals)),
                        _ => None,
                    })
                    .unwrap_or_else(|| TvExpr::Unrecognized("empty_if_else".to_string())),
                other => lift_rust_expr(other, schema, locals),
            };
            TvExpr::IfExpr {
                cond: Box::new(lift_rust_expr(cond, schema, locals)),
                then_expr: Box::new(te),
                else_expr: Box::new(ee),
            }
        }
        Expr::Macro(ExprMacro { mac, .. }) => {
            TvExpr::Unrecognized(format!("macro!({:?})", path_segments(&mac.path)))
        }
        _ => TvExpr::Unrecognized(expr_to_compact_str(e)),
    }
}

fn extract_rust_pat_ident(pat: &Pat) -> Option<String> {
    match pat {
        Pat::Ident(pi) => Some(pi.ident.to_string()),
        Pat::Reference(pr) => extract_rust_pat_ident(&pr.pat),
        Pat::Type(pt) => extract_rust_pat_ident(&pt.pat),
        _ => None,
    }
}

fn extract_rust_iter_domain(
    expr: &Expr,
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
) -> Option<TvExpr> {
    match unwrap_parens(expr) {
        Expr::MethodCall(mc) => {
            let m = mc.method.to_string();
            match m.as_str() {
                "copied" | "cloned" => extract_rust_iter_domain(&mc.receiver, schema, locals),
                "keys" | "iter" => {
                    if let Expr::Array(arr) = unwrap_parens(&mc.receiver) {
                        if let Some(first) = arr.elems.first()
                            && let TvExpr::EnumLit { enum_name, .. } =
                                lift_rust_expr(first, schema, locals)
                        {
                            return Some(TvExpr::EnumAll(enum_name));
                        }
                        return None;
                    }
                    Some(lift_rust_expr(&mc.receiver, schema, locals))
                }
                "filter" if mc.args.len() == 1 => {
                    // `[E::V1, ...].iter().copied().filter(|__k| dom.contains(__k))`
                    if let Expr::Closure(cl) = unwrap_parens(&mc.args[0])
                        && let Expr::MethodCall(inner_mc) = unwrap_parens(&cl.body)
                        && inner_mc.method == "contains"
                    {
                        return Some(lift_rust_expr(&inner_mc.receiver, schema, locals));
                    }
                    None
                }
                _ => None,
            }
        }
        _ => None,
    }
}
