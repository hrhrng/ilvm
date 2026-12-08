use std::collections::{BTreeMap, BTreeSet};

use oxc_ast::ast::{BinaryOperator, CallExpression, ClassElement, Expression, Statement};
use rustpython_parser::ast::{self as py, Expr as PyExpr, Stmt as PyStmt};
use syn::spanned::Spanned;
use syn::{Block, Expr, ImplItem, Item, Pat, Stmt};

use super::ir_render::*;
use super::py_extract::*;
use super::rust_extract::*;
use super::ts_extract::*;
use super::util::*;
use super::{
    AbsCond, ExtractedField, ExtractedFieldDomain, ExtractedInvariant, InvariantOrigin,
};

// ---------------------------------------------------------------------------
// Sound Relational Assertion Mining (`assert!` / `debug_assert!` / `assert`)
// ---------------------------------------------------------------------------

pub(super) fn cond_has_external_param(cond: &AbsCond) -> bool {
    match cond {
        AbsCond::ExternalParam { .. } => true,
        AbsCond::Not(inner) => cond_has_external_param(inner),
        AbsCond::And(l, r) | AbsCond::Or(l, r) => {
            cond_has_external_param(l) || cond_has_external_param(r)
        }
        _ => false,
    }
}

pub(super) fn is_relational_safety_shape(cond: &AbsCond) -> bool {
    match cond {
        AbsCond::Or(_, _) | AbsCond::FieldCmp { .. } => true,
        AbsCond::Not(inner) => matches!(inner.as_ref(), AbsCond::And(_, _) | AbsCond::FieldCmp { .. }),
        _ => false,
    }
}

pub(super) fn eval_abs_cond_on_init(cond: &AbsCond, fields: &[ExtractedField]) -> Option<bool> {
    match cond {
        AbsCond::FieldBool {
            ilvm_field,
            expected,
        } => {
            let fld = fields.iter().find(|f| f.ilvm_name == *ilvm_field)?;
            let init_bool = match fld.init_expr.as_str() {
                "true" => true,
                "false" => false,
                _ => return None,
            };
            Some(init_bool == *expected)
        }
        AbsCond::FieldEnumEq {
            ilvm_field,
            variant,
        } => {
            let fld = fields.iter().find(|f| f.ilvm_name == *ilvm_field)?;
            Some(fld.init_expr == *variant)
        }
        AbsCond::FieldEnumNe {
            ilvm_field,
            variant,
        } => {
            let fld = fields.iter().find(|f| f.ilvm_name == *ilvm_field)?;
            Some(fld.init_expr != *variant)
        }
        AbsCond::FieldCmp { left, right, eq } => {
            let fl = fields.iter().find(|f| f.ilvm_name == *left)?;
            let fr = fields.iter().find(|f| f.ilvm_name == *right)?;
            Some((fl.init_expr == fr.init_expr) == *eq)
        }
        AbsCond::Not(inner) => Some(!eval_abs_cond_on_init(inner, fields)?),
        AbsCond::And(l, r) => {
            Some(eval_abs_cond_on_init(l, fields)? && eval_abs_cond_on_init(r, fields)?)
        }
        AbsCond::Or(l, r) => {
            Some(eval_abs_cond_on_init(l, fields)? || eval_abs_cond_on_init(r, fields)?)
        }
        AbsCond::ExternalParam { .. } => None,
    }
}

pub(super) fn render_invariant_cond(cond: &AbsCond) -> String {
    match cond {
        // Render `!a || b` cleanly as `a => b`
        AbsCond::Or(l, r) => match l.as_ref() {
            AbsCond::Not(lhs) => format!("{} => {}", render_cond(lhs), render_cond(r)),
            AbsCond::FieldBool {
                ilvm_field,
                expected: false,
            } => format!("{ilvm_field} => {}", render_cond(r)),
            _ => render_cond(cond),
        },
        _ => render_cond(cond),
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn push_mined_assertion_cond(
    cond: &AbsCond,
    line: usize,
    in_inv_method: bool,
    fields: &[ExtractedField],
    seq: &mut usize,
    used_ids: &mut BTreeSet<String>,
    seen_exprs: &mut BTreeSet<String>,
    out: &mut Vec<ExtractedInvariant>,
) {
    if in_inv_method
        && let AbsCond::And(l, r) = cond
    {
        push_mined_assertion_cond(l, line, true, fields, seq, used_ids, seen_exprs, out);
        push_mined_assertion_cond(r, line, true, fields, seq, used_ids, seen_exprs, out);
        return;
    }

    if cond_has_external_param(cond) {
        return;
    }
    let mut ref_fields = BTreeSet::new();
    collect_referenced_fields_cond(cond, &mut ref_fields);
    if !in_inv_method && (ref_fields.len() < 2 || !is_relational_safety_shape(cond)) {
        return;
    }
    if ref_fields.is_empty() {
        return;
    }
    // Soundness guard: only auto-promote assertions that actually hold in `Init`
    // (rejects method preconditions like `assert!(self.open && !self.closed)`).
    if eval_abs_cond_on_init(cond, fields) != Some(true) {
        return;
    }

    let expr_str = render_invariant_cond(cond);
    if !seen_exprs.insert(expr_str.clone()) {
        return;
    }
    let mut id = format!("INV_ASSERT_{}", *seq);
    *seq += 1;
    let base = id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base}_{suffix}");
        suffix += 1;
    }
    out.push(ExtractedInvariant {
        id,
        description: format!("Auto-extracted assertion invariant (line {line})"),
        expr: expr_str,
        origin: InvariantOrigin::CodeAssertion,
        line: Some(line),
    });
}

pub(super) fn collect_rust_impl_spans_and_asserts(
    items: &[Item],
    target_type: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    spans_out: &mut Vec<(usize, usize)>,
    asserts_out: &mut Vec<(AbsCond, usize, bool)>,
) {
    for item in items {
        match item {
            Item::Impl(imp) => {
                let self_ty = compact_rust_type(&imp.self_ty);
                let base_self = self_ty
                    .split('<')
                    .next()
                    .unwrap_or(&self_ty)
                    .rsplit("::")
                    .next()
                    .unwrap_or(&self_ty)
                    .trim();
                if base_self != target_type {
                    continue;
                }
                let start = imp.span().start().line;
                let end = imp.span().end().line.max(start);
                spans_out.push((start, end));
                for assoc in &imp.items {
                    let ImplItem::Fn(method) = assoc else {
                        continue;
                    };
                    let mname = method.sig.ident.to_string();
                    let in_inv_method = mname.to_ascii_lowercase().contains("invariant");
                    let mut guard_aliases = BTreeSet::new();
                    collect_rust_asserts_block(
                        &method.block,
                        field_map,
                        wrapper_fields,
                        &mut guard_aliases,
                        in_inv_method,
                        asserts_out,
                    );
                }
            }
            Item::Mod(m) => {
                if let Some((_, sub)) = &m.content {
                    collect_rust_impl_spans_and_asserts(
                        sub,
                        target_type,
                        field_map,
                        wrapper_fields,
                        spans_out,
                        asserts_out,
                    );
                }
            }
            _ => {}
        }
    }
}

pub(super) fn extract_rust_pure_cond(
    expr: &Expr,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    guard_aliases: &BTreeSet<String>,
) -> Option<AbsCond> {
    // Handle field-vs-field comparisons (`self.a == self.b`, `self.a != self.b`)
    if let Expr::Binary(eb) = expr
        && matches!(eb.op, syn::BinOp::Eq(_) | syn::BinOp::Ne(_))
        && let Some(lf) = rust_field_access(&eb.left, wrapper_fields, guard_aliases)
        && let Some(rf) = rust_field_access(&eb.right, wrapper_fields, guard_aliases)
        && lf != rf
        && let (Some(fl), Some(fr)) = (field_map.get(&lf), field_map.get(&rf))
    {
        return Some(AbsCond::FieldCmp {
            left: fl.ilvm_name.clone(),
            right: fr.ilvm_name.clone(),
            eq: matches!(eb.op, syn::BinOp::Eq(_)),
        });
    }
    let mut binder = ExtCondBinder::new();
    let cond = extract_rust_cond(expr, field_map, wrapper_fields, guard_aliases, &mut binder)?;
    if cond_has_external_param(&cond) {
        None
    } else {
        Some(cond)
    }
}

pub(super) fn extract_rust_macro_assert(
    mac: &syn::Macro,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    guard_aliases: &BTreeSet<String>,
) -> Option<(AbsCond, usize)> {
    let mname = mac.path.segments.last()?.ident.to_string();
    let line = mac.path.span().start().line;
    let args: syn::punctuated::Punctuated<Expr, syn::Token![,]> =
        mac.parse_body_with(syn::punctuated::Punctuated::parse_terminated).ok()?;
    match mname.as_str() {
        "assert" | "debug_assert" => {
            let arg0 = args.first()?;
            let cond = extract_rust_pure_cond(arg0, field_map, wrapper_fields, guard_aliases)?;
            Some((cond, line))
        }
        "assert_eq" | "debug_assert_eq" | "assert_ne" | "debug_assert_ne" => {
            let is_eq = mname.ends_with("_eq");
            let mut iter = args.iter();
            let lhs = iter.next()?;
            let rhs = iter.next()?;
            if let (Some(lf), Some(rf)) = (
                rust_field_access(lhs, wrapper_fields, guard_aliases),
                rust_field_access(rhs, wrapper_fields, guard_aliases),
            ) && lf != rf
                && let (Some(fl), Some(fr)) = (field_map.get(&lf), field_map.get(&rf))
            {
                return Some((
                    AbsCond::FieldCmp {
                        left: fl.ilvm_name.clone(),
                        right: fr.ilvm_name.clone(),
                        eq: is_eq,
                    },
                    line,
                ));
            }
            if let Some(lf) = rust_field_access(lhs, wrapper_fields, guard_aliases)
                && let Some(fld) = field_map.get(&lf)
                && let Some(val) = rust_rhs_for_field(rhs, fld)
            {
                let cond = match &fld.domain {
                    ExtractedFieldDomain::Enum { .. } => {
                        if is_eq {
                            AbsCond::FieldEnumEq {
                                ilvm_field: fld.ilvm_name.clone(),
                                variant: val,
                            }
                        } else {
                            AbsCond::FieldEnumNe {
                                ilvm_field: fld.ilvm_name.clone(),
                                variant: val,
                            }
                        }
                    }
                    _ => AbsCond::FieldBool {
                        ilvm_field: fld.ilvm_name.clone(),
                        expected: if is_eq { val == "true" } else { val != "true" },
                    },
                };
                return Some((cond, line));
            }
            None
        }
        _ => None,
    }
}

pub(super) fn collect_rust_asserts_block(
    block: &Block,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    guard_aliases: &mut BTreeSet<String>,
    in_inv_method: bool,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Local(local) => {
                if let Some(init) = &local.init
                    && let Pat::Ident(pi) = &local.pat
                    && rust_expr_locks_wrapper(&init.expr, wrapper_fields)
                {
                    guard_aliases.insert(pi.ident.to_string());
                }
            }
            Stmt::Macro(sm) => {
                if let Some((cond, line)) =
                    extract_rust_macro_assert(&sm.mac, field_map, wrapper_fields, guard_aliases)
                {
                    out.push((cond, line, in_inv_method));
                }
            }
            Stmt::Expr(expr, _) => {
                collect_rust_asserts_expr(
                    expr,
                    field_map,
                    wrapper_fields,
                    guard_aliases,
                    in_inv_method,
                    out,
                );
            }
            _ => {}
        }
    }
}

pub(super) fn collect_rust_asserts_expr(
    expr: &Expr,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    guard_aliases: &mut BTreeSet<String>,
    in_inv_method: bool,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    match expr {
        Expr::Macro(em) => {
            if let Some((cond, line)) =
                extract_rust_macro_assert(&em.mac, field_map, wrapper_fields, guard_aliases)
            {
                out.push((cond, line, in_inv_method));
            }
        }
        Expr::If(eif) => {
            let pure_assert_then = !eif.then_branch.stmts.is_empty()
                && eif.then_branch.stmts.iter().all(|s| {
                    matches!(
                        s,
                        Stmt::Macro(sm)
                            if sm.mac.path.segments.last().is_some_and(|seg| matches!(
                                seg.ident.to_string().as_str(),
                                "assert"
                                    | "debug_assert"
                                    | "assert_eq"
                                    | "debug_assert_eq"
                                    | "assert_ne"
                                    | "debug_assert_ne"
                            ))
                    )
                });
            if eif.else_branch.is_none()
                && pure_assert_then
                && let Some(guard_cond) =
                    extract_rust_pure_cond(&eif.cond, field_map, wrapper_fields, guard_aliases)
            {
                let mut inner_asserts = Vec::new();
                collect_rust_asserts_block(
                    &eif.then_branch,
                    field_map,
                    wrapper_fields,
                    guard_aliases,
                    true,
                    &mut inner_asserts,
                );
                for (b_cond, line, _) in inner_asserts {
                    let imp = AbsCond::Or(
                        Box::new(AbsCond::Not(Box::new(guard_cond.clone()))),
                        Box::new(b_cond),
                    );
                    out.push((imp, line, in_inv_method));
                }
            } else {
                collect_rust_asserts_block(
                    &eif.then_branch,
                    field_map,
                    wrapper_fields,
                    guard_aliases,
                    in_inv_method,
                    out,
                );
                if let Some((_, else_expr)) = &eif.else_branch {
                    collect_rust_asserts_expr(
                        else_expr,
                        field_map,
                        wrapper_fields,
                        guard_aliases,
                        in_inv_method,
                        out,
                    );
                }
            }
        }
        Expr::Block(eb) => {
            collect_rust_asserts_block(
                &eb.block,
                field_map,
                wrapper_fields,
                guard_aliases,
                in_inv_method,
                out,
            );
        }
        _ => {}
    }
}

pub(super) fn collect_ts_class_asserts(
    cls: &oxc_ast::ast::Class<'_>,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    for elem in &cls.body.body {
        let ClassElement::MethodDefinition(md) = elem else {
            continue;
        };
        let Some(mname) = ts_prop_key_name(&md.key) else {
            continue;
        };
        let Some(body) = &md.value.body else {
            continue;
        };
        let in_inv_method = mname.to_ascii_lowercase().contains("invariant");
        collect_ts_asserts_stmts(&body.statements, src, field_map, in_inv_method, out);
    }
}

pub(super) fn extract_ts_pure_cond(
    expr: &Expression<'_>,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
) -> Option<AbsCond> {
    if let Expression::BinaryExpression(bin) = expr
        && matches!(
            bin.operator,
            BinaryOperator::Equality
                | BinaryOperator::StrictEquality
                | BinaryOperator::Inequality
                | BinaryOperator::StrictInequality
        )
        && let (Some(lf), Some(rf)) = (ts_expr_this_prop(&bin.left), ts_expr_this_prop(&bin.right))
        && lf != rf
        && let (Some(fl), Some(fr)) = (field_map.get(&lf), field_map.get(&rf))
    {
        let is_eq = matches!(
            bin.operator,
            BinaryOperator::Equality | BinaryOperator::StrictEquality
        );
        return Some(AbsCond::FieldCmp {
            left: fl.ilvm_name.clone(),
            right: fr.ilvm_name.clone(),
            eq: is_eq,
        });
    }
    let mut binder = ExtCondBinder::new();
    let cond = extract_ts_cond(expr, src, field_map, &mut binder)?;
    if cond_has_external_param(&cond) {
        None
    } else {
        Some(cond)
    }
}

pub(super) fn extract_ts_assert_call(
    call: &CallExpression<'_>,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
) -> Option<(AbsCond, usize)> {
    let is_assert = match &call.callee {
        Expression::Identifier(id) => matches!(id.name.as_str(), "assert" | "invariant"),
        Expression::StaticMemberExpression(mem) => {
            matches!(mem.property.name.as_str(), "assert" | "ok")
                && matches!(&mem.object, Expression::Identifier(id) if matches!(id.name.as_str(), "console" | "assert"))
        }
        _ => false,
    };
    if !is_assert {
        return None;
    }
    let first_arg = call.arguments.first()?.as_expression()?;
    let cond = extract_ts_pure_cond(first_arg, src, field_map)?;
    Some((cond, byte_offset_to_line(src, call.span.start as usize)))
}

pub(super) fn collect_ts_asserts_stmts(
    stmts: &[Statement<'_>],
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    in_inv_method: bool,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    for st in stmts {
        match st {
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = &es.expression
                    && let Some((cond, line)) = extract_ts_assert_call(call, src, field_map)
                {
                    out.push((cond, line, in_inv_method));
                }
            }
            Statement::BlockStatement(blk) => {
                collect_ts_asserts_stmts(&blk.body, src, field_map, in_inv_method, out);
            }
            Statement::IfStatement(ifs) => {
                let pure_assert_then = match &ifs.consequent {
                    Statement::ExpressionStatement(es) => matches!(
                        &es.expression,
                        Expression::CallExpression(call)
                            if extract_ts_assert_call(call, src, field_map).is_some()
                    ),
                    Statement::BlockStatement(blk) => {
                        !blk.body.is_empty()
                            && blk.body.iter().all(|s| {
                                matches!(
                                    s,
                                    Statement::ExpressionStatement(es)
                                        if matches!(
                                            &es.expression,
                                            Expression::CallExpression(call)
                                                if extract_ts_assert_call(call, src, field_map).is_some()
                                        )
                                )
                            })
                    }
                    _ => false,
                };
                if ifs.alternate.is_none()
                    && pure_assert_then
                    && let Some(guard_cond) = extract_ts_pure_cond(&ifs.test, src, field_map)
                {
                    let mut inner = Vec::new();
                    collect_ts_asserts_stmts(
                        std::slice::from_ref(&ifs.consequent),
                        src,
                        field_map,
                        true,
                        &mut inner,
                    );
                    for (b_cond, line, _) in inner {
                        let imp = AbsCond::Or(
                            Box::new(AbsCond::Not(Box::new(guard_cond.clone()))),
                            Box::new(b_cond),
                        );
                        out.push((imp, line, in_inv_method));
                    }
                } else {
                    collect_ts_asserts_stmts(
                        std::slice::from_ref(&ifs.consequent),
                        src,
                        field_map,
                        in_inv_method,
                        out,
                    );
                    if let Some(alt) = &ifs.alternate {
                        collect_ts_asserts_stmts(
                            std::slice::from_ref(alt),
                            src,
                            field_map,
                            in_inv_method,
                            out,
                        );
                    }
                }
            }
            _ => {}
        }
    }
}

pub(super) fn collect_py_class_asserts(
    cls: &py::StmtClassDef,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    for item in &cls.body {
        let (mname, body) = match item {
            PyStmt::FunctionDef(f) => (f.name.as_str(), &f.body),
            PyStmt::AsyncFunctionDef(f) => (f.name.as_str(), &f.body),
            _ => continue,
        };
        let in_inv_method = mname.to_ascii_lowercase().contains("invariant");
        collect_py_asserts_stmts(body, src, field_map, in_inv_method, out);
    }
}

pub(super) fn extract_py_pure_cond(
    expr: &PyExpr,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
) -> Option<AbsCond> {
    if let PyExpr::Compare(cmp) = expr
        && cmp.ops.len() == 1
        && cmp.comparators.len() == 1
        && matches!(cmp.ops[0], py::CmpOp::Eq | py::CmpOp::NotEq)
        && let (Some(lf), Some(rf)) = (py_expr_self_attr(&cmp.left), py_expr_self_attr(&cmp.comparators[0]))
        && lf != rf
        && let (Some(fl), Some(fr)) = (field_map.get(&lf), field_map.get(&rf))
    {
        return Some(AbsCond::FieldCmp {
            left: fl.ilvm_name.clone(),
            right: fr.ilvm_name.clone(),
            eq: matches!(cmp.ops[0], py::CmpOp::Eq),
        });
    }
    let mut binder = ExtCondBinder::new();
    let cond = extract_py_cond(expr, src, field_map, &mut binder)?;
    if cond_has_external_param(&cond) {
        None
    } else {
        Some(cond)
    }
}

pub(super) fn collect_py_asserts_stmts(
    stmts: &[PyStmt],
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    in_inv_method: bool,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    for st in stmts {
        match st {
            PyStmt::Assert(sa) => {
                if let Some(cond) = extract_py_pure_cond(&sa.test, src, field_map) {
                    out.push((
                        cond,
                        byte_offset_to_line(src, sa.range.start().to_usize()),
                        in_inv_method,
                    ));
                }
            }
            PyStmt::If(pif) => {
                let pure_assert_then = !pif.body.is_empty()
                    && pif.body.iter().all(|s| matches!(s, PyStmt::Assert(_)));
                if pif.orelse.is_empty()
                    && pure_assert_then
                    && let Some(guard_cond) = extract_py_pure_cond(&pif.test, src, field_map)
                {
                    let mut inner = Vec::new();
                    collect_py_asserts_stmts(&pif.body, src, field_map, true, &mut inner);
                    for (b_cond, line, _) in inner {
                        let imp = AbsCond::Or(
                            Box::new(AbsCond::Not(Box::new(guard_cond.clone()))),
                            Box::new(b_cond),
                        );
                        out.push((imp, line, in_inv_method));
                    }
                } else {
                    collect_py_asserts_stmts(&pif.body, src, field_map, in_inv_method, out);
                    collect_py_asserts_stmts(&pif.orelse, src, field_map, in_inv_method, out);
                }
            }
            _ => {}
        }
    }
}


