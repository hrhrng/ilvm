use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    BinOp, Diagnostic, EffectDecl, EffectKind, Expr, Module, Span, StateField, Stmt, TypeExpr,
    UnaryOp,
};

#[derive(Debug, Clone)]
pub struct TypeEnv {
    pub enums: BTreeMap<String, Vec<String>>,
    /// Unique variant name -> enum type name (only when unambiguous).
    pub unique_variants: BTreeMap<String, String>,
    pub fields: BTreeMap<String, StateField>,
    pub effects: BTreeMap<String, EffectDecl>,
}

pub fn validate_module(module: &Module) -> Result<TypeEnv, Vec<Diagnostic>> {
    let mut errors = Vec::new();
    let mut enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut variant_owners: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for td in &module.types {
        if td.variants.is_empty() {
            errors.push(Diagnostic::new(
                Some(td.span),
                "E_EMPTY_ENUM",
                format!("enum '{}' must declare at least one variant", td.name),
            ));
        }
        if enums.contains_key(&td.name) {
            errors.push(Diagnostic::new(
                Some(td.span),
                "E_DUP_TYPE",
                format!("duplicate type '{}'", td.name),
            ));
            continue;
        }
        let mut seen_v = BTreeSet::new();
        for v in &td.variants {
            if !seen_v.insert(v.clone()) {
                errors.push(Diagnostic::new(
                    Some(td.span),
                    "E_DUP_VARIANT",
                    format!("duplicate variant '{}' in enum '{}'", v, td.name),
                ));
            }
            variant_owners
                .entry(v.clone())
                .or_default()
                .push(td.name.clone());
        }
        enums.insert(td.name.clone(), td.variants.clone());
    }

    let mut unique_variants = BTreeMap::new();
    for (v, owners) in variant_owners {
        if owners.len() == 1 {
            unique_variants.insert(v, owners[0].clone());
        }
    }

    let mut fields: BTreeMap<String, StateField> = BTreeMap::new();
    for field in &module.state.fields {
        check_type_exists(&field.ty, &enums, field.span, &mut errors);
        if field.monotonic && field.ty != TypeExpr::U64 {
            errors.push(Diagnostic::new(
                Some(field.span),
                "E_MONOTONIC_TYPE",
                format!(
                    "monotonic field '{}' must have type 'u64', found '{}'",
                    field.name, field.ty
                ),
            ));
        }
        if fields.contains_key(&field.name) {
            errors.push(Diagnostic::new(
                Some(field.span),
                "E_DUP_FIELD",
                format!("duplicate state field '{}'", field.name),
            ));
        } else {
            fields.insert(field.name.clone(), field.clone());
        }
    }

    let mut effects: BTreeMap<String, EffectDecl> = BTreeMap::new();
    for eff in &module.effects {
        for p in &eff.params {
            check_type_exists(&p.ty, &enums, p.span, &mut errors);
        }
        check_type_exists(&eff.ret, &enums, eff.span, &mut errors);
        if effects.contains_key(&eff.name) {
            errors.push(Diagnostic::new(
                Some(eff.span),
                "E_DUP_EFFECT",
                format!("duplicate effect '{}'", eff.name),
            ));
        } else {
            effects.insert(eff.name.clone(), eff.clone());
        }
    }

    let env = TypeEnv {
        enums,
        unique_variants,
        fields,
        effects,
    };

    // Validate state field initializers
    let empty_locals: BTreeMap<String, TypeExpr> = BTreeMap::new();
    for field in &module.state.fields {
        match infer_expr(&field.init, &env, &empty_locals, Some(&field.ty), field.span) {
            Ok(inferred) => {
                if inferred != field.ty {
                    errors.push(Diagnostic::new(
                        Some(field.span),
                        "E_INIT_TYPE",
                        format!(
                            "field '{}' expects '{}', got '{}'",
                            field.name, field.ty, inferred
                        ),
                    ));
                }
            }
            Err(d) => errors.push(d),
        }
    }

    // Validate effect apply blocks
    for eff in &module.effects {
        let mut locals = BTreeMap::new();
        for p in &eff.params {
            locals.insert(p.name.clone(), p.ty.clone());
        }
        let mut labels = BTreeSet::new();
        validate_stmts(
            &eff.apply,
            &env,
            &mut locals,
            &mut labels,
            false,
            &mut errors,
        );
    }

    // Validate invariants
    let mut inv_ids = BTreeSet::new();
    for inv in &module.invariants {
        if !inv_ids.insert(inv.id.clone()) {
            errors.push(Diagnostic::new(
                Some(inv.span),
                "E_DUP_INVARIANT",
                format!("duplicate invariant '{}'", inv.id),
            ));
        }
        match infer_expr(&inv.expr, &env, &empty_locals, Some(&TypeExpr::Bool), inv.span) {
            Ok(TypeExpr::Bool) => {}
            Ok(ty) => errors.push(Diagnostic::new(
                Some(inv.span),
                "E_INV_TYPE",
                format!("invariant '{}' must evaluate to bool, found '{}'", inv.id, ty),
            )),
            Err(d) => errors.push(d),
        }
    }

    // Validate flows
    let mut flow_names = BTreeSet::new();
    let mut global_labels = BTreeSet::new();
    for flow in &module.flows {
        if !flow_names.insert(flow.name.clone()) {
            errors.push(Diagnostic::new(
                Some(flow.span),
                "E_DUP_FLOW",
                format!("duplicate flow '{}'", flow.name),
            ));
        }
        let mut locals = BTreeMap::new();
        for p in &flow.params {
            check_type_exists(&p.ty, &env.enums, p.span, &mut errors);
            locals.insert(p.name.clone(), p.ty.clone());
        }
        if let Some(req) = &flow.requires {
            match infer_expr(req, &env, &locals, Some(&TypeExpr::Bool), flow.span) {
                Ok(TypeExpr::Bool) => {}
                Ok(ty) => errors.push(Diagnostic::new(
                    Some(flow.span),
                    "E_REQ_TYPE",
                    format!(
                        "flow '{}' requires clause must evaluate to bool, found '{}'",
                        flow.name, ty
                    ),
                )),
                Err(d) => errors.push(d),
            }
        }
        validate_stmts(
            &flow.body,
            &env,
            &mut locals,
            &mut global_labels,
            true,
            &mut errors,
        );
    }

    if errors.is_empty() {
        Ok(env)
    } else {
        Err(errors)
    }
}

fn check_type_exists(
    ty: &TypeExpr,
    enums: &BTreeMap<String, Vec<String>>,
    span: Span,
    errors: &mut Vec<Diagnostic>,
) {
    match ty {
        TypeExpr::Bool | TypeExpr::U64 | TypeExpr::String | TypeExpr::Unit => {}
        TypeExpr::Set(inner) | TypeExpr::Option(inner) => {
            check_type_exists(inner, enums, span, errors);
        }
        TypeExpr::Named(name) => {
            if !enums.contains_key(name) {
                errors.push(Diagnostic::new(
                    Some(span),
                    "E_UNKNOWN_TYPE",
                    format!("unknown type '{name}'"),
                ));
            }
        }
    }
}

fn validate_stmts(
    stmts: &[Stmt],
    env: &TypeEnv,
    locals: &mut BTreeMap<String, TypeExpr>,
    labels: &mut BTreeSet<String>,
    allow_perform: bool,
    errors: &mut Vec<Diagnostic>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, expr, span } => {
                match infer_expr(expr, env, locals, None, *span) {
                    Ok(ty) => {
                        locals.insert(name.clone(), ty);
                    }
                    Err(d) => errors.push(d),
                }
            }
            Stmt::Assign { field, expr, span } => {
                let Some(sf) = env.fields.get(field) else {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_UNKNOWN_FIELD",
                        format!("unknown state field '{field}'"),
                    ));
                    continue;
                };
                // Static CALM monotonicity check
                if sf.monotonic && is_obviously_decreasing(field, expr) {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_MONOTONIC_DECREASE",
                        format!(
                            "monotonic field '{field}' cannot be decremented or reset (violates CALM monotonicity)"
                        ),
                    ));
                }
                match infer_expr(expr, env, locals, Some(&sf.ty), *span) {
                    Ok(ty) if ty == sf.ty => {}
                    Ok(ty) => errors.push(Diagnostic::new(
                        Some(*span),
                        "E_ASSIGN_TYPE",
                        format!("field '{field}' expects '{}', got '{}'", sf.ty, ty),
                    )),
                    Err(d) => errors.push(d),
                }
            }
            Stmt::SetInsert { field, expr, span } | Stmt::SetRemove { field, expr, span } => {
                let Some(sf) = env.fields.get(field) else {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_UNKNOWN_FIELD",
                        format!("unknown state field '{field}'"),
                    ));
                    continue;
                };
                match &sf.ty {
                    TypeExpr::Set(elem_ty) => {
                        match infer_expr(expr, env, locals, Some(elem_ty), *span) {
                            Ok(ty) if &ty == elem_ty.as_ref() => {}
                            Ok(ty) => errors.push(Diagnostic::new(
                                Some(*span),
                                "E_SET_ELEM_TYPE",
                                format!("set field '{field}' expects element '{}', got '{}'", elem_ty, ty),
                            )),
                            Err(d) => errors.push(d),
                        }
                    }
                    other => errors.push(Diagnostic::new(
                        Some(*span),
                        "E_NOT_A_SET",
                        format!("field '{field}' has type '{other}', not set<T>"),
                    )),
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => {
                match infer_expr(cond, env, locals, Some(&TypeExpr::Bool), *span) {
                    Ok(TypeExpr::Bool) => {}
                    Ok(ty) => errors.push(Diagnostic::new(
                        Some(*span),
                        "E_COND_TYPE",
                        format!("if condition must be bool, got '{ty}'"),
                    )),
                    Err(d) => errors.push(d),
                }
                let mut then_locals = locals.clone();
                validate_stmts(then_body, env, &mut then_locals, labels, allow_perform, errors);
                let mut else_locals = locals.clone();
                validate_stmts(else_body, env, &mut else_locals, labels, allow_perform, errors);
            }
            Stmt::Perform {
                label,
                bind,
                effect,
                args,
                handlers,
                span,
            } => {
                if !allow_perform {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_PERFORM_IN_APPLY",
                        "'perform' is not allowed inside an effect apply model block",
                    ));
                    continue;
                }
                if !labels.insert(label.clone()) {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_DUP_LABEL",
                        format!(
                            "duplicate checkpoint label '@{label}' (checkpoint names must be unique for durable persistence & upgrades)"
                        ),
                    ));
                }
                let Some(eff) = env.effects.get(effect) else {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_UNDECLARED_EFFECT",
                        format!(
                            "effect '{effect}' is not declared in 'effects {{ ... }}' whitelist"
                        ),
                    ));
                    continue;
                };
                if args.len() != eff.params.len() {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_EFFECT_ARITY",
                        format!(
                            "effect '{}' expects {} argument(s), got {}",
                            eff.name,
                            eff.params.len(),
                            args.len()
                        ),
                    ));
                } else {
                    for (arg, param) in args.iter().zip(eff.params.iter()) {
                        match infer_expr(arg, env, locals, Some(&param.ty), *span) {
                            Ok(ty) if ty == param.ty => {}
                            Ok(ty) => errors.push(Diagnostic::new(
                                Some(*span),
                                "E_EFFECT_ARG_TYPE",
                                format!(
                                    "effect '{}' param '{}' expects '{}', got '{}'",
                                    eff.name, param.name, param.ty, ty
                                ),
                            )),
                            Err(d) => errors.push(d),
                        }
                    }
                }

                // Fail-Closed check: mutating effects MUST explicitly handle Ambiguous AND Rejected
                let covers_rejected = handlers.iter().any(|h| h.pattern.covers_rejected());
                let covers_ambiguous = handlers.iter().any(|h| h.pattern.covers_ambiguous());
                if eff.kind == EffectKind::Mutating && !covers_ambiguous {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_MISSING_AMBIGUOUS_HANDLER",
                        format!(
                            "mutating effect '{}' at '@{}' must explicitly handle 'Ambiguous' outcome (fail-closed policy)",
                            eff.name, label
                        ),
                    ));
                }
                if !covers_rejected {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_MISSING_REJECTED_HANDLER",
                        format!(
                            "effect '{}' at '@{}' must handle 'Rejected' outcome (or '_')",
                            eff.name, label
                        ),
                    ));
                }

                for arm in handlers {
                    let mut arm_locals = locals.clone();
                    validate_stmts(
                        &arm.body,
                        env,
                        &mut arm_locals,
                        labels,
                        allow_perform,
                        errors,
                    );
                }

                if let Some(bname) = bind {
                    locals.insert(bname.clone(), eff.ret.clone());
                }
            }
            Stmt::Return { value, span } => {
                if let crate::ast::ReturnValue::OkExpr(e) = value
                    && let Err(d) = infer_expr(e, env, locals, None, *span)
                {
                    errors.push(d);
                }
            }
        }
    }
}

fn is_obviously_decreasing(field: &str, expr: &Expr) -> bool {
    match expr {
        Expr::U64(0) => true,
        Expr::Binary {
            op: BinOp::Sub,
            left,
            ..
        } => matches!(left.as_ref(), Expr::Ident(id) if id == field),
        _ => false,
    }
}

pub fn infer_expr(
    expr: &Expr,
    env: &TypeEnv,
    locals: &BTreeMap<String, TypeExpr>,
    expected: Option<&TypeExpr>,
    span: Span,
) -> Result<TypeExpr, Diagnostic> {
    match expr {
        Expr::Bool(_) => Ok(TypeExpr::Bool),
        Expr::U64(_) => Ok(TypeExpr::U64),
        Expr::Str(_) => Ok(TypeExpr::String),
        Expr::Unit => Ok(TypeExpr::Unit),
        Expr::None => {
            if let Some(TypeExpr::Option(inner)) = expected {
                Ok(TypeExpr::Option(inner.clone()))
            } else {
                Err(Diagnostic::new(
                    Some(span),
                    "E_TYPE_INFER",
                    "cannot infer type for 'None' without an expected option<T> context",
                ))
            }
        }
        Expr::Some(inner) => {
            let exp_inner = match expected {
                Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            let ty = infer_expr(inner, env, locals, exp_inner, span)?;
            Ok(TypeExpr::Option(Box::new(ty)))
        }
        Expr::SetLit(elems) => {
            if elems.is_empty() {
                if let Some(TypeExpr::Set(inner)) = expected {
                    return Ok(TypeExpr::Set(inner.clone()));
                }
                return Err(Diagnostic::new(
                    Some(span),
                    "E_TYPE_INFER",
                    "cannot infer type for empty set literal '{}' without expected set<T>",
                ));
            }
            let exp_elem = match expected {
                Some(TypeExpr::Set(t)) => Some(t.as_ref()),
                _ => None,
            };
            let first = infer_expr(&elems[0], env, locals, exp_elem, span)?;
            for e in &elems[1..] {
                let ty = infer_expr(e, env, locals, Some(&first), span)?;
                if ty != first {
                    return Err(Diagnostic::new(
                        Some(span),
                        "E_SET_LIT_MISMATCH",
                        format!("mismatched types in set literal: '{first}' vs '{ty}'"),
                    ));
                }
            }
            Ok(TypeExpr::Set(Box::new(first)))
        }
        Expr::Ident(name) => {
            if let Some(ty) = locals.get(name) {
                return Ok(ty.clone());
            }
            if let Some(sf) = env.fields.get(name) {
                return Ok(sf.ty.clone());
            }
            if let Some(TypeExpr::Named(ename)) = expected
                && let Some(variants) = env.enums.get(ename)
                && variants.iter().any(|v| v == name)
            {
                return Ok(TypeExpr::Named(ename.clone()));
            }
            if let Some(ename) = env.unique_variants.get(name) {
                return Ok(TypeExpr::Named(ename.clone()));
            }
            Err(Diagnostic::new(
                Some(span),
                "E_UNKNOWN_IDENT",
                format!("unknown identifier '{name}'"),
            ))
        }
        Expr::EnumVariant { enum_name, variant } => {
            let Some(variants) = env.enums.get(enum_name) else {
                return Err(Diagnostic::new(
                    Some(span),
                    "E_UNKNOWN_TYPE",
                    format!("unknown enum '{enum_name}'"),
                ));
            };
            if !variants.iter().any(|v| v == variant) {
                return Err(Diagnostic::new(
                    Some(span),
                    "E_UNKNOWN_VARIANT",
                    format!("enum '{enum_name}' has no variant '{variant}'"),
                ));
            }
            Ok(TypeExpr::Named(enum_name.clone()))
        }
        Expr::Unary {
            op: UnaryOp::Not,
            expr,
        } => {
            let ty = infer_expr(expr, env, locals, Some(&TypeExpr::Bool), span)?;
            if ty != TypeExpr::Bool {
                return Err(Diagnostic::new(
                    Some(span),
                    "E_UNARY_TYPE",
                    format!("'!' expects bool, got '{ty}'"),
                ));
            }
            Ok(TypeExpr::Bool)
        }
        Expr::Binary { op, left, right } => match op {
            BinOp::And | BinOp::Or | BinOp::Implies => {
                let lt = infer_expr(left, env, locals, Some(&TypeExpr::Bool), span)?;
                let rt = infer_expr(right, env, locals, Some(&TypeExpr::Bool), span)?;
                if lt != TypeExpr::Bool || rt != TypeExpr::Bool {
                    return Err(Diagnostic::new(
                        Some(span),
                        "E_BINOP_TYPE",
                        format!("logical operator expects bool operands, got '{lt}' and '{rt}'"),
                    ));
                }
                Ok(TypeExpr::Bool)
            }
            BinOp::Add | BinOp::Sub => {
                let lt = infer_expr(left, env, locals, Some(&TypeExpr::U64), span)?;
                let rt = infer_expr(right, env, locals, Some(&TypeExpr::U64), span)?;
                if lt != TypeExpr::U64 || rt != TypeExpr::U64 {
                    return Err(Diagnostic::new(
                        Some(span),
                        "E_BINOP_TYPE",
                        format!("arithmetic operator expects u64 operands, got '{lt}' and '{rt}'"),
                    ));
                }
                Ok(TypeExpr::U64)
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let lt = infer_expr(left, env, locals, Some(&TypeExpr::U64), span)?;
                let rt = infer_expr(right, env, locals, Some(&TypeExpr::U64), span)?;
                if lt != TypeExpr::U64 || rt != TypeExpr::U64 {
                    return Err(Diagnostic::new(
                        Some(span),
                        "E_BINOP_TYPE",
                        format!("ordering comparison expects u64 operands, got '{lt}' and '{rt}'"),
                    ));
                }
                Ok(TypeExpr::Bool)
            }
            BinOp::Eq | BinOp::Ne => {
                let lt = infer_expr(left, env, locals, None, span)?;
                let rt = infer_expr(right, env, locals, Some(&lt), span)?;
                if lt != rt {
                    return Err(Diagnostic::new(
                        Some(span),
                        "E_BINOP_TYPE",
                        format!("equality comparison type mismatch: '{lt}' vs '{rt}'"),
                    ));
                }
                Ok(TypeExpr::Bool)
            }
        },
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            let recv_ty = infer_expr(receiver, env, locals, None, span)?;
            match (recv_ty, method.as_str()) {
                (TypeExpr::Set(_), "len") => {
                    if !args.is_empty() {
                        return Err(Diagnostic::new(
                            Some(span),
                            "E_METHOD_ARITY",
                            "'.len()' takes 0 arguments",
                        ));
                    }
                    Ok(TypeExpr::U64)
                }
                (TypeExpr::Set(elem_ty), "contains") => {
                    if args.len() != 1 {
                        return Err(Diagnostic::new(
                            Some(span),
                            "E_METHOD_ARITY",
                            "'.contains(x)' takes 1 argument",
                        ));
                    }
                    let arg_ty = infer_expr(&args[0], env, locals, Some(&elem_ty), span)?;
                    if arg_ty != *elem_ty {
                        return Err(Diagnostic::new(
                            Some(span),
                            "E_METHOD_ARG_TYPE",
                            format!("'.contains()' expects '{}', got '{}'", elem_ty, arg_ty),
                        ));
                    }
                    Ok(TypeExpr::Bool)
                }
                (ty, other) => Err(Diagnostic::new(
                    Some(span),
                    "E_UNKNOWN_METHOD",
                    format!("type '{ty}' has no method '.{other}()'"),
                )),
            }
        }
    }
}
