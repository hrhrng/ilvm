//! Independent TypeScript AST Translation-Validation extractor backed by `oxc_parser`.
//!
//! Parses the ACTUAL emitted `.ts` file (`initialState`, `checkInvariants`, `tryStep`,
//! `InMemoryPort.execute`) directly from the OXC syntax tree — zero peeking at `IrModule`
//! transition bodies.

use std::collections::{BTreeMap, BTreeSet};

use ilvm_core::ast::TypeExpr;
use ilvm_core::tv::{
    TvBinOp, TvEffectApply, TvExpr, TvExtractedModel, TvFlowArm, TvFrameCtor, TvInvariantCheck,
    TvLanguage, TvOutcomeKind, TvQuorumArm, TvResumeArm, TvStmt, TvTypeSchema,
};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, AssignmentTarget, BinaryOperator, BindingPattern,
    ClassElement, Declaration, Expression, LogicalOperator, ObjectPropertyKind, PropertyKey,
    Statement, UnaryOperator,
};
use oxc_parser::Parser;
use oxc_span::SourceType;

pub fn extract_ts_tv(
    source_label: &str,
    src: &str,
    schema: &TvTypeSchema,
) -> Result<TvExtractedModel, String> {
    let alloc = Allocator::default();
    let parsed = Parser::new(&alloc, src, SourceType::ts()).parse();
    if !parsed.diagnostics.is_empty() {
        return Err(format!("oxc TS parse error: {}", parsed.diagnostics[0]));
    }

    let mut model = TvExtractedModel {
        language: TvLanguage::TypeScript,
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

    for stmt in &parsed.program.body {
        match stmt {
            Statement::ExportDeclaration(ex) => visit_ts_decl(&ex.declaration, schema, &mut model),
            Statement::FunctionDeclaration(f) => visit_ts_fn(f, schema, &mut model),
            Statement::ClassDeclaration(c) => visit_ts_class(c, schema, &mut model),
            _ => {}
        }
    }

    Ok(model)
}

fn visit_ts_decl(decl: &Declaration<'_>, schema: &TvTypeSchema, model: &mut TvExtractedModel) {
    match decl {
        Declaration::FunctionDeclaration(f) => visit_ts_fn(f, schema, model),
        Declaration::ClassDeclaration(c) => visit_ts_class(c, schema, model),
        _ => {}
    }
}

fn visit_ts_fn(
    f: &oxc_ast::ast::Function<'_>,
    schema: &TvTypeSchema,
    model: &mut TvExtractedModel,
) {
    let Some(id) = &f.id else { return };
    let Some(body) = &f.body else { return };
    match id.name.as_str() {
        "initialState" => extract_ts_initial(&body.statements, schema, &mut model.initial_fields),
        "checkInvariants" => extract_ts_invariants(&body.statements, schema, &mut model.invariants),
        "tryStep" => extract_ts_try_step(&body.statements, schema, model),
        _ => {}
    }
}

fn visit_ts_class(
    c: &oxc_ast::ast::Class<'_>,
    schema: &TvTypeSchema,
    model: &mut TvExtractedModel,
) {
    if c.id.as_ref().map(|i| i.name.as_str()) != Some("InMemoryPort") {
        return;
    }
    for el in &c.body.body {
        if let ClassElement::MethodDefinition(md) = el
            && prop_key_name(&md.key).as_deref() == Some("execute")
            && let Some(body) = &md.value.body
        {
            extract_ts_port_execute(&body.statements, schema, &mut model.effect_applies);
        }
    }
}

fn prop_key_name(pk: &PropertyKey<'_>) -> Option<String> {
    match pk {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn unwrap_ts<'a>(mut e: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match e {
            Expression::ParenthesizedExpression(p) => e = &p.expression,
            Expression::TSAsExpression(t) => e = &t.expression,
            Expression::TSTypeAssertion(t) => e = &t.expression,
            Expression::TSNonNullExpression(t) => e = &t.expression,
            _ => return e,
        }
    }
}

fn ts_str_lit(e: &Expression<'_>) -> Option<String> {
    if let Expression::StringLiteral(s) = unwrap_ts(e) {
        s.value.as_str().map(str::to_string)
    } else {
        None
    }
}

fn ts_num_lit(e: &Expression<'_>) -> Option<u64> {
    if let Expression::NumericLiteral(n) = unwrap_ts(e) {
        Some(n.value as u64)
    } else {
        None
    }
}

fn extract_ts_initial(
    stmts: &[Statement<'_>],
    schema: &TvTypeSchema,
    out: &mut BTreeMap<String, TvExpr>,
) {
    let empty_locals = BTreeSet::new();
    for st in stmts {
        if let Statement::ReturnStatement(ret) = st
            && let Some(arg) = &ret.argument
            && let Expression::ObjectExpression(obj) = unwrap_ts(arg)
        {
            for p in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(op) = p
                    && let Some(k) = prop_key_name(&op.key)
                {
                    let hint = schema.fields.get(&k);
                    out.insert(
                        k,
                        lift_ts_expr(&op.value, schema, &empty_locals, hint),
                    );
                }
            }
        }
    }
}

fn extract_ts_invariants(
    stmts: &[Statement<'_>],
    schema: &TvTypeSchema,
    out: &mut Vec<TvInvariantCheck>,
) {
    let empty_locals = BTreeSet::new();
    for st in stmts {
        if let Statement::IfStatement(ifs) = st
            && let Expression::UnaryExpression(u) = unwrap_ts(&ifs.test)
            && matches!(u.operator, UnaryOperator::LogicalNot)
            && let Some(id) = extract_ts_return_obj_str(&ifs.consequent, "id")
        {
            out.push(TvInvariantCheck {
                id,
                expr: lift_ts_expr(&u.argument, schema, &empty_locals, Some(&TypeExpr::Bool)),
            });
        }
    }
}

fn extract_ts_return_obj_str(stmt: &Statement<'_>, key: &str) -> Option<String> {
    match stmt {
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument
                && let Expression::ObjectExpression(obj) = unwrap_ts(arg)
            {
                for p in &obj.properties {
                    if let ObjectPropertyKind::ObjectProperty(op) = p
                        && prop_key_name(&op.key).as_deref() == Some(key)
                    {
                        return ts_str_lit(&op.value);
                    }
                }
            }
            None
        }
        Statement::BlockStatement(b) => b
            .body
            .iter()
            .find_map(|s| extract_ts_return_obj_str(s, key)),
        _ => None,
    }
}

fn is_ts_return_ok_false(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument
                && let Expression::ObjectExpression(obj) = unwrap_ts(arg)
            {
                return obj.properties.iter().any(|p| {
                    matches!(
                        p,
                        ObjectPropertyKind::ObjectProperty(op)
                            if prop_key_name(&op.key).as_deref() == Some("ok")
                                && matches!(unwrap_ts(&op.value), Expression::BooleanLiteral(b) if !b.value)
                    )
                });
            }
            false
        }
        Statement::BlockStatement(b) => b.body.iter().any(is_ts_return_ok_false),
        _ => false,
    }
}

fn extract_ts_try_step(
    stmts: &[Statement<'_>],
    schema: &TvTypeSchema,
    model: &mut TvExtractedModel,
) {
    for st in stmts {
        let Statement::SwitchStatement(sw) = st else {
            continue;
        };
        for case in &sw.cases {
            let Some(test) = &case.test else { continue };
            let Some(kind) = ts_str_lit(test) else { continue };
            let body_stmts = unwrap_case_stmts(&case.consequent);
            if kind == "Resume" {
                extract_ts_resume(body_stmts, schema, &mut model.resume_arms);
            } else if kind == "ResumeBranch" {
                extract_ts_resume_branch(body_stmts, schema, &mut model.quorum_arms);
            } else if let Some(flow_name) = schema.flow_variants.get(&kind) {
                model
                    .flow_arms
                    .push(extract_ts_flow_arm(flow_name, body_stmts, schema));
            } else if let Some(intr_name) = schema.interrupt_variants.get(&kind) {
                extract_ts_interrupt(intr_name, body_stmts, schema, &mut model.interrupt_arms);
            }
        }
    }
}

fn unwrap_case_stmts<'a>(consequent: &'a [Statement<'a>]) -> &'a [Statement<'a>] {
    if consequent.len() == 1
        && let Statement::BlockStatement(b) = &consequent[0]
    {
        return &b.body;
    }
    consequent
}

fn extract_ts_flow_arm(
    flow_name: &str,
    stmts: &[Statement<'_>],
    schema: &TvTypeSchema,
) -> TvFlowArm {
    let mut requires_idle = false;
    let mut params = Vec::new();
    let mut locals = BTreeSet::new();
    let mut guards = Vec::new();
    let mut lifted = Vec::new();

    for st in stmts {
        match st {
            Statement::IfStatement(ifs) if ifs.alternate.is_none() && is_ts_return_ok_false(&ifs.consequent) => {
                // `if (activeFrame !== null) return { ok: false, ... }`
                if is_ts_active_frame_not_null(&ifs.test) {
                    requires_idle = true;
                    continue;
                }
                if let Expression::UnaryExpression(u) = unwrap_ts(&ifs.test)
                    && matches!(u.operator, UnaryOperator::LogicalNot)
                {
                    guards.push(lift_ts_expr(
                        &u.argument,
                        schema,
                        &locals,
                        Some(&TypeExpr::Bool),
                    ));
                    continue;
                }
                guards.push(TvExpr::Not(Box::new(lift_ts_expr(
                    &ifs.test,
                    schema,
                    &locals,
                    Some(&TypeExpr::Bool),
                ))));
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let BindingPattern::BindingIdentifier(bi) = &d.id
                        && let Some(init) = &d.init
                    {
                        let vname = bi.name.to_string();
                        // `const target = input.target;` -> flow param binding!
                        if let Expression::StaticMemberExpression(sm) = unwrap_ts(init)
                            && matches!(unwrap_ts(&sm.object), Expression::Identifier(id) if id.name == "input")
                        {
                            params.push(vname.clone());
                            locals.insert(vname);
                            continue;
                        }
                        let e = lift_ts_expr(init, schema, &locals, None);
                        locals.insert(vname.clone());
                        lifted.push(TvStmt::Let {
                            name: vname,
                            expr: e,
                        });
                    }
                }
            }
            _ => lift_ts_stmt(st, schema, &mut locals, &mut lifted),
        }
    }

    TvFlowArm {
        flow_name: flow_name.to_string(),
        requires_idle,
        params,
        guards,
        stmts: lifted,
    }
}

fn is_ts_active_frame_not_null(e: &Expression<'_>) -> bool {
    if let Expression::BinaryExpression(b) = unwrap_ts(e)
        && matches!(
            b.operator,
            BinaryOperator::StrictInequality | BinaryOperator::Inequality
        )
        && matches!(unwrap_ts(&b.left), Expression::Identifier(id) if id.name == "activeFrame")
        && matches!(unwrap_ts(&b.right), Expression::NullLiteral(_))
    {
        return true;
    }
    false
}

fn extract_ts_resume(
    stmts: &[Statement<'_>],
    schema: &TvTypeSchema,
    out: &mut Vec<TvResumeArm>,
) {
    for st in stmts {
        let Statement::SwitchStatement(sw) = st else {
            continue;
        };
        for cp_case in &sw.cases {
            let Some(test) = &cp_case.test else { continue };
            let Some(step_str) = ts_str_lit(test) else {
                continue;
            };
            let Some(cp_label) = schema.cp_variants.get(&step_str).cloned() else {
                continue;
            };
            let inner = unwrap_case_stmts(&cp_case.consequent);
            let mut cap_vars = Vec::new();
            for ist in inner {
                if let Statement::VariableDeclaration(vd) = ist {
                    for d in &vd.declarations {
                        if let BindingPattern::BindingIdentifier(bi) = &d.id
                            && let Some(init) = &d.init
                            && let Expression::StaticMemberExpression(sm) = unwrap_ts(init)
                            && matches!(unwrap_ts(&sm.object), Expression::Identifier(id) if id.name == "frame")
                        {
                            cap_vars.push(bi.name.to_string());
                        }
                    }
                } else if let Statement::SwitchStatement(osw) = ist {
                    for ocase in &osw.cases {
                        let Some(otest) = &ocase.test else { continue };
                        let Some(okind_str) = ts_str_lit(otest) else {
                            continue;
                        };
                        let oinner = unwrap_case_stmts(&ocase.consequent);
                        let mut locals: BTreeSet<String> = cap_vars.iter().cloned().collect();
                        let mut bind_var: Option<String> = None;
                        let mut code_var: Option<String> = None;
                        let mut lifted = Vec::new();

                        for ost in oinner {
                            if let Statement::VariableDeclaration(vd) = ost {
                                let mut consumed_outcome_bind = false;
                                for d in &vd.declarations {
                                    if let BindingPattern::BindingIdentifier(bi) = &d.id
                                        && let Some(init) = &d.init
                                        && let Expression::StaticMemberExpression(sm) =
                                            unwrap_ts(init)
                                        && is_ts_input_outcome(&sm.object)
                                    {
                                        let prop = sm.property.name.as_str();
                                        let bn = bi.name.to_string();
                                        if prop == "value" {
                                            bind_var = Some(bn.clone());
                                            locals.insert(bn);
                                            consumed_outcome_bind = true;
                                        } else if prop == "code" {
                                            code_var = Some(bn.clone());
                                            locals.insert(bn);
                                            consumed_outcome_bind = true;
                                        }
                                    }
                                }
                                if consumed_outcome_bind {
                                    continue;
                                }
                            }
                            lift_ts_stmt(ost, schema, &mut locals, &mut lifted);
                        }

                        let outcome = if okind_str == "Rejected" {
                            TvOutcomeKind::Rejected {
                                effect_name: None,
                                code_var,
                            }
                        } else if okind_str == "Ambiguous" {
                            TvOutcomeKind::Ambiguous
                        } else if okind_str == "Cancel" {
                            TvOutcomeKind::Cancel
                        } else if okind_str == "StaleRead" {
                            TvOutcomeKind::StaleRead { bind_var }
                        } else if let Some(en) = schema.outcome_ok_variants.get(&okind_str) {
                            TvOutcomeKind::EffectOk {
                                effect_name: en.clone(),
                                bind_var,
                            }
                        } else if let Some(en) = schema.outcome_rej_variants.get(&okind_str) {
                            TvOutcomeKind::Rejected {
                                effect_name: Some(en.clone()),
                                code_var,
                            }
                        } else {
                            continue;
                        };

                        out.push(TvResumeArm {
                            checkpoint_label: cp_label.clone(),
                            captured_vars: cap_vars.clone(),
                            outcome,
                            stmts: lifted,
                        });
                    }
                }
            }
        }
    }
}

fn is_ts_input_outcome(e: &Expression<'_>) -> bool {
    if let Expression::StaticMemberExpression(sm) = unwrap_ts(e)
        && sm.property.name == "outcome"
        && matches!(unwrap_ts(&sm.object), Expression::Identifier(id) if id.name == "input")
    {
        return true;
    }
    false
}

fn extract_ts_interrupt(
    intr_name: &str,
    stmts: &[Statement<'_>],
    schema: &TvTypeSchema,
    out: &mut Vec<TvResumeArm>,
) {
    for st in stmts {
        let Statement::SwitchStatement(sw) = st else {
            continue;
        };
        for cp_case in &sw.cases {
            let Some(test) = &cp_case.test else { continue };
            let Some(step_str) = ts_str_lit(test) else {
                continue;
            };
            let Some(cp_label) = schema.cp_variants.get(&step_str).cloned() else {
                continue;
            };
            let inner = unwrap_case_stmts(&cp_case.consequent);
            let mut cap_vars = Vec::new();
            let mut locals = BTreeSet::new();
            let mut lifted = Vec::new();
            for ist in inner {
                if let Statement::VariableDeclaration(vd) = ist {
                    let mut is_frame_unpack = false;
                    for d in &vd.declarations {
                        if let BindingPattern::BindingIdentifier(bi) = &d.id
                            && let Some(init) = &d.init
                            && let Expression::StaticMemberExpression(sm) = unwrap_ts(init)
                            && matches!(unwrap_ts(&sm.object), Expression::Identifier(id) if id.name == "frame")
                        {
                            cap_vars.push(bi.name.to_string());
                            locals.insert(bi.name.to_string());
                            is_frame_unpack = true;
                        }
                    }
                    if is_frame_unpack {
                        continue;
                    }
                }
                lift_ts_stmt(ist, schema, &mut locals, &mut lifted);
            }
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

fn extract_ts_resume_branch(
    stmts: &[Statement<'_>],
    schema: &TvTypeSchema,
    out: &mut Vec<TvQuorumArm>,
) {
    for st in stmts {
        let Statement::SwitchStatement(sw) = st else {
            continue;
        };
        for cp_case in &sw.cases {
            let Some(test) = &cp_case.test else { continue };
            let Some(step_str) = ts_str_lit(test) else {
                continue;
            };
            let Some(cp_label) = schema.cp_variants.get(&step_str).cloned() else {
                continue;
            };
            let inner = unwrap_case_stmts(&cp_case.consequent);
            let mut cap_vars = Vec::new();
            let mut required_k = 0u64;
            let mut branch_count = 0usize;
            let mut checks_bounds = false;
            let mut checks_dup_bit = false;
            let mut on_met_stmts = Vec::new();
            let mut on_amb_stmts = Vec::new();
            let mut on_fail_stmts = Vec::new();

            for ist in inner {
                match ist {
                    Statement::VariableDeclaration(vd) => {
                        for d in &vd.declarations {
                            if let BindingPattern::BindingIdentifier(bi) = &d.id
                                && let Some(init) = &d.init
                            {
                                let vn = bi.name.as_str();
                                if let Expression::StaticMemberExpression(sm) = unwrap_ts(init)
                                    && matches!(unwrap_ts(&sm.object), Expression::Identifier(id) if id.name == "frame")
                                    && !vn.starts_with("quorum")
                                {
                                    cap_vars.push(vn.to_string());
                                }
                            }
                        }
                    }
                    Statement::IfStatement(ifs) => {
                        // Bounds check: `if (input.branch < 0 || input.branch >= N) return ...`
                        if let Expression::LogicalExpression(le) = unwrap_ts(&ifs.test)
                            && let Expression::BinaryExpression(rb) = unwrap_ts(&le.right)
                            && matches!(rb.operator, BinaryOperator::GreaterEqualThan)
                            && let Some(n) = ts_num_lit(&rb.right)
                        {
                            branch_count = n as usize;
                            checks_bounds = true;
                            continue;
                        }
                        // Dup bit check: `if (((frame.quorumOkMask | ...) & bit) !== 0) return ...`
                        if let Expression::BinaryExpression(be) = unwrap_ts(&ifs.test)
                            && matches!(
                                be.operator,
                                BinaryOperator::StrictInequality | BinaryOperator::Inequality
                            )
                            && ts_num_lit(&be.right) == Some(0)
                            && matches!(unwrap_ts(&be.left), Expression::BinaryExpression(ib) if matches!(ib.operator, BinaryOperator::BitwiseAnd))
                        {
                            checks_dup_bit = true;
                            continue;
                        }
                        // `if (okCnt >= K) { ... } else if (okCnt + pendCnt < K) { if (quorumAmbMask !== 0) ... else ... }`
                        if let Expression::BinaryExpression(be) = unwrap_ts(&ifs.test)
                            && matches!(be.operator, BinaryOperator::GreaterEqualThan)
                            && matches!(unwrap_ts(&be.left), Expression::Identifier(id) if id.name == "okCnt")
                            && let Some(kv) = ts_num_lit(&be.right)
                        {
                            required_k = kv;
                            let mut loc_met: BTreeSet<String> = cap_vars.iter().cloned().collect();
                            lift_ts_block_or_stmt(
                                &ifs.consequent,
                                schema,
                                &mut loc_met,
                                &mut on_met_stmts,
                            );
                            if let Some(alt) = &ifs.alternate
                                && let Statement::IfStatement(fail_if) = alt
                            {
                                let fstmts = match &fail_if.consequent {
                                    Statement::BlockStatement(b) => &b.body[..],
                                    _ => &[],
                                };
                                for fs in fstmts {
                                    if let Statement::IfStatement(amb_if) = fs {
                                        let mut loc_amb: BTreeSet<String> =
                                            cap_vars.iter().cloned().collect();
                                        lift_ts_block_or_stmt(
                                            &amb_if.consequent,
                                            schema,
                                            &mut loc_amb,
                                            &mut on_amb_stmts,
                                        );
                                        if let Some(fb) = &amb_if.alternate {
                                            let mut loc_fail: BTreeSet<String> =
                                                cap_vars.iter().cloned().collect();
                                            lift_ts_block_or_stmt(
                                                fb,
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
                    _ => {}
                }
            }

            out.push(TvQuorumArm {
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

fn extract_ts_port_execute(
    stmts: &[Statement<'_>],
    schema: &TvTypeSchema,
    out: &mut Vec<TvEffectApply>,
) {
    for st in stmts {
        let Statement::SwitchStatement(sw) = st else {
            continue;
        };
        for case in &sw.cases {
            let Some(test) = &case.test else { continue };
            let Some(eff_v) = ts_str_lit(test) else {
                continue;
            };
            let Some(eff_name) = schema.effect_variants.get(&eff_v).cloned() else {
                continue;
            };
            let inner = unwrap_case_stmts(&case.consequent);
            for ist in inner {
                // `if (outcome.kind === "<Eff>Ok") { const d = effect.d; ... }`
                if let Statement::IfStatement(ifs) = ist
                    && let Expression::BinaryExpression(be) = unwrap_ts(&ifs.test)
                    && matches!(
                        be.operator,
                        BinaryOperator::StrictEquality | BinaryOperator::Equality
                    )
                    && ts_str_lit(&be.right)
                        .as_deref()
                        .is_some_and(|s| s.ends_with("Ok"))
                {
                    let mut params = Vec::new();
                    let mut locals = BTreeSet::new();
                    let mut apply_on_ok = Vec::new();
                    let cstmts = match &ifs.consequent {
                        Statement::BlockStatement(b) => &b.body[..],
                        _ => &[],
                    };
                    for cs in cstmts {
                        if let Statement::VariableDeclaration(vd) = cs {
                            let mut is_eff_bind = false;
                            for d in &vd.declarations {
                                if let BindingPattern::BindingIdentifier(bi) = &d.id
                                    && let Some(init) = &d.init
                                    && let Expression::StaticMemberExpression(sm) = unwrap_ts(init)
                                    && matches!(unwrap_ts(&sm.object), Expression::Identifier(id) if id.name == "effect")
                                {
                                    params.push(bi.name.to_string());
                                    locals.insert(bi.name.to_string());
                                    is_eff_bind = true;
                                }
                            }
                            if is_eff_bind {
                                continue;
                            }
                        }
                        lift_ts_stmt(cs, schema, &mut locals, &mut apply_on_ok);
                    }
                    if !apply_on_ok.is_empty() {
                        out.push(TvEffectApply {
                            effect_name: eff_name.clone(),
                            params,
                            apply_on_ok,
                            apply_on_ambiguous: Vec::new(),
                        });
                    }
                }
            }
        }
    }
}

fn lift_ts_block_or_stmt(
    st: &Statement<'_>,
    schema: &TvTypeSchema,
    locals: &mut BTreeSet<String>,
    out: &mut Vec<TvStmt>,
) {
    match st {
        Statement::BlockStatement(b) => {
            for s in &b.body {
                lift_ts_stmt(s, schema, locals, out);
            }
        }
        other => lift_ts_stmt(other, schema, locals, out),
    }
}

fn lift_ts_stmt(
    st: &Statement<'_>,
    schema: &TvTypeSchema,
    locals: &mut BTreeSet<String>,
    out: &mut Vec<TvStmt>,
) {
    match st {
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let BindingPattern::BindingIdentifier(bi) = &d.id
                    && let Some(init) = &d.init
                {
                    let vn = bi.name.to_string();
                    if vn.starts_with("__") {
                        continue;
                    }
                    let e = lift_ts_expr(init, schema, locals, None);
                    locals.insert(vn.clone());
                    out.push(TvStmt::Let { name: vn, expr: e });
                }
            }
        }
        Statement::ExpressionStatement(es) => match unwrap_ts(&es.expression) {
            Expression::AssignmentExpression(ae) => match &ae.left {
                AssignmentTarget::StaticMemberExpression(sm) => {
                    if matches!(unwrap_ts(&sm.object), Expression::Identifier(id) if id.name == "state")
                    {
                        let field = sm.property.name.to_string();
                        if schema.fields.contains_key(&field) {
                            // Detect TS set remove idiom: `state.live_nodes = state.live_nodes.filter((x) => x !== elem);`
                            if let Some(elem) = match_ts_filter_remove(&ae.right, &field, schema, locals) {
                                out.push(TvStmt::SetRemove { field, elem });
                                return;
                            }
                            let hint = schema.fields.get(&field);
                            let rhs = lift_ts_expr(&ae.right, schema, locals, hint);
                            out.push(TvStmt::AssignField { field, expr: rhs });
                        }
                    }
                }
                AssignmentTarget::ComputedMemberExpression(cm) => {
                    // `state.tool_results[tool] = "Done";`
                    if let Expression::StaticMemberExpression(sm) = unwrap_ts(&cm.object)
                        && matches!(unwrap_ts(&sm.object), Expression::Identifier(id) if id.name == "state")
                    {
                        let field = sm.property.name.to_string();
                        let (kh, vh) = match schema.fields.get(&field) {
                            Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                            _ => (None, None),
                        };
                        let key = lift_ts_expr(&cm.expression, schema, locals, kh);
                        let val = lift_ts_expr(&ae.right, schema, locals, vh);
                        out.push(TvStmt::MapInsert { field, key, val });
                    }
                }
                AssignmentTarget::AssignmentTargetIdentifier(id) => {
                    if id.name == "activeFrame" {
                        let frame = lift_ts_frame_expr(&ae.right, schema, locals);
                        out.push(TvStmt::SetFrame { frame });
                    } else if id.name == "finished" {
                        out.push(TvStmt::SetFinished);
                    }
                }
                _ => {}
            },
            Expression::CallExpression(ce) => {
                if let Expression::StaticMemberExpression(sm) = unwrap_ts(&ce.callee) {
                    // `effects.push({ kind: "...", ... })`
                    if sm.property.name == "push"
                        && matches!(unwrap_ts(&sm.object), Expression::Identifier(id) if id.name == "effects")
                        && let Some(Argument::ObjectExpression(obj)) = ce.arguments.first()
                        && let Some((en, eargs)) = lift_ts_effect_obj(obj, schema, locals)
                    {
                        out.push(TvStmt::EmitEffect {
                            effect_name: en,
                            args: eargs,
                        });
                    }
                }
            }
            _ => {}
        },
        Statement::IfStatement(ifs) => {
            // Detect TS set insert idiom: `if (!state.<f>.includes(e)) state.<f>.push(e);`
            if ifs.alternate.is_none()
                && let Some((field, elem)) = match_ts_set_insert_if(ifs, schema, locals)
            {
                out.push(TvStmt::SetInsert { field, elem });
                return;
            }
            let cond = lift_ts_expr(&ifs.test, schema, locals, Some(&TypeExpr::Bool));
            let mut then_locals = locals.clone();
            let mut then_stmts = Vec::new();
            lift_ts_block_or_stmt(&ifs.consequent, schema, &mut then_locals, &mut then_stmts);
            let mut else_stmts = Vec::new();
            if let Some(alt) = &ifs.alternate {
                let mut else_locals = locals.clone();
                lift_ts_block_or_stmt(alt, schema, &mut else_locals, &mut else_stmts);
            }
            out.push(TvStmt::If {
                cond,
                then_stmts,
                else_stmts,
            });
        }
        Statement::ReturnStatement(_) if is_ts_return_ok_false(st) => {
            out.push(TvStmt::Reject("return_ok_false".to_string()));
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                lift_ts_stmt(s, schema, locals, out);
            }
        }
        _ => {}
    }
}

fn match_ts_set_insert_if(
    ifs: &oxc_ast::ast::IfStatement<'_>,
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
) -> Option<(String, TvExpr)> {
    // `if (!state.<f>.includes(<e>)) state.<f>.push(<e>);`
    if let Expression::UnaryExpression(u) = unwrap_ts(&ifs.test)
        && matches!(u.operator, UnaryOperator::LogicalNot)
        && let Expression::CallExpression(ce) = unwrap_ts(&u.argument)
        && let Expression::StaticMemberExpression(sm) = unwrap_ts(&ce.callee)
        && sm.property.name == "includes"
        && let Expression::StaticMemberExpression(stf) = unwrap_ts(&sm.object)
        && matches!(unwrap_ts(&stf.object), Expression::Identifier(id) if id.name == "state")
    {
        let field = stf.property.name.to_string();
        let elem_hint = match schema.fields.get(&field) {
            Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
            _ => None,
        };
        let push_stmt = match &ifs.consequent {
            Statement::BlockStatement(b) if b.body.len() == 1 => &b.body[0],
            other => other,
        };
        if let Statement::ExpressionStatement(es) = push_stmt
            && let Expression::CallExpression(pce) = unwrap_ts(&es.expression)
            && let Expression::StaticMemberExpression(psm) = unwrap_ts(&pce.callee)
            && psm.property.name == "push"
            && let Some(arg0) = pce.arguments.first().and_then(Argument::as_expression)
        {
            return Some((field, lift_ts_expr(arg0, schema, locals, elem_hint)));
        }
    }
    None
}

fn match_ts_filter_remove(
    rhs: &Expression<'_>,
    field: &str,
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
) -> Option<TvExpr> {
    if let Expression::CallExpression(ce) = unwrap_ts(rhs)
        && let Expression::StaticMemberExpression(sm) = unwrap_ts(&ce.callee)
        && sm.property.name == "filter"
        && let Some(arg0) = ce.arguments.first().and_then(Argument::as_expression)
        && let Expression::ArrowFunctionExpression(af) = unwrap_ts(arg0)
    {
        let body_expr = match &af.body {
            oxc_ast::ast::ArrowFunctionBody::FunctionBody(fb) => fb
                .statements
                .first()
                .and_then(|s| match s {
                    Statement::ExpressionStatement(es) => Some(&es.expression),
                    Statement::ReturnStatement(r) => r.argument.as_ref(),
                    _ => None,
                }),
            other => other.as_expression(),
        };
        if let Some(ex) = body_expr
            && let Expression::BinaryExpression(be) = unwrap_ts(ex)
            && matches!(
                be.operator,
                BinaryOperator::StrictInequality | BinaryOperator::Inequality
            )
        {
            let elem_hint = match schema.fields.get(field) {
                Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                _ => None,
            };
            return Some(lift_ts_expr(&be.right, schema, locals, elem_hint));
        }
    }
    None
}

fn lift_ts_frame_expr(
    e: &Expression<'_>,
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
) -> Option<TvFrameCtor> {
    match unwrap_ts(e) {
        Expression::NullLiteral(_) => None,
        Expression::ObjectExpression(obj) => {
            let mut cp_label = None;
            let mut fields = Vec::new();
            let mut is_quorum = false;
            for p in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(op) = p
                    && let Some(k) = prop_key_name(&op.key)
                {
                    if k == "step" {
                        if let Some(s) = ts_str_lit(&op.value) {
                            cp_label = schema.cp_variants.get(&s).cloned();
                        }
                    } else if k.starts_with("quorum") {
                        is_quorum = true;
                    } else {
                        fields.push((k, lift_ts_expr(&op.value, schema, locals, None)));
                    }
                }
            }
            Some(TvFrameCtor {
                checkpoint_label: cp_label?,
                fields,
                is_quorum,
            })
        }
        _ => None,
    }
}

fn lift_ts_effect_obj(
    obj: &oxc_ast::ast::ObjectExpression<'_>,
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
) -> Option<(String, Vec<(String, TvExpr)>)> {
    let mut eff_name = None;
    let mut args = Vec::new();
    for p in &obj.properties {
        if let ObjectPropertyKind::ObjectProperty(op) = p
            && let Some(k) = prop_key_name(&op.key)
        {
            if k == "kind" {
                if let Some(s) = ts_str_lit(&op.value) {
                    eff_name = schema.effect_variants.get(&s).cloned();
                }
            } else {
                args.push((k, lift_ts_expr(&op.value, schema, locals, None)));
            }
        }
    }
    Some((eff_name?, args))
}

fn lift_ts_expr(
    e: &Expression<'_>,
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
    type_hint: Option<&TypeExpr>,
) -> TvExpr {
    match unwrap_ts(e) {
        Expression::BooleanLiteral(b) => TvExpr::BoolLit(b.value),
        Expression::NumericLiteral(n) => TvExpr::IntLit(n.value as u64),
        Expression::NullLiteral(_) => TvExpr::NoneLit,
        Expression::StringLiteral(s) => {
            let val = s.value.as_str().unwrap_or("");
            if let Some(TypeExpr::Named(en)) = type_hint
                && let Some((e_name, var)) = schema.resolve_enum_variant(Some(en), val)
            {
                return TvExpr::EnumLit {
                    enum_name: e_name,
                    variant: var,
                };
            }
            if type_hint.is_none()
                && let Some((e_name, var)) = schema.resolve_enum_variant(None, val)
            {
                return TvExpr::EnumLit {
                    enum_name: e_name,
                    variant: var,
                };
            }
            TvExpr::StrLit(val.to_string())
        }
        Expression::Identifier(id) => {
            let nm = id.name.to_string();
            if locals.contains(&nm) {
                TvExpr::LocalVar(nm)
            } else if schema.fields.contains_key(&nm) {
                TvExpr::StateField(nm)
            } else {
                TvExpr::LocalVar(nm)
            }
        }
        Expression::ArrayExpression(arr) => {
            let enum_name = match type_hint {
                Some(TypeExpr::Set(inner)) => match inner.as_ref() {
                    TypeExpr::Named(en) => en.clone(),
                    _ => String::new(),
                },
                _ => String::new(),
            };
            let elem_hint = match type_hint {
                Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                _ => None,
            };
            if arr.elements.is_empty() {
                return TvExpr::SetEmpty { enum_name };
            }
            let elems = arr
                .elements
                .iter()
                .filter_map(|el| match el {
                    ArrayExpressionElement::SpreadElement(_) | ArrayExpressionElement::Elision(_) => None,
                    other => other
                        .as_expression()
                        .map(|ex| lift_ts_expr(ex, schema, locals, elem_hint)),
                })
                .collect();
            TvExpr::SetLit { enum_name, elems }
        }
        Expression::ObjectExpression(obj) => {
            if obj.properties.is_empty() {
                return TvExpr::MapEmpty;
            }
            if let Some(TypeExpr::Named(sn)) = type_hint
                && schema.structs.contains_key(sn)
            {
                let mut fields = Vec::new();
                for p in &obj.properties {
                    if let ObjectPropertyKind::ObjectProperty(op) = p
                        && let Some(k) = prop_key_name(&op.key)
                    {
                        fields.push((k, lift_ts_expr(&op.value, schema, locals, None)));
                    }
                }
                return TvExpr::StructLit {
                    struct_name: sn.clone(),
                    fields,
                };
            }
            TvExpr::Unrecognized("ts_object".to_string())
        }
        Expression::UnaryExpression(u) if matches!(u.operator, UnaryOperator::LogicalNot) => {
            TvExpr::Not(Box::new(lift_ts_expr(
                &u.argument,
                schema,
                locals,
                Some(&TypeExpr::Bool),
            )))
        }
        Expression::LogicalExpression(le) => {
            let op = match le.operator {
                LogicalOperator::And => TvBinOp::And,
                LogicalOperator::Or => TvBinOp::Or,
                _ => return TvExpr::Unrecognized("ts_logical".to_string()),
            };
            TvExpr::BinOp {
                op,
                lhs: Box::new(lift_ts_expr(&le.left, schema, locals, Some(&TypeExpr::Bool))),
                rhs: Box::new(lift_ts_expr(&le.right, schema, locals, Some(&TypeExpr::Bool))),
            }
        }
        Expression::BinaryExpression(be) => {
            let op = match be.operator {
                BinaryOperator::StrictEquality | BinaryOperator::Equality => TvBinOp::Eq,
                BinaryOperator::StrictInequality | BinaryOperator::Inequality => TvBinOp::Ne,
                BinaryOperator::LessThan => TvBinOp::Lt,
                BinaryOperator::LessEqualThan => TvBinOp::Le,
                BinaryOperator::GreaterThan => TvBinOp::Gt,
                BinaryOperator::GreaterEqualThan => TvBinOp::Ge,
                BinaryOperator::Addition => TvBinOp::Add,
                BinaryOperator::Subtraction => TvBinOp::Sub,
                _ => return TvExpr::Unrecognized("ts_binop".to_string()),
            };
            // Infer enum hint across `state.phase === "Running"`!
            let lhs_hint = infer_ts_operand_type(&be.right, schema);
            let rhs_hint = infer_ts_operand_type(&be.left, schema);
            TvExpr::BinOp {
                op,
                lhs: Box::new(lift_ts_expr(&be.left, schema, locals, lhs_hint.as_ref())),
                rhs: Box::new(lift_ts_expr(&be.right, schema, locals, rhs_hint.as_ref())),
            }
        }
        Expression::StaticMemberExpression(sm) => {
            let prop = sm.property.name.as_str();
            if matches!(unwrap_ts(&sm.object), Expression::Identifier(id) if id.name == "state")
                && schema.fields.contains_key(prop)
            {
                return TvExpr::StateField(prop.to_string());
            }
            if prop == "length" {
                if let Expression::CallExpression(ce) = unwrap_ts(&sm.object)
                    && let Expression::StaticMemberExpression(osm) = unwrap_ts(&ce.callee)
                    && osm.property.name == "keys"
                    && matches!(unwrap_ts(&osm.object), Expression::Identifier(id) if id.name == "Object")
                    && ce.arguments.len() == 1
                    && let Some(a0) = ce.arguments[0].as_expression()
                {
                    return TvExpr::SetLen(Box::new(lift_ts_expr(a0, schema, locals, None)));
                }
                return TvExpr::SetLen(Box::new(lift_ts_expr(&sm.object, schema, locals, None)));
            }
            TvExpr::FieldAccess {
                base: Box::new(lift_ts_expr(&sm.object, schema, locals, None)),
                field: prop.to_string(),
            }
        }
        Expression::ComputedMemberExpression(cm) => {
            // `state.tool_results[k]`
            let target = lift_ts_expr(&cm.object, schema, locals, None);
            let key = lift_ts_expr(&cm.expression, schema, locals, None);
            TvExpr::MapGet {
                target: Box::new(target),
                key: Box::new(key),
            }
        }
        Expression::CallExpression(ce) => {
            if let Expression::Identifier(id) = unwrap_ts(&ce.callee) {
                let fn_name = id.name.as_str();
                if fn_name == "secret" && ce.arguments.len() == 1 {
                    if let Some(a0) = ce.arguments[0].as_expression() {
                        return TvExpr::SecretWrap(Box::new(lift_ts_expr(
                            a0, schema, locals, None,
                        )));
                    }
                }
                if let Some(canon) = schema.fn_aliases.get(fn_name) {
                    let args = ce
                        .arguments
                        .iter()
                        .filter_map(Argument::as_expression)
                        .map(|a| lift_ts_expr(a, schema, locals, None))
                        .collect();
                    return TvExpr::FnCall {
                        name: canon.clone(),
                        args,
                    };
                }
            }
            if let Expression::StaticMemberExpression(sm) = unwrap_ts(&ce.callee) {
                let m = sm.property.name.as_str();
                if m == "includes" && ce.arguments.len() == 1 {
                    if let Some(a0) = ce.arguments[0].as_expression() {
                        let elem_hint = match infer_ts_operand_type(&sm.object, schema) {
                            Some(TypeExpr::Set(inner)) => Some(*inner),
                            _ => None,
                        };
                        return TvExpr::SetContains {
                            target: Box::new(lift_ts_expr(&sm.object, schema, locals, None)),
                            elem: Box::new(lift_ts_expr(a0, schema, locals, elem_hint.as_ref())),
                        };
                    }
                }
                if m == "max"
                    && matches!(unwrap_ts(&sm.object), Expression::Identifier(id) if id.name == "Math")
                    && ce.arguments.len() == 2
                {
                    // `Math.max(0, a - b)` -> `a - b` (saturating Nat subtraction)
                    if let Some(a1) = ce.arguments[1].as_expression() {
                        return lift_ts_expr(a1, schema, locals, type_hint);
                    }
                }
                if (m == "hasOwn"
                    && matches!(unwrap_ts(&sm.object), Expression::Identifier(id) if id.name == "Object")
                    || (m == "call"
                        && matches!(unwrap_ts(&sm.object), Expression::StaticMemberExpression(hsm) if hsm.property.name == "hasOwnProperty")))
                    && ce.arguments.len() == 2
                {
                    if let (Some(a0), Some(a1)) = (
                        ce.arguments[0].as_expression(),
                        ce.arguments[1].as_expression(),
                    ) {
                        return TvExpr::MapContainsKey {
                            target: Box::new(lift_ts_expr(a0, schema, locals, None)),
                            key: Box::new(lift_ts_expr(a1, schema, locals, None)),
                        };
                    }
                }
                if (m == "every" || m == "some")
                    && ce.arguments.len() == 1
                    && let Some(a0) = ce.arguments[0].as_expression()
                    && let Expression::ArrowFunctionExpression(af) = unwrap_ts(a0)
                    && let Some(p0) = af.params.items.first()
                    && let BindingPattern::BindingIdentifier(bi) = &p0.pattern
                {
                    let var = bi.name.to_string();
                    let domain = if let Expression::CallExpression(oce) = unwrap_ts(&sm.object)
                        && let Expression::StaticMemberExpression(osm) = unwrap_ts(&oce.callee)
                        && osm.property.name == "keys"
                        && matches!(unwrap_ts(&osm.object), Expression::Identifier(id) if id.name == "Object")
                        && oce.arguments.len() == 1
                        && let Some(oa0) = oce.arguments[0].as_expression()
                    {
                        Some(lift_ts_expr(oa0, schema, locals, None))
                    } else if let Expression::ArrayExpression(arr) = unwrap_ts(&sm.object) {
                        arr.elements.first().and_then(|el| {
                            let s = ts_str_lit(el.as_expression()?)?;
                            let (en, _) = schema.resolve_enum_variant(None, &s)?;
                            Some(TvExpr::EnumAll(en))
                        })
                    } else {
                        Some(lift_ts_expr(&sm.object, schema, locals, None))
                    };
                    if let Some(dom) = domain {
                        let mut q_locals = locals.clone();
                        q_locals.insert(var.clone());
                        let body_expr = af.body.as_expression().or_else(|| match &af.body {
                            oxc_ast::ast::ArrowFunctionBody::FunctionBody(fb) => {
                                fb.statements.first().and_then(|st| match st {
                                    Statement::ExpressionStatement(es) => Some(&es.expression),
                                    Statement::ReturnStatement(rs) => rs.argument.as_ref(),
                                    _ => None,
                                })
                            }
                            _ => None,
                        });
                        if let Some(be) = body_expr {
                            return TvExpr::Quantifier {
                                is_forall: m == "every",
                                var,
                                domain: Box::new(dom),
                                body: Box::new(lift_ts_expr(
                                    be,
                                    schema,
                                    &q_locals,
                                    Some(&TypeExpr::Bool),
                                )),
                            };
                        }
                    }
                }
            }
            TvExpr::Unrecognized("ts_call".to_string())
        }
        Expression::ConditionalExpression(ce) => TvExpr::IfExpr {
            cond: Box::new(lift_ts_expr(&ce.test, schema, locals, Some(&TypeExpr::Bool))),
            then_expr: Box::new(lift_ts_expr(&ce.consequent, schema, locals, type_hint)),
            else_expr: Box::new(lift_ts_expr(&ce.alternate, schema, locals, type_hint)),
        },
        _ => TvExpr::Unrecognized("ts_expr".to_string()),
    }
}

fn infer_ts_operand_type(e: &Expression<'_>, schema: &TvTypeSchema) -> Option<TypeExpr> {
    if let Expression::StaticMemberExpression(sm) = unwrap_ts(e)
        && matches!(unwrap_ts(&sm.object), Expression::Identifier(id) if id.name == "state")
    {
        return schema.fields.get(sm.property.name.as_str()).cloned();
    }
    None
}
