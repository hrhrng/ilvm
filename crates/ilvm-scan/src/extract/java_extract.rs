use std::collections::{BTreeMap, BTreeSet};

use crate::java_parser::{JavaClassDecl, JavaExpr, JavaFile, JavaStmt, parse_java_file};
use crate::model::{Language, TypeStateMatrix};
use crate::workspace::{java_simple_type_name, normalize_rel_path};
use super::annotations::*;
use super::assertions::*;
use super::ir_render::*;
use super::py_extract::inline_helper_stmts_with_try_ctx;
use super::util::*;
use super::{
    AbsCond, AbsStmt, ExtractedField, ExtractedFieldDomain, ExtractedFlow, ExtractedFsm,
    ExtractedInvariant, ExtractedLiveness, ExtractedParam, MAX_CHECKPOINTS_PER_FLOW,
    MAX_FLOWS_PER_TYPE,
};

// ---------------------------------------------------------------------------
// Java AST -> Abstract FSM Extractor (`tree-sitter-java`)
// ---------------------------------------------------------------------------

pub(super) fn extract_java_fsm(
    all_files: &[(&str, &str)],
    matrix: &TypeStateMatrix,
    v06_enabled: bool,
    sync_fsm_enabled: bool,
    lock_set_enabled: bool,
) -> Result<ExtractedFsm, String> {
    let target_norm = normalize_rel_path(&matrix.file);
    let (_, target_src) = all_files
        .iter()
        .copied()
        .find(|(p, _)| normalize_rel_path(p) == target_norm)
        .ok_or_else(|| format!("source file `{}` not found", matrix.file))?;
    let target_jf = parse_java_file(target_src)
        .map_err(|e| format!("failed to parse Java `{}`: {e}", matrix.file))?;

    // Collect workspace Java files & enums for cross-file superclass resolution
    let mut parsed_java: Vec<(String, &str, JavaFile)> = Vec::new();
    let mut raw_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for &(p, s) in all_files {
        if !p.ends_with(".java") {
            continue;
        }
        let Ok(jf) = parse_java_file(s) else {
            continue;
        };
        for (en, vars) in &jf.enums {
            raw_enums.entry(en.clone()).or_insert_with(|| vars.clone());
        }
        parsed_java.push((normalize_rel_path(p), s, jf));
    }

    let target_cls = target_jf
        .classes
        .iter()
        .find(|c| c.name == matrix.type_name)
        .ok_or_else(|| {
            format!(
                "Java class `{}` not found in `{}`",
                matrix.type_name, matrix.file
            )
        })?;

    for (en, vars) in &target_cls.nested_enums {
        raw_enums.insert(en.clone(), vars.clone());
    }

    // Sanitize Java enums into valid PascalCase ILVM enums
    let mut ilvm_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut java_enum_variant_map: BTreeMap<(String, String), String> = BTreeMap::new();
    let mut java_enum_name_map: BTreeMap<String, String> = BTreeMap::new();
    for (raw_ename, raw_vars) in &raw_enums {
        if raw_vars.is_empty() {
            continue;
        }
        let ename = sanitize_pascal_ident(raw_ename, "E");
        let mut clean_vars = Vec::new();
        let mut used_v = BTreeSet::new();
        for rv in raw_vars {
            let mut cv = sanitize_pascal_ident(rv, "V");
            let base = cv.clone();
            let mut k = 2usize;
            while !used_v.insert(cv.clone()) {
                cv = format!("{base}{k}");
                k += 1;
            }
            java_enum_variant_map.insert((raw_ename.clone(), rv.clone()), cv.clone());
            clean_vars.push(cv);
        }
        java_enum_name_map.insert(raw_ename.clone(), ename.clone());
        ilvm_enums.insert(ename, clean_vars);
    }

    let mut extra_enum_fields: Vec<(String, String)> = Vec::new();
    let mut field_types: BTreeMap<String, String> = BTreeMap::new();
    for f in &target_cls.fields {
        if f.is_static {
            continue;
        }
        let base = java_simple_type_name(&f.ty);
        field_types.insert(f.name.clone(), base.clone());
        if let Some(ename) = java_enum_name_map.get(&base) {
            extra_enum_fields.push((f.name.clone(), ename.clone()));
        }
    }

    let mut fields = build_extracted_fields(&matrix.state_fields, &ilvm_enums, &extra_enum_fields);
    let sync_analysis_opt = if sync_fsm_enabled {
        Some(crate::protocol_fsm::analyze_java_class_protocol(
            target_cls,
            &matrix.file,
            lock_set_enabled,
        ))
    } else {
        None
    };
    let has_sync_fsm = sync_analysis_opt
        .as_ref()
        .is_some_and(|a| a.has_any_closable_chan_or_lock_ops());
    if fields.is_empty() && !has_sync_fsm {
        return Err(format!(
            "Java class `{}` has no extractable finite state fields",
            matrix.type_name
        ));
    }
    let field_map: BTreeMap<String, ExtractedField> = fields
        .iter()
        .map(|f| (f.source_name.clone(), f.clone()))
        .collect();

    let matrix_methods: BTreeMap<&str, &crate::model::MethodFieldSummary> = matrix
        .methods
        .iter()
        .map(|m| (m.method_name.as_str(), m))
        .collect();

    // Collect superclass `super.<method>()` cleanup actions (cross-file aware)
    let super_clears = collect_java_super_clears(
        target_cls,
        &target_jf,
        &parsed_java,
        &field_map,
        &field_types,
        &java_enum_variant_map,
    );

    // Initial field overrides from field initializers & constructors
    let mut init_overrides: BTreeMap<String, String> = BTreeMap::new();
    for f in &target_cls.fields {
        if let Some(ref init_e) = f.init
            && let Some(fld) = field_map.get(&f.name)
            && let Some(v) = java_rhs_for_field(init_e, fld, &java_enum_variant_map)
        {
            init_overrides.insert(f.name.clone(), v);
        }
    }
    let mut ctor_params: Vec<ExtractedParam> = Vec::new();
    let mut has_explicit_ctor = false;
    let mut has_zero_arg_ctor = false;
    for m in &target_cls.methods {
        if m.is_constructor {
            has_explicit_ctor = true;
            if m.params.is_empty() {
                has_zero_arg_ctor = true;
            }
            if ctor_params.is_empty() || m.params.len() < ctor_params.len() {
                ctor_params = m
                    .params
                    .iter()
                    .map(|p| ExtractedParam {
                        name: p.name.clone(),
                        ty: p.ty.clone(),
                        has_default: false,
                    })
                    .collect();
            }
            let shadowed: BTreeSet<String> = m.params.iter().map(|p| p.name.clone()).collect();
            for st in &m.body {
                if let JavaStmt::Expr {
                    expr: JavaExpr::Assign { left, right, .. },
                    ..
                } = st
                    && let Some(fname) = java_expr_field(left, &field_map, &shadowed)
                    && let Some(fld) = field_map.get(&fname)
                    && let Some(v) = java_rhs_for_field(right, fld, &java_enum_variant_map)
                {
                    init_overrides.insert(fname, v);
                }
            }
        }
    }
    let is_default_constructible = !has_explicit_ctor || has_zero_arg_ctor;

    // Pre-lower private helper methods (2 passes) for inlining
    let mut java_helpers: BTreeMap<String, Vec<AbsStmt>> = BTreeMap::new();
    for _pass in 0..2 {
        let snapshot = java_helpers.clone();
        for m in &target_cls.methods {
            if m.is_constructor || m.is_static {
                continue;
            }
            let is_td = matrix_methods
                .get(m.name.as_str())
                .is_some_and(|mm| mm.is_teardown);
            if !m.is_private && !is_td {
                continue;
            }
            let mut shadowed: BTreeSet<String> = m.params.iter().map(|p| p.name.clone()).collect();
            let mut local_types: BTreeMap<String, String> = m
                .params
                .iter()
                .map(|p| (p.name.clone(), java_simple_type_name(&p.ty)))
                .collect();
            let env = JavaLowerEnv {
                field_map: &field_map,
                field_types: &field_types,
                enum_variants: &java_enum_variant_map,
                helpers: &snapshot,
                super_clears: &super_clears,
                v06_enabled,
            };
            let mut binder = ExtCondBinder::new();
            let mut cp_count = 0usize;
            let mut abs = Vec::new();
            let mut ctx = JavaTryCtx::default();
            lower_java_stmts(
                &m.body,
                &env,
                Some(&m.name),
                &mut shadowed,
                &mut local_types,
                &mut ctx,
                &mut binder,
                &mut cp_count,
                &mut abs,
            );
            let abs = prune_noop_stmts(abs);
            if has_effect_or_assign(&abs) {
                java_helpers.insert(m.name.clone(), abs);
            }
        }
    }

    let env = JavaLowerEnv {
        field_map: &field_map,
        field_types: &field_types,
        enum_variants: &java_enum_variant_map,
        helpers: &java_helpers,
        super_clears: &super_clears,
        v06_enabled,
    };

    let mut flows = Vec::new();
    let mut has_teardown = false;
    let mut used_flow_names = BTreeSet::new();

    for m in &target_cls.methods {
        if m.is_constructor || m.is_static {
            continue;
        }
        let mut shadowed: BTreeSet<String> = m.params.iter().map(|p| p.name.clone()).collect();
        let mut local_types: BTreeMap<String, String> = m
            .params
            .iter()
            .map(|p| (p.name.clone(), java_simple_type_name(&p.ty)))
            .collect();
        let mut binder = ExtCondBinder::new();
        let mut cp_count = 0usize;
        let mut abs = Vec::new();
        let mut ctx = JavaTryCtx::default();
        lower_java_stmts(
            &m.body,
            &env,
            Some(&m.name),
            &mut shadowed,
            &mut local_types,
            &mut ctx,
            &mut binder,
            &mut cp_count,
            &mut abs,
        );
        let abs = linearize_branch_checkpoints(&prune_noop_stmts(abs));
        if !has_effect_or_assign(&abs) {
            continue;
        }

        let is_teardown = matrix_methods
            .get(m.name.as_str())
            .is_some_and(|mm| mm.is_teardown)
            || is_structural_teardown_body(&abs, &fields);
        if is_teardown {
            has_teardown = true;
        }

        let mut ilvm_name = sanitize_lower_ident(&m.name, "op");
        let base_n = ilvm_name.clone();
        let mut suffix = 2usize;
        while !used_flow_names.insert(ilvm_name.clone()) {
            ilvm_name = format!("{base_n}_{suffix}");
            suffix += 1;
        }
        let ext_params = retain_used_ext_params(&abs, binder.params);
        let is_async = contains_checkpoint(&abs);
        let params: Vec<ExtractedParam> = m
            .params
            .iter()
            .map(|p| ExtractedParam {
                name: p.name.clone(),
                ty: p.ty.clone(),
                has_default: false,
            })
            .collect();

        flows.push(ExtractedFlow {
            source_name: m.name.clone(),
            ilvm_name,
            line: m.line,
            is_async,
            is_teardown,
            is_drop: false,
            is_mut_self: true,
            consumes_self: false,
            consumes_self_terminally: false,
            returns_result: !m.throws.is_empty(),
            params,
            ext_params,
            body: abs,
        });
    }

    for fld in &mut fields {
        if let Some(v) = init_overrides.get(&fld.source_name) {
            fld.init_expr = v.clone();
        }
    }

    // Collect `@ilvm-invariant` & `@ilvm-eventually` comment annotations
    let mut user_invariants: Vec<ExtractedInvariant> = Vec::new();
    let mut user_liveness: Vec<ExtractedLiveness> = Vec::new();
    let mut used_inv_ids: BTreeSet<String> = BTreeSet::new();
    let mut seen_inv_exprs: BTreeSet<String> = BTreeSet::new();
    let mut inv_seq = 1usize;
    let mut live_seq = 1usize;
    collect_annotation_invariants(
        target_src,
        &[(target_cls.line, target_cls.end_line)],
        &fields,
        &ilvm_enums,
        has_teardown,
        false,
        &mut inv_seq,
        &mut live_seq,
        &mut used_inv_ids,
        &mut seen_inv_exprs,
        &mut user_invariants,
        &mut user_liveness,
    )?;

    // Mine sound relational Java `assert` statements
    let mut assert_seq = 1usize;
    let mut mined_asserts = Vec::new();
    for m in &target_cls.methods {
        if m.is_static {
            continue;
        }
        let in_inv_method = m.name.to_ascii_lowercase().contains("invariant");
        let shadowed: BTreeSet<String> = m.params.iter().map(|p| p.name.clone()).collect();
        collect_java_asserts_stmts(
            &m.body,
            &field_map,
            &shadowed,
            &java_enum_variant_map,
            in_inv_method,
            &mut mined_asserts,
        );
    }
    for (cond, line, in_inv) in mined_asserts {
        push_mined_assertion_cond(
            &cond,
            line,
            in_inv,
            &fields,
            &mut assert_seq,
            &mut used_inv_ids,
            &mut seen_inv_exprs,
            &mut user_invariants,
        );
    }

    flows.truncate(MAX_FLOWS_PER_TYPE);
    let mut fsm = ExtractedFsm {
        file: matrix.file.clone(),
        line: matrix.line,
        language: Language::Java,
        type_name: matrix.type_name.clone(),
        module_name: to_snake_module(&matrix.type_name),
        enums: ilvm_enums,
        fields,
        has_teardown,
        ctor_name: Some(matrix.type_name.clone()),
        ctor_params,
        is_default_constructible,
        flows,
        user_invariants,
        user_liveness,
        adopted_fields: BTreeSet::new(),
        overwritten_presence_fields: BTreeSet::new(),
        ilvm_source: String::new(),
    };
    if let Some(ref sa) = sync_analysis_opt {
        crate::sync_fsm::inject_sync_into_extracted_fsm(&mut fsm, sa);
    }
    if fsm.fields.is_empty() {
        return Err(format!(
            "Java class `{}` has no extractable finite state fields",
            matrix.type_name
        ));
    }
    Ok(fsm)
}

pub(super) struct JavaLowerEnv<'a> {
    pub(super) field_map: &'a BTreeMap<String, ExtractedField>,
    pub(super) field_types: &'a BTreeMap<String, String>,
    pub(super) enum_variants: &'a BTreeMap<(String, String), String>,
    pub(super) helpers: &'a BTreeMap<String, Vec<AbsStmt>>,
    pub(super) super_clears: &'a BTreeMap<String, Vec<AbsStmt>>,
    pub(super) v06_enabled: bool,
}

#[derive(Default, Clone)]
pub(super) struct JavaTryCtx {
    pub(super) finally_stmts: Vec<AbsStmt>,
    pub(super) catch_err_stmts: Vec<AbsStmt>,
    pub(super) catch_interrupt_stmts: Vec<AbsStmt>,
}

pub(super) fn collect_java_super_clears(
    target_cls: &JavaClassDecl,
    target_jf: &JavaFile,
    parsed_java: &[(String, &str, JavaFile)],
    field_map: &BTreeMap<String, ExtractedField>,
    field_types: &BTreeMap<String, String>,
    enum_variants: &BTreeMap<(String, String), String>,
) -> BTreeMap<String, Vec<AbsStmt>> {
    let mut out = BTreeMap::new();
    let Some(ref sup_name) = target_cls.superclass else {
        return out;
    };
    let parent_cls = target_jf
        .classes
        .iter()
        .find(|c| c.name == *sup_name)
        .or_else(|| {
            parsed_java.iter().find_map(|(_, _, jf)| {
                if jf.package == target_jf.package
                    || target_jf
                        .imports
                        .iter()
                        .any(|i| i.path.ends_with(&format!(".{sup_name}")) || i.is_wildcard)
                {
                    jf.classes.iter().find(|c| c.name == *sup_name)
                } else {
                    None
                }
            })
        })
        .or_else(|| {
            parsed_java
                .iter()
                .find_map(|(_, _, jf)| jf.classes.iter().find(|c| c.name == *sup_name))
        });

    let Some(pcls) = parent_cls else {
        return out;
    };
    let empty_map = BTreeMap::new();
    let env = JavaLowerEnv {
        field_map,
        field_types,
        enum_variants,
        helpers: &empty_map,
        super_clears: &empty_map,
        v06_enabled: false,
    };
    for m in &pcls.methods {
        if m.is_constructor || m.is_static {
            continue;
        }
        let mut shadowed: BTreeSet<String> = m.params.iter().map(|p| p.name.clone()).collect();
        let mut local_types = BTreeMap::new();
        let mut binder = ExtCondBinder::new();
        let mut cp_count = 0usize;
        let mut abs = Vec::new();
        let mut ctx = JavaTryCtx::default();
        lower_java_stmts(
            &m.body,
            &env,
            Some(&m.name),
            &mut shadowed,
            &mut local_types,
            &mut ctx,
            &mut binder,
            &mut cp_count,
            &mut abs,
        );
        let abs = prune_noop_stmts(abs);
        if has_effect_or_assign(&abs) {
            out.insert(m.name.clone(), abs);
        }
    }
    out
}

pub(super) fn java_expr_field(
    expr: &JavaExpr,
    field_map: &BTreeMap<String, ExtractedField>,
    shadowed: &BTreeSet<String>,
) -> Option<String> {
    match expr {
        JavaExpr::FieldAccess { object, field, .. }
            if matches!(object.as_ref(), JavaExpr::This { .. }) =>
        {
            field_map.contains_key(field).then(|| field.clone())
        }
        JavaExpr::Ident { name, .. }
            if !shadowed.contains(name) && field_map.contains_key(name) =>
        {
            Some(name.clone())
        }
        _ => None,
    }
}

pub(super) fn java_rhs_for_field(
    expr: &JavaExpr,
    fld: &ExtractedField,
    enum_variants: &BTreeMap<(String, String), String>,
) -> Option<String> {
    match &fld.domain {
        ExtractedFieldDomain::Bool => match expr {
            JavaExpr::Bool { value, .. } => Some(value.to_string()),
            _ => None,
        },
        ExtractedFieldDomain::Enum { enum_name, .. } => {
            let (raw_enum, raw_var) = match expr {
                JavaExpr::FieldAccess { object, field, .. } => {
                    (Some(java_simple_type_name(&object.compact_text())), field.as_str())
                }
                JavaExpr::Ident { name, .. } => (None, name.as_str()),
                _ => return None,
            };
            if let Some(re) = raw_enum
                && let Some(cv) = enum_variants.get(&(re, raw_var.to_string()))
            {
                return Some(cv.clone());
            }
            // Match by unique enum_name
            enum_variants
                .iter()
                .find(|((en, rv), _)| {
                    sanitize_pascal_ident(en, "E") == *enum_name && rv == raw_var
                })
                .map(|(_, cv)| cv.clone())
        }
        ExtractedFieldDomain::Presence => match expr {
            JavaExpr::Null { .. } => Some("false".to_string()),
            JavaExpr::Bool { value, .. } => Some(value.to_string()),
            JavaExpr::Call {
                receiver: Some(r),
                method,
                ..
            } if matches!(r.as_ref(), JavaExpr::Ident { name, .. } if name == "Optional")
                && method == "empty" =>
            {
                Some("false".to_string())
            }
            _ => Some("true".to_string()),
        },
        ExtractedFieldDomain::Occupancy => match expr {
            JavaExpr::Null { .. } => Some("false".to_string()),
            JavaExpr::New { args, .. } if args.is_empty() => Some("false".to_string()),
            _ => None,
        },
    }
}

pub(super) fn extract_java_cond(
    expr: &JavaExpr,
    field_map: &BTreeMap<String, ExtractedField>,
    shadowed: &BTreeSet<String>,
    enum_variants: &BTreeMap<(String, String), String>,
    binder: &mut ExtCondBinder,
) -> Option<AbsCond> {
    match expr {
        JavaExpr::Unary { op, expr: inner, .. } if op == "!" => {
            let sub = extract_java_cond(inner, field_map, shadowed, enum_variants, binder)?;
            Some(AbsCond::Not(Box::new(sub)))
        }
        JavaExpr::Binary {
            op, left, right, ..
        } if op == "&&" || op == "||" => {
            let l = extract_java_cond(left, field_map, shadowed, enum_variants, binder)?;
            let r = extract_java_cond(right, field_map, shadowed, enum_variants, binder)?;
            if op == "&&" {
                Some(AbsCond::And(Box::new(l), Box::new(r)))
            } else {
                Some(AbsCond::Or(Box::new(l), Box::new(r)))
            }
        }
        JavaExpr::Binary {
            op, left, right, ..
        } if op == "==" || op == "!=" => {
            let is_eq = op == "==";
            if let Some(fname) = java_expr_field(left, field_map, shadowed)
                && let Some(fld) = field_map.get(&fname)
            {
                if let ExtractedFieldDomain::Enum { .. } = &fld.domain
                    && let Some(v) = java_rhs_for_field(right, fld, enum_variants)
                {
                    return Some(if is_eq {
                        AbsCond::FieldEnumEq {
                            ilvm_field: fld.ilvm_name.clone(),
                            variant: v,
                        }
                    } else {
                        AbsCond::FieldEnumNe {
                            ilvm_field: fld.ilvm_name.clone(),
                            variant: v,
                        }
                    });
                }
                if let Some(v) = java_rhs_for_field(right, fld, enum_variants) {
                    let expected = v == "true";
                    return Some(AbsCond::FieldBool {
                        ilvm_field: fld.ilvm_name.clone(),
                        expected: if is_eq { expected } else { !expected },
                    });
                }
            }
            // `col.size() == 0` / `col.size() != 0`
            if let JavaExpr::Call {
                receiver: Some(r),
                method,
                ..
            } = left.as_ref()
                && method == "size"
                && let Some(fname) = java_expr_field(r, field_map, shadowed)
                && let Some(fld) = field_map.get(&fname)
                && matches!(right.as_ref(), JavaExpr::Int { raw, .. } if raw == "0")
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: !is_eq,
                });
            }
            binder.bind(expr.compact_text())
        }
        JavaExpr::Binary {
            op, left, right, ..
        } if op == ">" || op == ">=" => {
            if let JavaExpr::Call {
                receiver: Some(r),
                method,
                ..
            } = left.as_ref()
                && method == "size"
                && let Some(fname) = java_expr_field(r, field_map, shadowed)
                && let Some(fld) = field_map.get(&fname)
                && matches!(right.as_ref(), JavaExpr::Int { raw, .. } if raw == "0" || raw == "1")
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: true,
                });
            }
            binder.bind(expr.compact_text())
        }
        JavaExpr::Call {
            receiver: Some(r),
            method,
            ..
        } => {
            if let Some(fname) = java_expr_field(r, field_map, shadowed)
                && let Some(fld) = field_map.get(&fname)
            {
                match method.as_str() {
                    "get" | "isPresent" => {
                        return Some(AbsCond::FieldBool {
                            ilvm_field: fld.ilvm_name.clone(),
                            expected: true,
                        });
                    }
                    "isEmpty" => {
                        return Some(AbsCond::FieldBool {
                            ilvm_field: fld.ilvm_name.clone(),
                            expected: false,
                        });
                    }
                    _ => {}
                }
            }
            binder.bind(expr.compact_text())
        }
        _ => {
            if let Some(fname) = java_expr_field(expr, field_map, shadowed)
                && let Some(fld) = field_map.get(&fname)
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: true,
                });
            }
            binder.bind(expr.compact_text())
        }
    }
}

pub(super) fn java_call_is_blocking(
    receiver: Option<&JavaExpr>,
    method: &str,
    args: &[JavaExpr],
    env: &JavaLowerEnv<'_>,
    shadowed: &BTreeSet<String>,
    local_types: &BTreeMap<String, String>,
) -> bool {
    match method {
        "sleep" | "await" | "awaitTermination" | "take" | "lockInterruptibly" | "join" | "wait" => {
            true
        }
        "get" if matches!(args.len(), 0 | 2) => {
            let Some(r) = receiver else {
                return false;
            };
            if let Some(fname) = java_expr_field(r, env.field_map, shadowed)
                && let Some(fty) = env.field_types.get(&fname)
            {
                return matches!(
                    fty.as_str(),
                    "Future" | "CompletableFuture" | "ScheduledFuture" | "FutureTask"
                );
            }
            if let JavaExpr::Ident { name, .. } = r
                && let Some(lty) = local_types.get(name)
            {
                return matches!(
                    lty.as_str(),
                    "Future" | "CompletableFuture" | "ScheduledFuture" | "FutureTask"
                );
            }
            false
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lower_java_stmts(
    stmts: &[JavaStmt],
    env: &JavaLowerEnv<'_>,
    current_method: Option<&str>,
    shadowed: &mut BTreeSet<String>,
    local_types: &mut BTreeMap<String, String>,
    ctx: &mut JavaTryCtx,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    for stmt in stmts {
        match stmt {
            JavaStmt::Block { stmts, .. } | JavaStmt::Synchronized { body: stmts, .. } => {
                let saved_s = shadowed.clone();
                let saved_t = local_types.clone();
                lower_java_stmts(
                    stmts,
                    env,
                    current_method,
                    shadowed,
                    local_types,
                    ctx,
                    binder,
                    cp_count,
                    out,
                );
                *shadowed = saved_s;
                *local_types = saved_t;
            }
            JavaStmt::LocalVar { ty, decls, .. } => {
                let sty = java_simple_type_name(ty);
                for (name, init) in decls {
                    if let Some(e) = init {
                        lower_java_expr(
                            e,
                            env,
                            current_method,
                            shadowed,
                            local_types,
                            ctx,
                            binder,
                            cp_count,
                            out,
                        );
                    }
                    shadowed.insert(name.clone());
                    if !sty.is_empty() {
                        local_types.insert(name.clone(), sty.clone());
                    }
                }
            }
            JavaStmt::Expr { expr, .. } => {
                lower_java_expr(
                    expr,
                    env,
                    current_method,
                    shadowed,
                    local_types,
                    ctx,
                    binder,
                    cp_count,
                    out,
                );
            }
            JavaStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if let Some(c) =
                    extract_java_cond(cond, env.field_map, shadowed, env.enum_variants, binder)
                {
                    let mut t_out = Vec::new();
                    let mut ts = shadowed.clone();
                    let mut tt = local_types.clone();
                    lower_java_stmts(
                        then_body,
                        env,
                        current_method,
                        &mut ts,
                        &mut tt,
                        ctx,
                        binder,
                        cp_count,
                        &mut t_out,
                    );
                    let mut e_out = Vec::new();
                    let mut es = shadowed.clone();
                    let mut et = local_types.clone();
                    lower_java_stmts(
                        else_body,
                        env,
                        current_method,
                        &mut es,
                        &mut et,
                        ctx,
                        binder,
                        cp_count,
                        &mut e_out,
                    );
                    if branch_is_meaningful(&c, &t_out, &e_out) {
                        out.push(AbsStmt::If {
                            cond: c,
                            then_body: t_out,
                            else_body: e_out,
                        });
                    }
                }
            }
            JavaStmt::Switch {
                selector, cases, ..
            } => {
                if let Some(fname) = java_expr_field(selector, env.field_map, shadowed)
                    && let Some(fld) = env.field_map.get(&fname)
                {
                    let mut chain: Vec<AbsStmt> = Vec::new();
                    for clause in cases.iter().rev() {
                        let mut c_out = Vec::new();
                        let mut cs = shadowed.clone();
                        let mut ct = local_types.clone();
                        lower_java_stmts(
                            &clause.body,
                            env,
                            current_method,
                            &mut cs,
                            &mut ct,
                            ctx,
                            binder,
                            cp_count,
                            &mut c_out,
                        );
                        if clause.is_default {
                            chain = c_out;
                        } else {
                            let mut combined: Option<AbsCond> = None;
                            for lab in &clause.labels {
                                let part = match &fld.domain {
                                    ExtractedFieldDomain::Enum { .. } => {
                                        java_rhs_for_field(lab, fld, env.enum_variants).map(|v| {
                                            AbsCond::FieldEnumEq {
                                                ilvm_field: fld.ilvm_name.clone(),
                                                variant: v,
                                            }
                                        })
                                    }
                                    _ => java_rhs_for_field(lab, fld, env.enum_variants).map(|v| {
                                        AbsCond::FieldBool {
                                            ilvm_field: fld.ilvm_name.clone(),
                                            expected: v == "true",
                                        }
                                    }),
                                };
                                if let Some(p) = part {
                                    combined = Some(match combined {
                                        Some(prev) => AbsCond::Or(Box::new(prev), Box::new(p)),
                                        None => p,
                                    });
                                }
                            }
                            if let Some(cc) = combined {
                                chain = vec![AbsStmt::If {
                                    cond: cc,
                                    then_body: c_out,
                                    else_body: chain,
                                }];
                            }
                        }
                    }
                    out.extend(chain);
                }
            }
            JavaStmt::Try {
                resources,
                body,
                catches,
                finally_body,
                ..
            } => {
                let mut fin_stmts = Vec::new();
                if !finally_body.is_empty() {
                    let mut fs = shadowed.clone();
                    let mut ft = local_types.clone();
                    lower_java_stmts(
                        finally_body,
                        env,
                        current_method,
                        &mut fs,
                        &mut ft,
                        ctx,
                        binder,
                        cp_count,
                        &mut fin_stmts,
                    );
                }
                let mut catch_err = Vec::new();
                let mut catch_intr = Vec::new();
                for cc in catches {
                    let mut cs = shadowed.clone();
                    let mut ct = local_types.clone();
                    let mut c_out = Vec::new();
                    lower_java_stmts(
                        &cc.body,
                        env,
                        current_method,
                        &mut cs,
                        &mut ct,
                        ctx,
                        binder,
                        cp_count,
                        &mut c_out,
                    );
                    if catch_err.is_empty() {
                        catch_err = c_out.clone();
                    }
                    if cc.types.iter().any(|t| {
                        matches!(
                            t.as_str(),
                            "InterruptedException" | "Throwable" | "Exception"
                        )
                    }) && catch_intr.is_empty()
                    {
                        catch_intr = c_out;
                    }
                }
                let mut inner_ctx = JavaTryCtx {
                    finally_stmts: {
                        let mut v = fin_stmts.clone();
                        v.extend(ctx.finally_stmts.iter().cloned());
                        v
                    },
                    catch_err_stmts: catch_err,
                    catch_interrupt_stmts: catch_intr,
                };
                let saved_s = shadowed.clone();
                let saved_t = local_types.clone();
                lower_java_stmts(
                    resources,
                    env,
                    current_method,
                    shadowed,
                    local_types,
                    &mut inner_ctx,
                    binder,
                    cp_count,
                    out,
                );
                lower_java_stmts(
                    body,
                    env,
                    current_method,
                    shadowed,
                    local_types,
                    &mut inner_ctx,
                    binder,
                    cp_count,
                    out,
                );
                *shadowed = saved_s;
                *local_types = saved_t;
                if !ends_with_abs_return(out) {
                    out.extend(fin_stmts);
                }
            }
            JavaStmt::Throw { .. } => {
                out.extend(ctx.finally_stmts.iter().cloned());
                out.push(AbsStmt::ReturnErr("java_throw".to_string()));
            }
            JavaStmt::Return { value, .. } => {
                if let Some(v) = value {
                    lower_java_expr(
                        v,
                        env,
                        current_method,
                        shadowed,
                        local_types,
                        ctx,
                        binder,
                        cp_count,
                        out,
                    );
                }
                out.extend(ctx.finally_stmts.iter().cloned());
                out.push(AbsStmt::ReturnOk);
            }
            JavaStmt::Assert { cond, .. } => {
                let mut b2 = ExtCondBinder::new();
                if let Some(c) =
                    extract_java_cond(cond, env.field_map, shadowed, env.enum_variants, &mut b2)
                    && !cond_has_external_param(&c)
                {
                    out.push(AbsStmt::If {
                        cond: AbsCond::Not(Box::new(c)),
                        then_body: vec![AbsStmt::ReturnErr("assert_failed".to_string())],
                        else_body: Vec::new(),
                    });
                }
            }
            JavaStmt::Loop { body, .. } => {
                lower_java_stmts(
                    body,
                    env,
                    current_method,
                    shadowed,
                    local_types,
                    ctx,
                    binder,
                    cp_count,
                    out,
                );
            }
            JavaStmt::Branch { .. } => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lower_java_expr(
    expr: &JavaExpr,
    env: &JavaLowerEnv<'_>,
    current_method: Option<&str>,
    shadowed: &BTreeSet<String>,
    local_types: &BTreeMap<String, String>,
    ctx: &JavaTryCtx,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    match expr {
        JavaExpr::Assign { left, right, .. } => {
            lower_java_expr(
                right,
                env,
                current_method,
                shadowed,
                local_types,
                ctx,
                binder,
                cp_count,
                out,
            );
            if let Some(fname) = java_expr_field(left, env.field_map, shadowed)
                && let Some(fld) = env.field_map.get(&fname)
                && let Some(v) = java_rhs_for_field(right, fld, env.enum_variants)
            {
                out.push(AbsStmt::Assign {
                    ilvm_field: fld.ilvm_name.clone(),
                    expr: v,
                });
            }
        }
        JavaExpr::Call {
            line,
            receiver,
            method,
            args,
        } => {
            if java_call_is_blocking(
                receiver.as_deref(),
                method,
                args,
                env,
                shadowed,
                local_types,
            ) && *cp_count < MAX_CHECKPOINTS_PER_FLOW
            {
                *cp_count += 1;
                let mut on_error = ctx.catch_err_stmts.clone();
                on_error.extend(ctx.finally_stmts.iter().cloned());
                if !ends_with_abs_return(&on_error) {
                    on_error.push(AbsStmt::ReturnErr("java_io_err".to_string()));
                }
                let mut on_cancel = ctx.catch_interrupt_stmts.clone();
                on_cancel.extend(ctx.finally_stmts.iter().cloned());
                if !ends_with_abs_return(&on_cancel) {
                    on_cancel.push(AbsStmt::ReturnErr("interrupted".to_string()));
                }
                out.push(AbsStmt::IoCheckpoint {
                    line: *line,
                    reason: format!("java_{method}"),
                    on_error,
                    on_cancel,
                });
            }

            match receiver.as_deref() {
                None | Some(JavaExpr::This { .. }) => {
                    if current_method != Some(method.as_str())
                        && let Some(hstmts) = env.helpers.get(method.as_str())
                    {
                        let mut err_cl = ctx.catch_err_stmts.clone();
                        err_cl.extend(ctx.finally_stmts.iter().cloned());
                        let mut intr_cl = ctx.catch_interrupt_stmts.clone();
                        intr_cl.extend(ctx.finally_stmts.iter().cloned());
                        inline_helper_stmts_with_try_ctx(
                            hstmts,
                            binder,
                            cp_count,
                            &err_cl,
                            &intr_cl,
                            env.v06_enabled,
                            out,
                        );
                    }
                }
                Some(JavaExpr::Super { .. }) => {
                    if let Some(sstmts) = env.super_clears.get(method.as_str()) {
                        out.extend(sstmts.iter().cloned());
                    }
                }
                Some(r) => {
                    if let Some(fname) = java_expr_field(r, env.field_map, shadowed)
                        && let Some(fld) = env.field_map.get(&fname)
                    {
                        match method.as_str() {
                            "set" | "lazySet" | "getAndSet" => {
                                if let Some(a0) = args.first()
                                    && let Some(v) = java_rhs_for_field(a0, fld, env.enum_variants)
                                {
                                    out.push(AbsStmt::Assign {
                                        ilvm_field: fld.ilvm_name.clone(),
                                        expr: v,
                                    });
                                }
                            }
                            "compareAndSet" | "weakCompareAndSet" => {
                                if let Some(a1) = args.get(1)
                                    && let Some(v) = java_rhs_for_field(a1, fld, env.enum_variants)
                                {
                                    out.push(AbsStmt::Assign {
                                        ilvm_field: fld.ilvm_name.clone(),
                                        expr: v,
                                    });
                                }
                            }
                            "put" | "putIfAbsent" | "add" | "addAll" | "offer" | "push"
                            | "schedule" | "submit" | "execute" | "lock" | "acquire" => {
                                out.push(AbsStmt::Assign {
                                    ilvm_field: fld.ilvm_name.clone(),
                                    expr: "true".to_string(),
                                });
                            }
                            "clear" | "close" | "cancel" | "shutdown" | "shutdownNow"
                            | "dispose" | "destroy" | "abort" | "stop" | "release"
                            | "unlock" | "disconnect" => {
                                out.push(AbsStmt::Assign {
                                    ilvm_field: fld.ilvm_name.clone(),
                                    expr: "false".to_string(),
                                });
                            }
                            _ => {}
                        }
                    }
                }
            }
            for a in args {
                lower_java_expr(
                    a,
                    env,
                    current_method,
                    shadowed,
                    local_types,
                    ctx,
                    binder,
                    cp_count,
                    out,
                );
            }
        }
        _ => {}
    }
}

pub(super) fn collect_java_asserts_stmts(
    stmts: &[JavaStmt],
    field_map: &BTreeMap<String, ExtractedField>,
    shadowed: &BTreeSet<String>,
    enum_variants: &BTreeMap<(String, String), String>,
    in_inv_method: bool,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    for st in stmts {
        match st {
            JavaStmt::Block { stmts, .. } | JavaStmt::Synchronized { body: stmts, .. } => {
                collect_java_asserts_stmts(
                    stmts,
                    field_map,
                    shadowed,
                    enum_variants,
                    in_inv_method,
                    out,
                );
            }
            JavaStmt::Assert { line, cond } => {
                let mut binder = ExtCondBinder::new();
                if let Some(c) =
                    extract_java_cond(cond, field_map, shadowed, enum_variants, &mut binder)
                    && !cond_has_external_param(&c)
                {
                    out.push((c, *line, in_inv_method));
                }
            }
            JavaStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let pure_assert_then = !then_body.is_empty()
                    && else_body.is_empty()
                    && then_body.iter().all(|s| matches!(s, JavaStmt::Assert { .. }));
                if pure_assert_then {
                    let mut binder = ExtCondBinder::new();
                    if let Some(guard_cond) =
                        extract_java_cond(cond, field_map, shadowed, enum_variants, &mut binder)
                        && !cond_has_external_param(&guard_cond)
                    {
                        let mut inner = Vec::new();
                        collect_java_asserts_stmts(
                            then_body,
                            field_map,
                            shadowed,
                            enum_variants,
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
                        continue;
                    }
                }
                collect_java_asserts_stmts(
                    then_body,
                    field_map,
                    shadowed,
                    enum_variants,
                    in_inv_method,
                    out,
                );
                collect_java_asserts_stmts(
                    else_body,
                    field_map,
                    shadowed,
                    enum_variants,
                    in_inv_method,
                    out,
                );
            }
            _ => {}
        }
    }
}
