use std::collections::{BTreeMap, BTreeSet};

use crate::go_parser::{GoExpr, GoFile, GoFuncDecl, GoStmt, parse_go_file};
use crate::model::{Language, TypeStateMatrix};
use crate::workspace::{go_base_type_name, go_package_key, normalize_rel_path};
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
// Go AST -> Abstract FSM Extractor (`tree-sitter-go`)
// ---------------------------------------------------------------------------

pub(super) fn extract_go_fsm(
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
    let target_gf = parse_go_file(target_src)
        .map_err(|e| format!("failed to parse Go `{}`: {e}", matrix.file))?;
    let target_pkg = go_package_key(&target_norm, &target_gf.package);

    // Parse all Go files in the same package (supports split-file receiver methods & enums)
    let mut pkg_files: Vec<(String, &str, GoFile)> = Vec::new();
    let mut raw_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for &(p, s) in all_files {
        if !p.ends_with(".go") {
            continue;
        }
        let Ok(gf) = parse_go_file(s) else {
            continue;
        };
        if go_package_key(p, &gf.package) == target_pkg {
            for (en, vars) in &gf.enums {
                let entry = raw_enums.entry(en.clone()).or_default();
                for v in vars {
                    if !entry.contains(v) {
                        entry.push(v.clone());
                    }
                }
            }
            pkg_files.push((normalize_rel_path(p), s, gf));
        }
    }

    // Sanitize Go enum types & variants into valid PascalCase ILVM identifiers
    let mut ilvm_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut go_enum_variant_map: BTreeMap<String, (String, String)> = BTreeMap::new();
    let mut go_enum_name_map: BTreeMap<String, String> = BTreeMap::new();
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
            go_enum_variant_map.insert(rv.clone(), (ename.clone(), cv.clone()));
            clean_vars.push(cv);
        }
        go_enum_name_map.insert(raw_ename.clone(), ename.clone());
        ilvm_enums.insert(ename, clean_vars);
    }

    // Find target struct declaration + embedded/wrapper structs
    let mut struct_span: Option<(usize, usize)> = None;
    let mut extra_enum_fields: Vec<(String, String)> = Vec::new();
    let mut embedded_types: Vec<String> = Vec::new();
    let mut wrapper_fields: BTreeSet<String> = BTreeSet::new();
    let mut pkg_struct_names: BTreeSet<String> = BTreeSet::new();
    for (_, _, gf) in &pkg_files {
        for st in &gf.structs {
            pkg_struct_names.insert(st.name.clone());
        }
    }
    for (p, _, gf) in &pkg_files {
        if *p != target_norm {
            continue;
        }
        for st in &gf.structs {
            if st.name != matrix.type_name {
                continue;
            }
            struct_span = Some((st.line, st.end_line));
            for f in &st.fields {
                if let Some(ref fname) = f.name {
                    let base = go_base_type_name(&f.ty);
                    if let Some(ename) = go_enum_name_map.get(&base) {
                        extra_enum_fields.push((fname.clone(), ename.clone()));
                    } else if pkg_struct_names.contains(&base) && base != st.name {
                        wrapper_fields.insert(fname.clone());
                    }
                } else {
                    let base = go_base_type_name(&f.ty);
                    if !base.is_empty() {
                        embedded_types.push(base);
                    }
                }
            }
        }
    }

    let mut fields = build_extracted_fields(&matrix.state_fields, &ilvm_enums, &extra_enum_fields);
    let sync_analysis_opt = if sync_fsm_enabled {
        let pkg_struct_decls: BTreeMap<String, &crate::go_parser::GoStructDecl> = pkg_files
            .iter()
            .flat_map(|(_, _, gf)| gf.structs.iter().map(|s| (s.name.clone(), s)))
            .collect();
        let target_st = pkg_files.iter().find_map(|(p, _, gf)| {
            if *p == target_norm {
                gf.structs.iter().find(|s| s.name == matrix.type_name)
            } else {
                None
            }
        });
        target_st.map(|st| {
            let meths: Vec<(String, &GoFuncDecl)> = pkg_files
                .iter()
                .flat_map(|(p, _, gf)| {
                    gf.funcs
                        .iter()
                        .filter(|f| {
                            f.receiver
                                .as_ref()
                                .is_some_and(|r| r.type_name == matrix.type_name)
                        })
                        .map(move |f| (p.clone(), f))
                })
                .collect();
            crate::sync_fsm::analyze_go_struct_sync(
                st,
                &matrix.file,
                &pkg_struct_decls,
                &meths,
                lock_set_enabled,
            )
        })
    } else {
        None
    };
    let has_sync_fsm = sync_analysis_opt
        .as_ref()
        .is_some_and(|a| a.has_any_closable_chan_or_lock_ops());
    if fields.is_empty() && !has_sync_fsm {
        return Err(format!(
            "Go struct `{}` has no extractable finite state fields",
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

    // Find constructor `New<Type>(...)` in package & extract initial field overrides
    let mut ctor_name: Option<String> = None;
    let mut ctor_params: Vec<ExtractedParam> = Vec::new();
    let mut init_overrides: BTreeMap<String, String> = BTreeMap::new();
    let expected_ctor = format!("New{}", matrix.type_name);
    for (_, _, gf) in &pkg_files {
        for func in &gf.funcs {
            if func.receiver.is_some() {
                continue;
            }
            let returns_target = func
                .return_types
                .first()
                .is_some_and(|r| go_base_type_name(r) == matrix.type_name);
            if func.name == expected_ctor || (ctor_name.is_none() && returns_target && func.name.starts_with("New")) {
                ctor_name = Some(func.name.clone());
                ctor_params = func
                    .params
                    .iter()
                    .enumerate()
                    .map(|(idx, p)| ExtractedParam {
                        name: if p.name.is_empty() {
                            format!("arg{idx}")
                        } else {
                            p.name.clone()
                        },
                        ty: p.ty.clone(),
                        has_default: false,
                    })
                    .collect();
                extract_go_ctor_inits(
                    &func.body,
                    &matrix.type_name,
                    &field_map,
                    &go_enum_variant_map,
                    &mut init_overrides,
                );
            }
        }
    }

    // Collect embedded ancestor teardown helpers
    let mut embedded_clears: BTreeMap<String, Vec<AbsStmt>> = BTreeMap::new();
    for emb in &embedded_types {
        for (_, _, gf) in &pkg_files {
            for func in &gf.funcs {
                let Some(ref recv) = func.receiver else {
                    continue;
                };
                if recv.type_name != *emb {
                    continue;
                }
                let rvar = recv.var_name.as_deref().unwrap_or("");
                if rvar.is_empty() {
                    continue;
                }
                let mut binder = ExtCondBinder::new();
                let mut cp_count = 0usize;
                let mut abs = Vec::new();
                let env = GoLowerEnv {
                    recv: rvar,
                    field_map: &field_map,
                    wrapper_fields: &wrapper_fields,
                    enum_variants: &go_enum_variant_map,
                    helpers: &BTreeMap::new(),
                    embedded_clears: &BTreeMap::new(),
                    returns_error: func.return_types.last().is_some_and(|t| t.trim() == "error"),
                    v06_enabled,
                };
                lower_go_stmts(&func.body, &env, Some(&func.name), &mut Vec::new(), &mut binder, &mut cp_count, &mut abs);
                let abs = prune_noop_stmts(abs);
                if has_effect_or_assign(&abs) {
                    embedded_clears.insert(func.name.clone(), abs);
                }
            }
        }
    }

    // Gather all receiver methods for `matrix.type_name` across package files
    let mut target_methods: Vec<(&str, &GoFuncDecl)> = Vec::new();
    for (_, src, gf) in &pkg_files {
        for func in &gf.funcs {
            if func
                .receiver
                .as_ref()
                .is_some_and(|r| r.type_name == matrix.type_name)
            {
                target_methods.push((src, func));
            }
        }
    }

    // Pre-lower unexported helper receiver methods (2 passes) for inlining into callers
    let mut go_helpers: BTreeMap<String, Vec<AbsStmt>> = BTreeMap::new();
    for _pass in 0..2 {
        let snapshot = go_helpers.clone();
        for &(_, func) in &target_methods {
            let is_unexported = func
                .name
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_lowercase());
            let is_td = matrix_methods
                .get(func.name.as_str())
                .is_some_and(|m| m.is_teardown);
            if !is_unexported && !is_td {
                continue;
            }
            let rvar = func
                .receiver
                .as_ref()
                .and_then(|r| r.var_name.as_deref())
                .unwrap_or("");
            if rvar.is_empty() {
                continue;
            }
            let env = GoLowerEnv {
                recv: rvar,
                field_map: &field_map,
                wrapper_fields: &wrapper_fields,
                enum_variants: &go_enum_variant_map,
                helpers: &snapshot,
                embedded_clears: &embedded_clears,
                returns_error: func.return_types.last().is_some_and(|t| t.trim() == "error"),
                v06_enabled,
            };
            let mut binder = ExtCondBinder::new();
            let mut cp_count = 0usize;
            let mut abs = Vec::new();
            let mut defers = Vec::new();
            lower_go_stmts(&func.body, &env, Some(&func.name), &mut defers, &mut binder, &mut cp_count, &mut abs);
            append_go_defers_lifo(&defers, &mut abs);
            let abs = prune_noop_stmts(abs);
            if has_effect_or_assign(&abs) {
                go_helpers.insert(func.name.clone(), abs);
            }
        }
    }

    let mut flows = Vec::new();
    let mut has_teardown = false;
    let mut used_flow_names = BTreeSet::new();

    for &(_, func) in &target_methods {
        let rvar = func
            .receiver
            .as_ref()
            .and_then(|r| r.var_name.as_deref())
            .unwrap_or("");
        if rvar.is_empty() {
            continue;
        }
        let returns_error = func.return_types.last().is_some_and(|t| t.trim() == "error");
        let env = GoLowerEnv {
            recv: rvar,
            field_map: &field_map,
            wrapper_fields: &wrapper_fields,
            enum_variants: &go_enum_variant_map,
            helpers: &go_helpers,
            embedded_clears: &embedded_clears,
            returns_error,
            v06_enabled,
        };
        let mut binder = ExtCondBinder::new();
        let mut cp_count = 0usize;
        let mut abs = Vec::new();
        let mut defers = Vec::new();
        lower_go_stmts(
            &func.body,
            &env,
            Some(&func.name),
            &mut defers,
            &mut binder,
            &mut cp_count,
            &mut abs,
        );
        if !ends_with_abs_return(&abs) {
            append_go_defers_lifo(&defers, &mut abs);
        }
        let abs = linearize_branch_checkpoints(&prune_noop_stmts(abs));
        if !has_effect_or_assign(&abs) {
            continue;
        }

        let is_teardown = matrix_methods
            .get(func.name.as_str())
            .is_some_and(|m| m.is_teardown)
            || is_structural_teardown_body(&abs, &fields);
        if is_teardown {
            has_teardown = true;
        }

        let mut ilvm_name = sanitize_lower_ident(&func.name, "op");
        let base_n = ilvm_name.clone();
        let mut suffix = 2usize;
        while !used_flow_names.insert(ilvm_name.clone()) {
            ilvm_name = format!("{base_n}_{suffix}");
            suffix += 1;
        }
        let ext_params = retain_used_ext_params(&abs, binder.params);
        let is_async = contains_checkpoint(&abs);
        let params: Vec<ExtractedParam> = func
            .params
            .iter()
            .enumerate()
            .map(|(idx, p)| ExtractedParam {
                name: if p.name.is_empty() {
                    format!("arg{idx}")
                } else {
                    p.name.clone()
                },
                ty: p.ty.clone(),
                has_default: false,
            })
            .collect();

        flows.push(ExtractedFlow {
            source_name: func.name.clone(),
            ilvm_name,
            line: func.line,
            is_async,
            is_teardown,
            is_drop: false,
            is_mut_self: func.receiver.as_ref().is_some_and(|r| r.is_ptr),
            consumes_self: false,
            consumes_self_terminally: false,
            returns_result: returns_error,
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

    // Collect `@ilvm-invariant` & `@ilvm-eventually` annotations across struct + receiver method spans
    let mut user_invariants: Vec<ExtractedInvariant> = Vec::new();
    let mut user_liveness: Vec<ExtractedLiveness> = Vec::new();
    let mut used_inv_ids: BTreeSet<String> = BTreeSet::new();
    let mut seen_inv_exprs: BTreeSet<String> = BTreeSet::new();
    let mut inv_seq = 1usize;
    let mut live_seq = 1usize;

    for (p, src, gf) in &pkg_files {
        let mut spans = Vec::new();
        if *p == target_norm
            && let Some(sp) = struct_span
        {
            spans.push(sp);
        }
        for func in &gf.funcs {
            if func
                .receiver
                .as_ref()
                .is_some_and(|r| r.type_name == matrix.type_name)
            {
                spans.push((func.line, func.end_line));
            }
        }
        if !spans.is_empty() {
            collect_annotation_invariants(
                src,
                &spans,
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
        }
    }

    // Mine sound relational panic-guards (`if cond { panic(...) }` -> `!cond`)
    let mut assert_seq = 1usize;
    for &(_, func) in &target_methods {
        let rvar = func
            .receiver
            .as_ref()
            .and_then(|r| r.var_name.as_deref())
            .unwrap_or("");
        if rvar.is_empty() {
            continue;
        }
        let in_inv_method = func.name.to_ascii_lowercase().contains("invariant");
        let mut mined = Vec::new();
        collect_go_asserts_stmts(
            &func.body,
            rvar,
            &field_map,
            &wrapper_fields,
            &go_enum_variant_map,
            in_inv_method,
            &mut mined,
        );
        for (cond, line, in_inv) in mined {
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
    }

    flows.truncate(MAX_FLOWS_PER_TYPE);
    let mut fsm = ExtractedFsm {
        file: matrix.file.clone(),
        line: matrix.line,
        language: Language::Go,
        type_name: matrix.type_name.clone(),
        module_name: to_snake_module(&matrix.type_name),
        enums: ilvm_enums,
        fields,
        has_teardown,
        ctor_name,
        ctor_params: ctor_params.clone(),
        is_default_constructible: ctor_params.is_empty(),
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
            "Go struct `{}` has no extractable finite state fields",
            matrix.type_name
        ));
    }
    Ok(fsm)
}

pub(super) struct GoLowerEnv<'a> {
    pub(super) recv: &'a str,
    pub(super) field_map: &'a BTreeMap<String, ExtractedField>,
    pub(super) wrapper_fields: &'a BTreeSet<String>,
    pub(super) enum_variants: &'a BTreeMap<String, (String, String)>,
    pub(super) helpers: &'a BTreeMap<String, Vec<AbsStmt>>,
    pub(super) embedded_clears: &'a BTreeMap<String, Vec<AbsStmt>>,
    pub(super) returns_error: bool,
    pub(super) v06_enabled: bool,
}

pub(super) fn go_expr_recv_field(
    expr: &GoExpr,
    recv: &str,
    wrapper_fields: &BTreeSet<String>,
) -> Option<String> {
    match expr {
        GoExpr::Selector { base, field, .. } => match base.as_ref() {
            GoExpr::Ident { name, .. } if name == recv => Some(field.clone()),
            GoExpr::Selector {
                base: inner,
                field: mid,
                ..
            } if matches!(inner.as_ref(), GoExpr::Ident { name, .. } if name == recv)
                && wrapper_fields.contains(mid) =>
            {
                Some(field.clone())
            }
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn go_rhs_for_field(
    expr: &GoExpr,
    fld: &ExtractedField,
    enum_variants: &BTreeMap<String, (String, String)>,
) -> Option<String> {
    match &fld.domain {
        ExtractedFieldDomain::Bool => match expr {
            GoExpr::Bool { value, .. } => Some(value.to_string()),
            _ => None,
        },
        ExtractedFieldDomain::Enum { enum_name, .. } => {
            let ident = match expr {
                GoExpr::Ident { name, .. } => Some(name.as_str()),
                GoExpr::Selector { field, .. } => Some(field.as_str()),
                _ => None,
            }?;
            enum_variants
                .get(ident)
                .filter(|(en, _)| en == enum_name)
                .map(|(_, v)| v.clone())
        }
        ExtractedFieldDomain::Presence => match expr {
            GoExpr::Nil { .. } => Some("false".to_string()),
            GoExpr::Bool { value, .. } => Some(value.to_string()),
            _ => Some("true".to_string()),
        },
        ExtractedFieldDomain::Occupancy => match expr {
            GoExpr::Nil { .. } => Some("false".to_string()),
            GoExpr::CompositeLit { fields, .. } => {
                Some(if fields.is_empty() { "false" } else { "true" }.to_string())
            }
            GoExpr::Call { callee, .. }
                if matches!(callee.as_ref(), GoExpr::Ident { name, .. } if name == "make") =>
            {
                Some("false".to_string())
            }
            GoExpr::Call { callee, .. }
                if matches!(callee.as_ref(), GoExpr::Ident { name, .. } if name == "append") =>
            {
                Some("true".to_string())
            }
            GoExpr::Slice {
                low: None,
                high: Some(h),
                ..
            } if matches!(h.as_ref(), GoExpr::Int { raw, .. } if raw == "0") => {
                Some("false".to_string())
            }
            _ => None,
        },
    }
}

pub(super) fn extract_go_ctor_inits(
    stmts: &[GoStmt],
    type_name: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    enum_variants: &BTreeMap<String, (String, String)>,
    out: &mut BTreeMap<String, String>,
) {
    for st in stmts {
        match st {
            GoStmt::Return { values, .. } => {
                for v in values {
                    let inner = match v {
                        GoExpr::Unary { op, expr, .. } if op == "&" => expr.as_ref(),
                        other => other,
                    };
                    if let GoExpr::CompositeLit { ty, fields, .. } = inner
                        && go_base_type_name(ty) == type_name
                    {
                        for (k, val) in fields {
                            if let Some(fname) = k
                                && let Some(fld) = field_map.get(fname)
                                && let Some(vstr) = go_rhs_for_field(val, fld, enum_variants)
                            {
                                out.insert(fname.clone(), vstr);
                            }
                        }
                    }
                }
            }
            GoStmt::Block { stmts, .. } => {
                extract_go_ctor_inits(stmts, type_name, field_map, enum_variants, out);
            }
            _ => {}
        }
    }
}

pub(super) fn append_go_defers_lifo(defers: &[Vec<AbsStmt>], out: &mut Vec<AbsStmt>) {
    for d in defers.iter().rev() {
        out.extend(d.iter().cloned());
    }
}

pub(super) fn extract_go_cond(
    expr: &GoExpr,
    recv: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    enum_variants: &BTreeMap<String, (String, String)>,
    binder: &mut ExtCondBinder,
) -> Option<AbsCond> {
    match expr {
        GoExpr::Unary { op, expr: inner, .. } if op == "!" => {
            let sub = extract_go_cond(inner, recv, field_map, wrapper_fields, enum_variants, binder)?;
            Some(AbsCond::Not(Box::new(sub)))
        }
        GoExpr::Binary {
            op, left, right, ..
        } if op == "&&" || op == "||" => {
            let l = extract_go_cond(left, recv, field_map, wrapper_fields, enum_variants, binder)?;
            let r = extract_go_cond(right, recv, field_map, wrapper_fields, enum_variants, binder)?;
            if op == "&&" {
                Some(AbsCond::And(Box::new(l), Box::new(r)))
            } else {
                Some(AbsCond::Or(Box::new(l), Box::new(r)))
            }
        }
        GoExpr::Binary {
            op, left, right, ..
        } if op == "==" || op == "!=" => {
            let is_eq = op == "==";
            // `len(s.pending) == 0` / `len(s.pending) != 0`
            if let GoExpr::Call { callee, args, .. } = left.as_ref()
                && matches!(callee.as_ref(), GoExpr::Ident { name, .. } if name == "len")
                && let Some(arg0) = args.first()
                && let Some(fname) = go_expr_recv_field(arg0, recv, wrapper_fields)
                && let Some(fld) = field_map.get(&fname)
                && matches!(right.as_ref(), GoExpr::Int { raw, .. } if raw == "0")
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: !is_eq,
                });
            }
            if let Some(fname) = go_expr_recv_field(left, recv, wrapper_fields)
                && let Some(fld) = field_map.get(&fname)
            {
                if let ExtractedFieldDomain::Enum { .. } = &fld.domain
                    && let Some(v) = go_rhs_for_field(right, fld, enum_variants)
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
                if let Some(v) = go_rhs_for_field(right, fld, enum_variants) {
                    let expected = v == "true";
                    return Some(AbsCond::FieldBool {
                        ilvm_field: fld.ilvm_name.clone(),
                        expected: if is_eq { expected } else { !expected },
                    });
                }
            }
            binder.bind(expr.compact_text())
        }
        GoExpr::Binary {
            op, left, right, ..
        } if op == ">" || op == ">=" => {
            // `len(s.pending) > 0`
            if let GoExpr::Call { callee, args, .. } = left.as_ref()
                && matches!(callee.as_ref(), GoExpr::Ident { name, .. } if name == "len")
                && let Some(arg0) = args.first()
                && let Some(fname) = go_expr_recv_field(arg0, recv, wrapper_fields)
                && let Some(fld) = field_map.get(&fname)
                && matches!(right.as_ref(), GoExpr::Int { raw, .. } if raw == "0" || raw == "1")
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: true,
                });
            }
            binder.bind(expr.compact_text())
        }
        GoExpr::Call { callee, .. } => {
            // `s.closed.Load()`
            if let GoExpr::Selector { base, field, .. } = callee.as_ref()
                && field == "Load"
                && let Some(fname) = go_expr_recv_field(base, recv, wrapper_fields)
                && let Some(fld) = field_map.get(&fname)
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: true,
                });
            }
            binder.bind(expr.compact_text())
        }
        _ => {
            if let Some(fname) = go_expr_recv_field(expr, recv, wrapper_fields)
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

pub(super) fn go_cond_is_err_not_nil(cond: &GoExpr, err_var: Option<&str>) -> bool {
    if let GoExpr::Binary {
        op, left, right, ..
    } = cond
        && op == "!="
        && matches!(right.as_ref(), GoExpr::Nil { .. })
        && let GoExpr::Ident { name, .. } = left.as_ref()
    {
        if let Some(ev) = err_var {
            return name == ev;
        }
        return name == "err" || name.ends_with("Err");
    }
    false
}

pub(super) fn lower_go_stmts(
    stmts: &[GoStmt],
    env: &GoLowerEnv<'_>,
    current_method: Option<&str>,
    defers: &mut Vec<Vec<AbsStmt>>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    let mut last_call_err_var: Option<(String, usize)> = None;
    for stmt in stmts {
        match stmt {
            GoStmt::Block { stmts, .. } => {
                lower_go_stmts(stmts, env, current_method, defers, binder, cp_count, out);
            }
            GoStmt::Defer { call, .. } => {
                let mut d_stmts = Vec::new();
                if let GoExpr::Call { callee, args, .. } = call {
                    if let GoExpr::FuncLit { body, .. } = callee.as_ref() {
                        let mut dummy_defers = Vec::new();
                        lower_go_stmts(
                            body,
                            env,
                            current_method,
                            &mut dummy_defers,
                            binder,
                            cp_count,
                            &mut d_stmts,
                        );
                    } else {
                        lower_go_call(callee, args, env, current_method, binder, &mut d_stmts);
                    }
                }
                if !d_stmts.is_empty() {
                    defers.push(d_stmts);
                }
            }
            GoStmt::ShortVarDecl { line, lhs, rhs } => {
                for r in rhs {
                    lower_go_expr_side_effects(r, env, current_method, binder, out);
                }
                if rhs.iter().any(|r| matches!(r, GoExpr::Call { .. }))
                    && let Some(last_name) = lhs.last()
                    && last_name != "_"
                {
                    last_call_err_var = Some((last_name.clone(), *line));
                }
            }
            GoStmt::Assign { line, lhs, rhs, .. } => {
                for r in rhs {
                    lower_go_expr_side_effects(r, env, current_method, binder, out);
                }
                for (idx, target) in lhs.iter().enumerate() {
                    let r_opt = rhs.get(idx);
                    if let GoExpr::Index { base, .. } = target
                        && let Some(fname) = go_expr_recv_field(base, env.recv, env.wrapper_fields)
                        && let Some(fld) = env.field_map.get(&fname)
                    {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "true".to_string(),
                        });
                        continue;
                    }
                    if let Some(fname) = go_expr_recv_field(target, env.recv, env.wrapper_fields)
                        && let Some(fld) = env.field_map.get(&fname)
                        && let Some(rhs_expr) = r_opt
                        && let Some(val) = go_rhs_for_field(rhs_expr, fld, env.enum_variants)
                    {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: val,
                        });
                    }
                }
                if rhs.iter().any(|r| matches!(r, GoExpr::Call { .. }))
                    && let Some(GoExpr::Ident { name, .. }) = lhs.last()
                    && name != "_"
                {
                    last_call_err_var = Some((name.clone(), *line));
                }
            }
            GoStmt::Expr { expr, .. } => {
                lower_go_expr_side_effects(expr, env, current_method, binder, out);
            }
            GoStmt::If {
                line,
                init,
                cond,
                then_body,
                else_body,
            } => {
                let mut init_err_var: Option<String> = None;
                if let Some(ist) = init {
                    match ist.as_ref() {
                        GoStmt::ShortVarDecl { lhs, rhs, .. } => {
                            for r in rhs {
                                lower_go_expr_side_effects(r, env, current_method, binder, out);
                            }
                            if rhs.iter().any(|r| matches!(r, GoExpr::Call { .. })) {
                                init_err_var = lhs.last().cloned();
                            }
                        }
                        other => {
                            lower_go_stmts(
                                std::slice::from_ref(other),
                                env,
                                current_method,
                                defers,
                                binder,
                                cp_count,
                                out,
                            );
                        }
                    }
                }

                // Impure Go error-check idiom: `if err := doIO(); err != nil { ... }` or preceding `err := doIO(); if err != nil { ... }`
                let err_candidate = init_err_var
                    .as_deref()
                    .or_else(|| last_call_err_var.as_ref().map(|(n, _)| n.as_str()));
                if go_cond_is_err_not_nil(cond, err_candidate) && *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                    *cp_count += 1;
                    let mut on_error = Vec::new();
                    let mut err_defers = defers.clone();
                    lower_go_stmts(
                        then_body,
                        env,
                        current_method,
                        &mut err_defers,
                        binder,
                        cp_count,
                        &mut on_error,
                    );
                    if !ends_with_abs_return(&on_error) {
                        append_go_defers_lifo(&err_defers, &mut on_error);
                        on_error.push(AbsStmt::ReturnErr("go_err".to_string()));
                    }
                    // In Go, context cancellation / timeouts return `err != nil` and execute the
                    // same `if err != nil` handler (Go has no Rust-style silent Future::drop).
                    let on_cancel = on_error.clone();
                    out.push(AbsStmt::IoCheckpoint {
                        line: *line,
                        reason: "go_io_err".to_string(),
                        on_error,
                        on_cancel,
                    });
                    if !else_body.is_empty() {
                        lower_go_stmts(else_body, env, current_method, defers, binder, cp_count, out);
                    }
                    last_call_err_var = None;
                    continue;
                }

                let mut t_out = Vec::new();
                let mut t_defers = defers.clone();
                lower_go_stmts(
                    then_body,
                    env,
                    current_method,
                    &mut t_defers,
                    binder,
                    cp_count,
                    &mut t_out,
                );
                let mut e_out = Vec::new();
                let mut e_defers = defers.clone();
                lower_go_stmts(
                    else_body,
                    env,
                    current_method,
                    &mut e_defers,
                    binder,
                    cp_count,
                    &mut e_out,
                );
                if t_out.is_empty() && e_out.is_empty() {
                    continue;
                }
                if let Some(c) = extract_go_cond(
                    cond,
                    env.recv,
                    env.field_map,
                    env.wrapper_fields,
                    env.enum_variants,
                    binder,
                ) && branch_is_meaningful(&c, &t_out, &e_out)
                {
                    out.push(AbsStmt::If {
                        cond: c,
                        then_body: t_out,
                        else_body: e_out,
                    });
                }
            }
            GoStmt::Switch {
                init, tag, cases, ..
            } => {
                if let Some(ist) = init {
                    lower_go_stmts(
                        std::slice::from_ref(ist.as_ref()),
                        env,
                        current_method,
                        defers,
                        binder,
                        cp_count,
                        out,
                    );
                }
                if let Some(tag_expr) = tag
                    && let Some(fname) = go_expr_recv_field(tag_expr, env.recv, env.wrapper_fields)
                    && let Some(fld) = env.field_map.get(&fname)
                {
                    let mut chain: Vec<AbsStmt> = Vec::new();
                    for clause in cases.iter().rev() {
                        let mut c_out = Vec::new();
                        let mut c_defers = defers.clone();
                        lower_go_stmts(
                            &clause.body,
                            env,
                            current_method,
                            &mut c_defers,
                            binder,
                            cp_count,
                            &mut c_out,
                        );
                        if clause.is_default {
                            chain = c_out;
                        } else {
                            let mut combined_cond: Option<AbsCond> = None;
                            for ce in &clause.exprs {
                                let part = match &fld.domain {
                                    ExtractedFieldDomain::Enum { .. } => {
                                        go_rhs_for_field(ce, fld, env.enum_variants).map(|v| {
                                            AbsCond::FieldEnumEq {
                                                ilvm_field: fld.ilvm_name.clone(),
                                                variant: v,
                                            }
                                        })
                                    }
                                    _ => go_rhs_for_field(ce, fld, env.enum_variants).map(|v| {
                                        AbsCond::FieldBool {
                                            ilvm_field: fld.ilvm_name.clone(),
                                            expected: v == "true",
                                        }
                                    }),
                                };
                                if let Some(p) = part {
                                    combined_cond = Some(match combined_cond {
                                        Some(prev) => AbsCond::Or(Box::new(prev), Box::new(p)),
                                        None => p,
                                    });
                                }
                            }
                            if let Some(cc) = combined_cond {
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
            GoStmt::Select { line, cases } => {
                // By Go Language Specification, a `select` with a `default:` arm is strictly
                // non-blocking (cannot suspend or be cancelled mid-wait). Lower it as a pure
                // synchronous conditional branch rather than a phantom blocking I/O checkpoint.
                let has_default = cases.iter().any(|c| c.is_default);
                if has_default {
                    let mut case_body = Vec::new();
                    let mut def_body = Vec::new();
                    for c in cases {
                        if c.is_default {
                            let mut dd = defers.clone();
                            lower_go_stmts(
                                &c.body,
                                env,
                                current_method,
                                &mut dd,
                                binder,
                                cp_count,
                                &mut def_body,
                            );
                        } else if case_body.is_empty() {
                            let mut cd = defers.clone();
                            lower_go_stmts(
                                &c.body,
                                env,
                                current_method,
                                &mut cd,
                                binder,
                                cp_count,
                                &mut case_body,
                            );
                        }
                    }
                    if let Some(cond) = binder.bind(format!("go_select_ready_L{line}"))
                        && branch_is_meaningful(&cond, &case_body, &def_body)
                    {
                        out.push(AbsStmt::If {
                            cond,
                            then_body: case_body,
                            else_body: def_body,
                        });
                    }
                } else if *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                    *cp_count += 1;
                    let mut on_cancel = Vec::new();
                    let mut ok_body = Vec::new();
                    for c in cases {
                        let is_cancel_case = c.comm.as_deref().is_some_and(|st| match st {
                            GoStmt::Expr { expr, .. } => expr.compact_text().contains(".Done()"),
                            GoStmt::ShortVarDecl { rhs, .. } | GoStmt::Assign { rhs, .. } => {
                                rhs.iter().any(|r| r.compact_text().contains(".Done()"))
                            }
                            _ => false,
                        });
                        if is_cancel_case {
                            let mut cd = defers.clone();
                            lower_go_stmts(
                                &c.body,
                                env,
                                current_method,
                                &mut cd,
                                binder,
                                cp_count,
                                &mut on_cancel,
                            );
                            if !ends_with_abs_return(&on_cancel) {
                                append_go_defers_lifo(&cd, &mut on_cancel);
                                on_cancel.push(AbsStmt::ReturnErr("ctx_cancelled".to_string()));
                            }
                        } else if ok_body.is_empty() {
                            let mut od = defers.clone();
                            lower_go_stmts(
                                &c.body,
                                env,
                                current_method,
                                &mut od,
                                binder,
                                cp_count,
                                &mut ok_body,
                            );
                        }
                    }
                    if on_cancel.is_empty() {
                        append_go_defers_lifo(defers, &mut on_cancel);
                        on_cancel.push(AbsStmt::ReturnErr("select_cancelled".to_string()));
                    }
                    let on_error = on_cancel.clone();
                    out.push(AbsStmt::IoCheckpoint {
                        line: *line,
                        reason: "go_select".to_string(),
                        on_error,
                        on_cancel,
                    });
                    out.extend(ok_body);
                }
            }
            GoStmt::Return { values, .. } => {
                append_go_defers_lifo(defers, out);
                let is_err = env.returns_error
                    && values
                        .last()
                        .is_some_and(|v| !matches!(v, GoExpr::Nil { .. }));
                if is_err {
                    out.push(AbsStmt::ReturnErr("go_err".to_string()));
                } else {
                    out.push(AbsStmt::ReturnOk);
                }
            }
            GoStmt::For { body, .. } => {
                lower_go_stmts(body, env, current_method, defers, binder, cp_count, out);
            }
            _ => {}
        }
    }
}

pub(super) fn lower_go_expr_side_effects(
    expr: &GoExpr,
    env: &GoLowerEnv<'_>,
    current_method: Option<&str>,
    binder: &mut ExtCondBinder,
    out: &mut Vec<AbsStmt>,
) {
    if let GoExpr::Call { callee, args, .. } = expr {
        lower_go_call(callee, args, env, current_method, binder, out);
    }
}

pub(super) fn lower_go_call(
    callee: &GoExpr,
    args: &[GoExpr],
    env: &GoLowerEnv<'_>,
    current_method: Option<&str>,
    binder: &mut ExtCondBinder,
    out: &mut Vec<AbsStmt>,
) {
    if let GoExpr::Ident { name, .. } = callee {
        if matches!(name.as_str(), "clear" | "close")
            && let Some(arg0) = args.first()
            && let Some(fname) = go_expr_recv_field(arg0, env.recv, env.wrapper_fields)
            && let Some(fld) = env.field_map.get(&fname)
        {
            out.push(AbsStmt::Assign {
                ilvm_field: fld.ilvm_name.clone(),
                expr: "false".to_string(),
            });
            return;
        }
        return;
    }
    if let GoExpr::Selector { base, field, .. } = callee {
        // Direct call on receiver: `s.helper()` or `s.cancel()` (CancelFunc field)
        if matches!(base.as_ref(), GoExpr::Ident { name, .. } if name == env.recv) {
            if let Some(fld) = env.field_map.get(field) {
                out.push(AbsStmt::Assign {
                    ilvm_field: fld.ilvm_name.clone(),
                    expr: "false".to_string(),
                });
                return;
            }
            if current_method != Some(field.as_str()) {
                if let Some(hstmts) = env.helpers.get(field.as_str()) {
                    let mut helper_cp = 0usize;
                    inline_helper_stmts_with_try_ctx(
                        hstmts,
                        binder,
                        &mut helper_cp,
                        &[],
                        &[],
                        env.v06_enabled,
                        out,
                    );
                    return;
                }
                if let Some(estmts) = env.embedded_clears.get(field.as_str()) {
                    out.extend(estmts.iter().cloned());
                    return;
                }
            }
        }
        // Embedded struct method call: `s.Base.Close()`
        if let GoExpr::Selector {
            base: inner,
            field: mid,
            ..
        } = base.as_ref()
            && matches!(inner.as_ref(), GoExpr::Ident { name, .. } if name == env.recv)
            && !env.field_map.contains_key(mid)
            && let Some(estmts) = env.embedded_clears.get(field.as_str())
        {
            out.extend(estmts.iter().cloned());
            return;
        }
        // Tracked field method calls (`s.flag.Store(true)`, `s.timer.Stop()`, `s.conn.Close()`)
        if let Some(fname) = go_expr_recv_field(base, env.recv, env.wrapper_fields)
            && let Some(fld) = env.field_map.get(&fname)
        {
            match field.as_str() {
                "Store" | "Swap" => {
                    if let Some(a0) = args.first()
                        && let Some(v) = go_rhs_for_field(a0, fld, env.enum_variants)
                    {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: v,
                        });
                    }
                }
                "CompareAndSwap" => {
                    if let Some(a1) = args.get(1)
                        && let Some(v) = go_rhs_for_field(a1, fld, env.enum_variants)
                    {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: v,
                        });
                    }
                }
                "Close" | "Stop" | "Cancel" | "Shutdown" | "Destroy" | "Release" | "Dispose"
                | "Abort" => {
                    out.push(AbsStmt::Assign {
                        ilvm_field: fld.ilvm_name.clone(),
                        expr: "false".to_string(),
                    });
                }
                "Reset" => {
                    out.push(AbsStmt::Assign {
                        ilvm_field: fld.ilvm_name.clone(),
                        expr: "true".to_string(),
                    });
                }
                _ => {}
            }
        }
    }
}

pub(super) fn collect_go_asserts_stmts(
    stmts: &[GoStmt],
    recv: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    enum_variants: &BTreeMap<String, (String, String)>,
    in_inv_method: bool,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    for st in stmts {
        match st {
            GoStmt::Block { stmts, .. } => {
                collect_go_asserts_stmts(
                    stmts,
                    recv,
                    field_map,
                    wrapper_fields,
                    enum_variants,
                    in_inv_method,
                    out,
                );
            }
            GoStmt::If {
                line,
                cond,
                then_body,
                else_body,
                ..
            } => {
                // Pattern: `if <bad_cond> { panic("...") }` -> invariant `!(<bad_cond>)`
                let is_pure_panic = then_body.len() == 1
                    && else_body.is_empty()
                    && matches!(
                        &then_body[0],
                        GoStmt::Expr {
                            expr: GoExpr::Call { callee, .. },
                            ..
                        } if matches!(callee.as_ref(), GoExpr::Ident { name, .. } if name == "panic")
                    );
                if is_pure_panic {
                    let mut binder = ExtCondBinder::new();
                    if let Some(c) = extract_go_cond(
                        cond,
                        recv,
                        field_map,
                        wrapper_fields,
                        enum_variants,
                        &mut binder,
                    ) && !cond_has_external_param(&c)
                    {
                        out.push((AbsCond::Not(Box::new(c)), *line, in_inv_method));
                    }
                } else {
                    collect_go_asserts_stmts(
                        then_body,
                        recv,
                        field_map,
                        wrapper_fields,
                        enum_variants,
                        in_inv_method,
                        out,
                    );
                    collect_go_asserts_stmts(
                        else_body,
                        recv,
                        field_map,
                        wrapper_fields,
                        enum_variants,
                        in_inv_method,
                        out,
                    );
                }
            }
            _ => {}
        }
    }
}

