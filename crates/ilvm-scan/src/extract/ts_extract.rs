use std::collections::{BTreeMap, BTreeSet};

use oxc_allocator::Allocator;
use oxc_ast::ast::{
    AssignmentTarget, BinaryOperator, CallExpression, ClassElement, Expression, LogicalOperator,
    MemberExpression, Statement, UnaryOperator,
};
use oxc_parser::Parser;
use oxc_span::SourceType;

use crate::model::{Language, TypeStateMatrix};
use crate::ts_ast::{
    extract_react_state_object_entries, extract_react_this_state_prop,
    extract_set_state_object_entries, is_react_component_class,
};
use crate::ts_closure::{
    ClosureSlot, collect_top_level_units, collect_ts_enums_from_program,
    is_sync_throwing_browser_ctor, match_ts_enum_expr_variant, parse_inline_string_union_from_str,
    resolve_ts_enum_type_name,
};
use crate::workspace::{normalize_rel_path, resolve_ts_relative_import, ts_file_stem};
use super::annotations::*;
use super::assertions::*;
use super::ir_render::*;
use super::py_extract::inline_helper_stmts_with_try_ctx;
use super::ts_closure_extract::{
    extract_closure_slot_read, extract_ts_closure_unit_fsm, to_pascal_ident,
};
use super::util::*;
use super::{
    AbsCond, AbsStmt, ExtractedField, ExtractedFieldDomain, ExtractedFlow, ExtractedFsm,
    ExtractedInvariant, ExtractedLiveness, ExtractedParam, MAX_CHECKPOINTS_PER_FLOW,
    MAX_FLOWS_PER_TYPE,
};

// ---------------------------------------------------------------------------
// TypeScript / JavaScript AST -> Abstract FSM Extractor (`oxc_parser`)
// ---------------------------------------------------------------------------

pub(super) fn extract_ts_fsm(
    all_files: &[(&str, &str)],
    matrix: &TypeStateMatrix,
    v06_enabled: bool,
    v06_frontend: bool,
    sync_fsm_enabled: bool,
) -> Result<ExtractedFsm, String> {
    // Collect workspace TS enums (`enum`, string-literal unions, and `as const` object enums)
    // and object-type schemas (`interface` / `type Foo = { ... }`) for CEGAR constructor/factory synthesis.
    let mut workspace_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut ts_object_schemas: BTreeMap<String, String> = BTreeMap::new();
    for &(p, s) in all_files {
        if p.ends_with(".ts")
            || p.ends_with(".tsx")
            || p.ends_with(".mts")
            || p.ends_with(".cts")
            || p.ends_with(".js")
            || p.ends_with(".jsx")
            || p.ends_with(".mjs")
            || p.ends_with(".cjs")
        {
            let alloc = Allocator::default();
            let st = SourceType::from_path(p).unwrap_or_else(|_| SourceType::ts());
            let parsed_f = Parser::new(&alloc, s, st).parse();
            for (ename, vars) in collect_ts_enums_from_program(&parsed_f.program.body) {
                workspace_enums.entry(ename).or_insert(vars);
            }
            for (tname, schema) in collect_ts_object_type_schemas(&parsed_f.program.body, s) {
                ts_object_schemas.entry(tname).or_insert(schema);
            }
        }
    }

    // Also synthesize enums for inline string-literal union field types (`status: 'idle' | 'loading'`)
    let mut extra_enum_fields: Vec<(String, String)> = Vec::new();
    for sf in &matrix.state_fields {
        if sf.kind == "enum" {
            if let Some(ename) = resolve_ts_enum_type_name(&sf.ty, &workspace_enums) {
                extra_enum_fields.push((sf.name.clone(), ename));
            } else if let Some(vars) = parse_inline_string_union_from_str(&sf.ty) {
                let synth_name = format!(
                    "{}{}Enum",
                    to_pascal_ident(&matrix.type_name),
                    to_pascal_ident(&sf.name)
                );
                workspace_enums.insert(synth_name.clone(), vars);
                extra_enum_fields.push((sf.name.clone(), synth_name));
            }
        }
    }

    // Find target file early so protocol/sync FSM analysis works even on sync-only classes
    let target_norm = normalize_rel_path(&matrix.file);
    let (_, src) = all_files
        .iter()
        .copied()
        .find(|(p, _)| normalize_rel_path(p) == target_norm)
        .ok_or_else(|| format!("source file `{}` not found", matrix.file))?;
    let sync_analysis_opt = if sync_fsm_enabled {
        crate::protocol_fsm::analyze_ts_type_in_source(&matrix.file, src, &matrix.type_name)
    } else {
        None
    };
    let has_sync_fsm = sync_analysis_opt
        .as_ref()
        .is_some_and(|a| a.has_any_closable_chan_or_lock_ops());

    let mut fields = build_extracted_fields(&matrix.state_fields, &workspace_enums, &extra_enum_fields);
    if fields.is_empty() && !has_sync_fsm {
        return Err(format!(
            "class `{}` has no extractable finite state fields",
            matrix.type_name
        ));
    }
    let mut field_map: BTreeMap<String, ExtractedField> = fields
        .iter()
        .map(|f| (f.source_name.clone(), f.clone()))
        .collect();
    let used_enums: BTreeMap<String, Vec<String>> = fields
        .iter()
        .filter_map(|f| match &f.domain {
            ExtractedFieldDomain::Enum {
                enum_name,
                variants,
            } => Some((enum_name.clone(), variants.clone())),
            _ => None,
        })
        .collect();

    let matrix_methods: BTreeMap<&str, &crate::model::MethodFieldSummary> = matrix
        .methods
        .iter()
        .map(|m| (m.method_name.as_str(), m))
        .collect();

    // Resolve 1-hop superclass file if present
    let mut stem_to_src: BTreeMap<String, (&str, &str)> = BTreeMap::new();
    for &(p, s) in all_files {
        let stem = ts_file_stem(p);
        if !stem.is_empty() {
            stem_to_src.insert(stem, (p, s));
        }
    }

    let allocator = Allocator::default();
    let source_type = SourceType::from_path(&matrix.file).unwrap_or_else(|_| SourceType::ts());
    let parsed = Parser::new(&allocator, src, source_type).parse();

    // Collect relative imports so `super.close()` can propagate ancestor clears
    let mut imported_from: BTreeMap<String, String> = BTreeMap::new();
    for stmt in &parsed.program.body {
        if let Statement::ImportDeclaration(imp) = stmt
            && let Some(spec_str) = imp.source.value.as_str()
            && let Some(resolved) = resolve_ts_relative_import(&target_norm, spec_str)
            && let Some(specs) = &imp.specifiers
        {
            for sp in specs {
                match sp {
                    oxc_ast::ast::ImportDeclarationSpecifier::ImportSpecifier(s) => {
                        imported_from.insert(s.local.name.to_string(), resolved.clone());
                    }
                    oxc_ast::ast::ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                        imported_from.insert(s.local.name.to_string(), resolved.clone());
                    }
                    _ => {}
                }
            }
        }
    }

    let mut flows = Vec::new();
    let mut has_teardown = false;
    let mut init_overrides = BTreeMap::new();
    let mut used_flow_names = BTreeSet::new();

    for stmt in &parsed.program.body {
        let class_opt = match stmt {
            Statement::ClassDeclaration(c) => Some(c.as_ref()),
            Statement::ExportDeclaration(e) => match &e.declaration {
                oxc_ast::ast::Declaration::ClassDeclaration(c) => Some(c.as_ref()),
                _ => None,
            },
            Statement::ExportDefaultDeclaration(e) => match &e.declaration {
                oxc_ast::ast::ExportDefaultDeclarationKind::ClassDeclaration(c) => Some(c.as_ref()),
                _ => None,
            },
            _ => None,
        };
        let Some(cls) = class_opt else { continue };
        let Some(id) = &cls.id else { continue };
        if id.name.as_str() != matrix.type_name {
            continue;
        }

        // Merge direct non-static boolean class properties (e.g. `#closed: boolean = false`
        // guarded through `get closed()`) so TS has full parity with Rust's struct field scan;
        // unused synthetic fields are pruned after lowering flows.
        let is_react_component = v06_frontend && is_react_component_class(cls);
        let mut synthetic_ts_fields: BTreeSet<String> = BTreeSet::new();
        let mut used_ilvm_names: BTreeSet<String> =
            fields.iter().map(|f| f.ilvm_name.clone()).collect();
        for elem in &cls.body.body {
            if let ClassElement::PropertyDefinition(pd) = elem
                && !pd.r#static
                && let Some(pname) = ts_prop_key_name(&pd.key)
            {
                if is_react_component
                    && pname == "state"
                    && let Some(val) = &pd.value
                {
                    for (k, vexpr) in extract_react_state_object_entries(val) {
                        if let Some(fld) = field_map.get(&k) {
                            if let Some(v) = ts_rhs_for_field(vexpr, fld) {
                                init_overrides.insert(k, v);
                            }
                        } else {
                            let (domain, init_expr, is_resource) = match vexpr {
                                Expression::BooleanLiteral(b) => (
                                    ExtractedFieldDomain::Bool,
                                    if b.value { "true" } else { "false" }.to_string(),
                                    false,
                                ),
                                Expression::NullLiteral(_) => {
                                    (ExtractedFieldDomain::Presence, "false".to_string(), true)
                                }
                                Expression::Identifier(id) if id.name == "undefined" => {
                                    (ExtractedFieldDomain::Presence, "false".to_string(), true)
                                }
                                _ => continue,
                            };
                            let mut ilvm_name = match domain {
                                ExtractedFieldDomain::Presence => {
                                    format!("has_{}", sanitize_lower_ident(&k, "f"))
                                }
                                _ => sanitize_lower_ident(&k, "f"),
                            };
                            let base = ilvm_name.clone();
                            let mut idx = 2usize;
                            while !used_ilvm_names.insert(ilvm_name.clone()) {
                                ilvm_name = format!("{base}_{idx}");
                                idx += 1;
                            }
                            let ef = ExtractedField {
                                source_name: k.clone(),
                                ilvm_name: ilvm_name.clone(),
                                domain,
                                init_expr,
                                is_resource,
                                is_atomic_bool: false,
                                guarded_by: None,
                            };
                            synthetic_ts_fields.insert(ilvm_name);
                            fields.push(ef.clone());
                            field_map.insert(k, ef);
                        }
                    }
                    continue;
                }
                if let std::collections::btree_map::Entry::Vacant(entry) = field_map.entry(pname) {
                    let pname = entry.key().clone();
                    let bool_init = match &pd.value {
                        Some(Expression::BooleanLiteral(b)) => {
                            Some(if b.value { "true" } else { "false" })
                        }
                        _ => None,
                    };
                    let is_bool_ann = pd.type_annotation.as_ref().is_some_and(|ta| {
                        matches!(ta.type_annotation, oxc_ast::ast::TSType::TSBooleanKeyword(_))
                    });
                    if let Some(init) = bool_init.or(if is_bool_ann { Some("false") } else { None })
                    {
                        let mut ilvm_name = sanitize_lower_ident(&pname, "f");
                        let base = ilvm_name.clone();
                        let mut k = 2usize;
                        while !used_ilvm_names.insert(ilvm_name.clone()) {
                            ilvm_name = format!("{base}_{k}");
                            k += 1;
                        }
                        let ef = ExtractedField {
                            source_name: pname,
                            ilvm_name: ilvm_name.clone(),
                            domain: ExtractedFieldDomain::Bool,
                            init_expr: init.to_string(),
                            is_resource: false,
                            is_atomic_bool: false,
                            guarded_by: None,
                        };
                        synthetic_ts_fields.insert(ilvm_name);
                        fields.push(ef.clone());
                        entry.insert(ef);
                    }
                }
            }
        }

        // Collect 1-hop superclass method clear assignments if superclass is in workspace
        let super_clears = collect_ts_super_clears(cls, &imported_from, &stem_to_src, &field_map);
        let mut ts_ctor_params: Vec<ExtractedParam> = Vec::new();

        // Collect `get prop()` single-return getters for condition inlining (e.g. `get closed() { return this._closed; }`)
        let mut ts_getters: BTreeMap<String, &Expression<'_>> = BTreeMap::new();
        for elem in &cls.body.body {
            if let ClassElement::MethodDefinition(md) = elem
                && md.kind == oxc_ast::ast::MethodDefinitionKind::Get
                && let Some(gname) = ts_prop_key_name(&md.key)
                && let Some(body) = &md.value.body
                && let Some(Statement::ReturnStatement(ret)) = body.statements.last()
                && let Some(arg) = &ret.argument
            {
                ts_getters.insert(gname, arg);
            }
        }

        // Pre-lower private / `#private` / protected helper methods (2 passes for 2-hop chains)
        // so public callers inline their state transitions cleanly.
        let mut ts_helpers: BTreeMap<String, Vec<AbsStmt>> = BTreeMap::new();
        for _pass in 0..2 {
            let snapshot = ts_helpers.clone();
            let env = TsLowerEnv {
                src,
                field_map: &field_map,
                super_clears: &super_clears,
                getters: &ts_getters,
                helpers: &snapshot,
                v06_enabled,
                v06_frontend,
                is_react_component,
            };
            for elem in &cls.body.body {
                let ClassElement::MethodDefinition(md) = elem else {
                    continue;
                };
                if !matches!(md.kind, oxc_ast::ast::MethodDefinitionKind::Method)
                    || md.value.generator
                {
                    continue;
                }
                let is_private_or_protected =
                    matches!(md.key, oxc_ast::ast::PropertyKey::PrivateIdentifier(_))
                        || matches!(
                            md.accessibility,
                            Some(
                                oxc_ast::ast::TSAccessibility::Private
                                    | oxc_ast::ast::TSAccessibility::Protected
                            )
                        );
                let Some(mname) = ts_prop_key_name(&md.key) else {
                    continue;
                };
                let is_teardown_delegate = matrix_methods
                    .get(mname.as_str())
                    .is_some_and(|m| m.is_teardown);
                if !is_private_or_protected && !is_teardown_delegate {
                    continue;
                }
                let Some(body) = &md.value.body else {
                    continue;
                };
                let mut binder = ExtCondBinder::new();
                let mut cp_count = 0usize;
                let mut abs_body = Vec::new();
                let mut ctx = TsTryCtx::default();
                if is_react_component && md.r#static && mname == "getDerivedStateFromError" {
                    ctx.in_derived_state_from_error = true;
                }
                lower_ts_stmts(
                    &body.statements,
                    &env,
                    Some(&mname),
                    &mut ctx,
                    &mut binder,
                    &mut cp_count,
                    &mut abs_body,
                );
                if !ctx.deferred_settlements.is_empty() && !ends_with_terminal_return(&abs_body) {
                    abs_body.append(&mut ctx.deferred_settlements);
                }
                let abs_body = prune_noop_stmts(abs_body);
                if has_effect_or_assign(&abs_body) {
                    ts_helpers.insert(mname, abs_body);
                }
            }
        }

        let ts_env = TsLowerEnv {
            src,
            field_map: &field_map,
            super_clears: &super_clears,
            getters: &ts_getters,
            helpers: &ts_helpers,
            v06_enabled,
            v06_frontend,
            is_react_component,
        };

        for elem in &cls.body.body {
            if let ClassElement::PropertyDefinition(pd) = elem
                && let Some(pname) = ts_prop_key_name(&pd.key)
                && let Some(fld) = field_map.get(&pname)
                && let Some(val_expr) = &pd.value
                && let Some(v) = ts_rhs_for_field(val_expr, fld)
            {
                init_overrides.insert(pname, v);
            }
            if let ClassElement::MethodDefinition(md) = elem {
                let Some(mname) = ts_prop_key_name(&md.key) else {
                    continue;
                };
                let Some(body) = &md.value.body else {
                    continue;
                };
                if md.kind == oxc_ast::ast::MethodDefinitionKind::Constructor {
                    ts_ctor_params =
                        extract_ts_params_with_schemas(&md.value.params, src, &ts_object_schemas);
                    for s in &body.statements {
                        extract_ts_ctor_init(s, &field_map, is_react_component, &mut init_overrides);
                    }
                    continue;
                }
                if matches!(
                    md.kind,
                    oxc_ast::ast::MethodDefinitionKind::Get
                        | oxc_ast::ast::MethodDefinitionKind::Set
                ) {
                    continue;
                }
                // Respect ECMAScript `#private` and TypeScript `private` visibility: external
                // callers cannot invoke private helpers directly; their effects are already
                // inlined into public callers via `ts_helpers`.
                let is_ecmascript_private =
                    matches!(md.key, oxc_ast::ast::PropertyKey::PrivateIdentifier(_));
                let is_ts_private =
                    matches!(md.accessibility, Some(oxc_ast::ast::TSAccessibility::Private));
                let is_ts_protected =
                    matches!(md.accessibility, Some(oxc_ast::ast::TSAccessibility::Protected));
                if is_ecmascript_private || is_ts_private {
                    continue;
                }
                let meta = matrix_methods.get(mname.as_str()).copied();
                // On `abstract class`, `protected` non-teardown hooks (e.g. `_connectInitial`)
                // are subclass-only initializers, not standalone public adversary entrypoints.
                if cls.r#abstract && is_ts_protected && !meta.is_some_and(|m| m.is_teardown) {
                    continue;
                }
                let mut binder = ExtCondBinder::new();
                let mut cp_count = 0usize;
                let mut abs_body = Vec::new();
                let mut ctx = TsTryCtx::default();
                if is_react_component && md.r#static && mname == "getDerivedStateFromError" {
                    ctx.in_derived_state_from_error = true;
                }
                lower_ts_stmts(
                    &body.statements,
                    &ts_env,
                    Some(&mname),
                    &mut ctx,
                    &mut binder,
                    &mut cp_count,
                    &mut abs_body,
                );
                if !ctx.deferred_settlements.is_empty() && !ends_with_terminal_return(&abs_body) {
                    abs_body.append(&mut ctx.deferred_settlements);
                }
                let abs_body = prune_noop_stmts(abs_body);
                if has_effect_or_assign(&abs_body) {
                    let is_teardown = meta
                        .map(|m| m.is_teardown)
                        .unwrap_or_else(|| is_structural_teardown_body(&abs_body, &fields));
                    let ext_params = retain_used_ext_params(&abs_body, binder.params);
                    let params =
                        extract_ts_params_with_schemas(&md.value.params, src, &ts_object_schemas);
                    if is_teardown {
                        has_teardown = true;
                    }
                    let base_flow = if is_teardown {
                        format!("teardown_{}", sanitize_lower_ident(&mname, "m"))
                    } else {
                        sanitize_lower_ident(&mname, "m")
                    };
                    let mut ilvm_name = base_flow;
                    let mut suffix = 2usize;
                    while !used_flow_names.insert(ilvm_name.clone()) {
                        ilvm_name = format!("{}_{suffix}", sanitize_lower_ident(&mname, "m"));
                        suffix += 1;
                    }
                    let line = byte_offset_to_line(src, md.span.start as usize);
                    flows.push(ExtractedFlow {
                        source_name: mname.clone(),
                        ilvm_name,
                        line,
                        is_async: md.value.r#async,
                        is_teardown,
                        is_drop: false,
                        is_mut_self: true,
                        consumes_self: false,
                        consumes_self_terminally: false,
                        returns_result: false,
                        params,
                        ext_params,
                        body: abs_body,
                    });
                }

                // v0.6 Returned Closures & Disposal Callbacks (Issue #5):
                // Lower returned arrow/function closures (and disposer handle properties like
                // `return { dispose: () => { ... } }`) that mutate `this.*` or call `this._helper()`
                // into reachable non-teardown flows (`<method>_ret`) so disposer bugs are verified.
                if v06_enabled {
                    let ret_closures = collect_ts_returned_closures(&body.statements);
                    let mut seen_ret_bodies: Vec<Vec<AbsStmt>> = Vec::new();
                    for (ret_is_async, ret_span_start, ret_stmts, ret_expr) in ret_closures {
                        let mut rbinder = ExtCondBinder::new();
                        let mut rcp = 0usize;
                        let mut rbody = Vec::new();
                        let mut rctx = TsTryCtx::default();
                        if let Some(expr) = ret_expr {
                            lower_ts_expr(
                                expr,
                                &ts_env,
                                Some(&mname),
                                &mut rctx,
                                &mut rbinder,
                                &mut rcp,
                                &mut rbody,
                            );
                        } else {
                            lower_ts_stmts(
                                ret_stmts,
                                &ts_env,
                                Some(&mname),
                                &mut rctx,
                                &mut rbinder,
                                &mut rcp,
                                &mut rbody,
                            );
                        }
                        if !rctx.deferred_settlements.is_empty()
                            && !ends_with_terminal_return(&rbody)
                        {
                            rbody.append(&mut rctx.deferred_settlements);
                        }
                        let rbody = prune_noop_stmts(rbody);
                        if !has_effect_or_assign(&rbody) || seen_ret_bodies.contains(&rbody) {
                            continue;
                        }
                        seen_ret_bodies.push(rbody.clone());
                        let rext = retain_used_ext_params(&rbody, rbinder.params);
                        let base_ret = format!("{}_ret", sanitize_lower_ident(&mname, "m"));
                        let mut rilvm = base_ret.clone();
                        let mut rsuf = 2usize;
                        while !used_flow_names.insert(rilvm.clone()) {
                            rilvm = format!("{base_ret}_{rsuf}");
                            rsuf += 1;
                        }
                        flows.push(ExtractedFlow {
                            source_name: format!("{mname}::<closure>"),
                            ilvm_name: rilvm,
                            line: byte_offset_to_line(src, ret_span_start as usize),
                            is_async: ret_is_async,
                            is_teardown: false,
                            is_drop: false,
                            is_mut_self: true,
                            consumes_self: false,
                            consumes_self_terminally: false,
                            returns_result: false,
                            params: Vec::new(),
                            ext_params: rext,
                            body: rbody,
                        });
                    }
                }
            }
        }
        let ts_default_ok = ts_ctor_params.iter().all(|p| p.has_default);
        for fld in &mut fields {
            if let Some(v) = init_overrides.get(&fld.source_name) {
                fld.init_expr = v.clone();
            }
        }
        let mut user_invariants: Vec<ExtractedInvariant> = Vec::new();
        let mut user_liveness: Vec<ExtractedLiveness> = Vec::new();
        let mut used_inv_ids: BTreeSet<String> = BTreeSet::new();
        let mut seen_inv_exprs: BTreeSet<String> = BTreeSet::new();
        let mut inv_seq = 1usize;
        let mut live_seq = 1usize;
        let cls_start = byte_offset_to_line(src, cls.span.start as usize);
        let cls_end = byte_offset_to_line(src, cls.span.end as usize).max(cls_start);
        collect_annotation_invariants(
            src,
            &[(cls_start, cls_end)],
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
        let mut assert_seq = 1usize;
        let mut ts_asserts: Vec<(AbsCond, usize, bool)> = Vec::new();
        collect_ts_class_asserts(cls, src, &field_map, &mut ts_asserts);
        for (cond, line, in_inv_method) in ts_asserts {
            push_mined_assertion_cond(
                &cond,
                line,
                in_inv_method,
                &fields,
                &mut assert_seq,
                &mut used_inv_ids,
                &mut seen_inv_exprs,
                &mut user_invariants,
            );
        }
        let mut ts_ref_fields = BTreeSet::new();
        for fl in &flows {
            collect_referenced_fields_stmts(&fl.body, &mut ts_ref_fields);
        }
        for inv in &user_invariants {
            collect_ident_tokens(&inv.expr, &mut ts_ref_fields);
        }
        for lv in &user_liveness {
            if let Some(trig) = &lv.trigger {
                collect_ident_tokens(trig, &mut ts_ref_fields);
            }
            collect_ident_tokens(&lv.goal, &mut ts_ref_fields);
        }
        if !synthetic_ts_fields.is_empty() {
            fields.retain(|f| {
                !synthetic_ts_fields.contains(&f.ilvm_name) || ts_ref_fields.contains(&f.ilvm_name)
            });
        }
        flows.truncate(MAX_FLOWS_PER_TYPE);

        let mut fsm = ExtractedFsm {
            file: matrix.file.clone(),
            line: matrix.line,
            language: Language::TypeScript,
            type_name: matrix.type_name.clone(),
            module_name: to_snake_module(&matrix.type_name),
            enums: used_enums,
            fields,
            has_teardown,
            ctor_name: Some("constructor".to_string()),
            ctor_params: ts_ctor_params,
            is_default_constructible: ts_default_ok,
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
                "class `{}` has no extractable finite state fields",
                matrix.type_name
            ));
        }
        return Ok(fsm);
    }

    // Fallback: extract top-level closure factory / React Hook / Vue composable `StateUnit`
    let mut top_units = Vec::new();
    collect_top_level_units(&parsed.program.body, &mut top_units);
    if let Some(unit) = top_units.into_iter().find(|u| u.name == matrix.type_name) {
        return extract_ts_closure_unit_fsm(
            src,
            &parsed.program.body,
            matrix,
            &unit,
            &workspace_enums,
            &ts_object_schemas,
            used_enums,
            fields,
            field_map,
            &matrix_methods,
            v06_frontend,
        );
    }

    for fld in &mut fields {
        if let Some(v) = init_overrides.get(&fld.source_name) {
            fld.init_expr = v.clone();
        }
    }
    flows.truncate(MAX_FLOWS_PER_TYPE);

    let mut fsm = ExtractedFsm {
        file: matrix.file.clone(),
        line: matrix.line,
        language: Language::TypeScript,
        type_name: matrix.type_name.clone(),
        module_name: to_snake_module(&matrix.type_name),
        enums: used_enums,
        fields,
        has_teardown,
        ctor_name: Some("constructor".to_string()),
        ctor_params: Vec::new(),
        is_default_constructible: true,
        flows,
        user_invariants: Vec::new(),
        user_liveness: Vec::new(),
        adopted_fields: BTreeSet::new(),
        overwritten_presence_fields: BTreeSet::new(),
        ilvm_source: String::new(),
    };
    if let Some(ref sa) = sync_analysis_opt {
        crate::sync_fsm::inject_sync_into_extracted_fsm(&mut fsm, sa);
    }
    if fsm.fields.is_empty() {
        return Err(format!(
            "class `{}` has no extractable finite state fields",
            matrix.type_name
        ));
    }
    Ok(fsm)
}

pub(super) fn collect_ts_object_type_schemas(
    stmts: &[Statement<'_>],
    src: &str,
) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for stmt in stmts {
        let decl_opt = match stmt {
            Statement::TSInterfaceDeclaration(i) => {
                if let Some(schema) = render_ts_signature_members(&i.body.body, src) {
                    out.insert(i.id.name.to_string(), schema);
                }
                None
            }
            Statement::TSTypeAliasDeclaration(ta) => {
                if let oxc_ast::ast::TSType::TSTypeLiteral(tl) = &ta.type_annotation
                    && let Some(schema) = render_ts_signature_members(&tl.members, src)
                {
                    out.insert(ta.id.name.to_string(), schema);
                }
                None
            }
            Statement::ExportDeclaration(e) => Some(&e.declaration),
            _ => None,
        };
        if let Some(decl) = decl_opt {
            match decl {
                oxc_ast::ast::Declaration::TSInterfaceDeclaration(i) => {
                    if let Some(schema) = render_ts_signature_members(&i.body.body, src) {
                        out.insert(i.id.name.to_string(), schema);
                    }
                }
                oxc_ast::ast::Declaration::TSTypeAliasDeclaration(ta) => {
                    if let oxc_ast::ast::TSType::TSTypeLiteral(tl) = &ta.type_annotation
                        && let Some(schema) = render_ts_signature_members(&tl.members, src)
                    {
                        out.insert(ta.id.name.to_string(), schema);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

pub(super) fn render_ts_signature_members(
    members: &[oxc_ast::ast::TSSignature<'_>],
    src: &str,
) -> Option<String> {
    let mut fields = Vec::new();
    for m in members {
        match m {
            oxc_ast::ast::TSSignature::TSPropertySignature(ps) => {
                if ps.optional {
                    continue;
                }
                let Some(k) = ts_prop_key_name(&ps.key) else {
                    continue;
                };
                let ty = ps
                    .type_annotation
                    .as_ref()
                    .and_then(|ta| {
                        let sp = oxc_span::GetSpan::span(&ta.type_annotation);
                        src.get(sp.start as usize..sp.end as usize)
                    })
                    .map(|s| s.split_whitespace().collect::<Vec<_>>().join(" "))
                    .unwrap_or_else(|| "any".to_string());
                fields.push(format!("{k}: {ty}"));
            }
            oxc_ast::ast::TSSignature::TSMethodSignature(ms) => {
                if ms.optional {
                    continue;
                }
                let Some(k) = ts_prop_key_name(&ms.key) else {
                    continue;
                };
                let ret_ty = ms
                    .return_type
                    .as_ref()
                    .and_then(|ta| {
                        let sp = oxc_span::GetSpan::span(&ta.type_annotation);
                        src.get(sp.start as usize..sp.end as usize)
                    })
                    .map(|s| s.split_whitespace().collect::<Vec<_>>().join(" "))
                    .unwrap_or_else(|| "void".to_string());
                fields.push(format!("{k}: () => {ret_ty}"));
            }
            _ => {}
        }
        if fields.len() >= 12 {
            break;
        }
    }
    Some(format!("{{ {} }}", fields.join("; ")))
}

pub(super) fn resolve_ts_schema_type(raw_ty: &str, schemas: &BTreeMap<String, String>) -> String {
    let trimmed = raw_ty.trim();
    if let Some(schema) = schemas.get(trimmed) {
        return schema.clone();
    }
    for wrapper in ["Readonly<", "Partial<", "Required<"] {
        if let Some(inner) = trimmed
            .strip_prefix(wrapper)
            .and_then(|rest| rest.strip_suffix('>'))
            && let Some(schema) = schemas.get(inner.trim())
        {
            return schema.clone();
        }
    }
    trimmed.to_string()
}

pub(super) fn find_ts_top_level_fn_params(
    stmts: &[Statement<'_>],
    target_name: &str,
    src: &str,
    schemas: &BTreeMap<String, String>,
) -> Vec<ExtractedParam> {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f)
                if f.id.as_ref().is_some_and(|i| i.name.as_str() == target_name) =>
            {
                return extract_ts_params_with_schemas(&f.params, src, schemas);
            }
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let oxc_ast::ast::BindingPattern::BindingIdentifier(id) = &decl.id
                        && id.name.as_str() == target_name
                        && let Some(init) = &decl.init
                    {
                        match init {
                            Expression::ArrowFunctionExpression(af) => {
                                return extract_ts_params_with_schemas(&af.params, src, schemas);
                            }
                            Expression::FunctionExpression(fe) => {
                                return extract_ts_params_with_schemas(&fe.params, src, schemas);
                            }
                            _ => {}
                        }
                    }
                }
            }
            Statement::ExportDeclaration(e) => match &e.declaration {
                oxc_ast::ast::Declaration::FunctionDeclaration(f)
                    if f.id.as_ref().is_some_and(|i| i.name.as_str() == target_name) =>
                {
                    return extract_ts_params_with_schemas(&f.params, src, schemas);
                }
                oxc_ast::ast::Declaration::VariableDeclaration(vd) => {
                    for decl in &vd.declarations {
                        if let oxc_ast::ast::BindingPattern::BindingIdentifier(id) = &decl.id
                            && id.name.as_str() == target_name
                            && let Some(init) = &decl.init
                        {
                            match init {
                                Expression::ArrowFunctionExpression(af) => {
                                    return extract_ts_params_with_schemas(
                                        &af.params, src, schemas,
                                    );
                                }
                                Expression::FunctionExpression(fe) => {
                                    return extract_ts_params_with_schemas(
                                        &fe.params, src, schemas,
                                    );
                                }
                                _ => {}
                            }
                        }
                    }
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(e) => {
                if let oxc_ast::ast::ExportDefaultDeclarationKind::FunctionDeclaration(f) =
                    &e.declaration
                    && f.id.as_ref().is_some_and(|i| i.name.as_str() == target_name)
                {
                    return extract_ts_params_with_schemas(&f.params, src, schemas);
                }
            }
            _ => {}
        }
    }
    Vec::new()
}

#[allow(dead_code)]
pub(super) fn extract_ts_params(
    params: &oxc_ast::ast::FormalParameters<'_>,
    src: &str,
) -> Vec<ExtractedParam> {
    extract_ts_params_with_schemas(params, src, &BTreeMap::new())
}

pub(super) fn extract_ts_params_with_schemas(
    params: &oxc_ast::ast::FormalParameters<'_>,
    src: &str,
    schemas: &BTreeMap<String, String>,
) -> Vec<ExtractedParam> {
    let mut out = Vec::new();
    for (idx, p) in params.items.iter().enumerate() {
        let is_obj_pattern = matches!(&p.pattern, oxc_ast::ast::BindingPattern::ObjectPattern(_));
        let name = match &p.pattern {
            oxc_ast::ast::BindingPattern::BindingIdentifier(id) => id.name.to_string(),
            _ => format!("arg_{idx}"),
        };
        let raw_ty = p
            .type_annotation
            .as_ref()
            .and_then(|ta| {
                let sp = oxc_span::GetSpan::span(ta.as_ref());
                src.get(sp.start as usize..sp.end as usize)
            })
            .map(|s| s.trim().trim_start_matches(':').trim().to_string())
            .unwrap_or_else(|| {
                if is_obj_pattern {
                    "{}".to_string()
                } else {
                    "any".to_string()
                }
            });
        let ty = resolve_ts_schema_type(&raw_ty, schemas);
        out.push(ExtractedParam {
            name,
            ty,
            has_default: p.optional || p.initializer.is_some(),
        });
    }
    out
}

pub(super) fn collect_ts_super_clears(
    cls: &oxc_ast::ast::Class<'_>,
    imported_from: &BTreeMap<String, String>,
    stem_to_src: &BTreeMap<String, (&str, &str)>,
    field_map: &BTreeMap<String, ExtractedField>,
) -> BTreeMap<String, Vec<AbsStmt>> {
    let mut out = BTreeMap::new();
    let Some(heritage) = cls.heritage.as_ref() else {
        return out;
    };
    let Expression::Identifier(sup_id) = &heritage.expression else {
        return out;
    };
    let sup_name = sup_id.name.as_str();
    let Some(stem) = imported_from.get(sup_name) else {
        return out;
    };
    let Some(&(sup_path, sup_src)) = stem_to_src.get(stem) else {
        return out;
    };
    let alloc = Allocator::default();
    let st = SourceType::from_path(sup_path).unwrap_or_else(|_| SourceType::ts());
    let parsed = Parser::new(&alloc, sup_src, st).parse();
    for stmt in &parsed.program.body {
        let cls_opt = match stmt {
            Statement::ClassDeclaration(c) => Some(c.as_ref()),
            Statement::ExportDeclaration(e) => match &e.declaration {
                oxc_ast::ast::Declaration::ClassDeclaration(c) => Some(c.as_ref()),
                _ => None,
            },
            _ => None,
        };
        let Some(sc) = cls_opt else { continue };
        if sc.id.as_ref().is_none_or(|i| i.name.as_str() != sup_name) {
            continue;
        }
        for elem in &sc.body.body {
            if let ClassElement::MethodDefinition(md) = elem
                && let Some(mname) = ts_prop_key_name(&md.key)
                && let Some(body) = &md.value.body
            {
                let mut binder = ExtCondBinder::new();
                let mut cp = 0usize;
                let mut stmts = Vec::new();
                let mut ctx = TsTryCtx::default();
                let empty_super = BTreeMap::new();
                let empty_getters = BTreeMap::new();
                let empty_helpers = BTreeMap::new();
                let sup_env = TsLowerEnv {
                    src: sup_src,
                    field_map,
                    super_clears: &empty_super,
                    getters: &empty_getters,
                    helpers: &empty_helpers,
                    v06_enabled: false,
                    v06_frontend: false,
                    is_react_component: false,
                };
                lower_ts_stmts(
                    &body.statements,
                    &sup_env,
                    Some(&mname),
                    &mut ctx,
                    &mut binder,
                    &mut cp,
                    &mut stmts,
                );
                // Keep direct field assignments for super.<m>() inlining
                let assigns: Vec<AbsStmt> = stmts
                    .into_iter()
                    .filter(|s| matches!(s, AbsStmt::Assign { .. }))
                    .collect();
                if !assigns.is_empty() {
                    out.insert(mname, assigns);
                }
            }
        }
    }
    out
}

pub(super) enum LocalTsCallback<'a> {
    Stmts(&'a [Statement<'a>]),
    Expr(&'a Expression<'a>),
}

#[derive(Default)]
pub(super) struct TsTryCtx<'a> {
    pub(super) catch_stack: Vec<Vec<AbsStmt>>,
    pub(super) finally_stack: Vec<Vec<AbsStmt>>,
    pub(super) deferred_settlements: Vec<AbsStmt>,
    pub(super) in_cleanup: bool,
    pub(super) in_derived_state_from_error: bool,
    pub(super) local_callbacks: BTreeMap<String, LocalTsCallback<'a>>,
    pub(super) local_abort_vars: BTreeSet<String>,
    pub(super) local_abort_to_slot: BTreeMap<String, String>,
}

impl<'a> TsTryCtx<'a> {
    pub(super) fn error_cleanup(&self) -> Vec<AbsStmt> {
        let mut out = Vec::new();
        if let Some(c) = self.catch_stack.last() {
            out.extend(c.clone());
        }
        for f in self.finally_stack.iter().rev() {
            out.extend(f.clone());
        }
        out.extend(self.deferred_settlements.clone());
        out.push(AbsStmt::ReturnErr("thrown".to_string()));
        out
    }

    pub(super) fn cancel_cleanup(&self) -> Vec<AbsStmt> {
        let mut out = Vec::new();
        // In JS/TS, `catch (err)` catches ALL rejected promises and abort errors (unlike Python
        // `BaseException` CancelledError or Rust Future::drop); include the active `catch` arm
        // alongside `finally` so guarded JS `try { await ... } catch { rollback(); }` is modeled faithfully.
        if let Some(c) = self.catch_stack.last() {
            out.extend(c.clone());
        }
        for f in self.finally_stack.iter().rev() {
            out.extend(f.clone());
        }
        out.extend(self.deferred_settlements.clone());
        out.push(AbsStmt::ReturnErr("cancelled".to_string()));
        out
    }
}

pub(super) fn ends_with_terminal_return(stmts: &[AbsStmt]) -> bool {
    matches!(
        stmts.last(),
        Some(AbsStmt::ReturnOk | AbsStmt::ReturnErr(_))
    )
}

pub(super) fn ts_local_callback<'a>(expr: &'a Expression<'a>) -> Option<LocalTsCallback<'a>> {
    match expr {
        Expression::ParenthesizedExpression(p) => ts_local_callback(&p.expression),
        Expression::ArrowFunctionExpression(af) => match &af.body {
            oxc_ast::ast::ArrowFunctionBody::FunctionBody(fb) => {
                Some(LocalTsCallback::Stmts(&fb.statements))
            }
            other => other.as_expression().map(LocalTsCallback::Expr),
        },
        Expression::FunctionExpression(fe) => fe
            .body
            .as_ref()
            .map(|fb| LocalTsCallback::Stmts(&fb.statements)),
        _ => None,
    }
}

pub(super) fn is_ts_literal_expr(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::ParenthesizedExpression(p) => is_ts_literal_expr(&p.expression),
        Expression::NullLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::NumericLiteral(_) => true,
        Expression::Identifier(id) if id.name == "undefined" => true,
        _ => false,
    }
}

/// Extract the tracked `this.<field>` name from a direct read, optional-chained property read
/// (`this.pending?.id`), or collection `.get(...)` lookup (`this.inflight.get(k)`).
pub(super) fn ts_identity_guard_field(
    expr: &Expression<'_>,
    field_map: &BTreeMap<String, ExtractedField>,
) -> Option<String> {
    match expr {
        Expression::ParenthesizedExpression(p) => ts_identity_guard_field(&p.expression, field_map),
        Expression::ChainExpression(ce) => match &ce.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(sm) => {
                ts_expr_this_prop(&sm.object)
                    .filter(|f| field_map.contains_key(f))
                    .or_else(|| ts_identity_guard_field(&sm.object, field_map))
            }
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                if let Some(mem) = call.callee.as_member_expression()
                    && matches!(mem, MemberExpression::StaticMemberExpression(s) if s.property.name == "get")
                {
                    ts_expr_this_prop(mem.object()).filter(|f| field_map.contains_key(f))
                } else {
                    None
                }
            }
            _ => None,
        },
        Expression::StaticMemberExpression(sm) => ts_expr_this_prop(expr)
            .filter(|f| field_map.contains_key(f))
            .or_else(|| ts_expr_this_prop(&sm.object).filter(|f| field_map.contains_key(f))),
        Expression::PrivateFieldExpression(_) => {
            ts_expr_this_prop(expr).filter(|f| field_map.contains_key(f))
        }
        Expression::CallExpression(call) => {
            if let Some(mem) = call.callee.as_member_expression()
                && matches!(mem, MemberExpression::StaticMemberExpression(s) if s.property.name == "get")
            {
                ts_expr_this_prop(mem.object()).filter(|f| field_map.contains_key(f))
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn is_ts_identity_cleanup_guard(
    test: &Expression<'_>,
    field_map: &BTreeMap<String, ExtractedField>,
    then_body: &[AbsStmt],
    else_body: &[AbsStmt],
) -> bool {
    if !else_body.is_empty() || then_body.is_empty() {
        return false;
    }
    let inner = match test {
        Expression::ParenthesizedExpression(p) => &p.expression,
        other => other,
    };
    let Expression::BinaryExpression(be) = inner else {
        return false;
    };
    if !matches!(
        be.operator,
        BinaryOperator::StrictEquality | BinaryOperator::Equality
    ) {
        return false;
    }
    let matched_field = if let Some(f) = ts_identity_guard_field(&be.left, field_map)
        && !is_ts_literal_expr(&be.right)
    {
        Some(f)
    } else if let Some(f) = ts_identity_guard_field(&be.right, field_map)
        && !is_ts_literal_expr(&be.left)
    {
        Some(f)
    } else {
        None
    };
    let Some(fname) = matched_field else {
        return false;
    };
    let Some(fld) = field_map.get(&fname) else {
        return false;
    };
    if !matches!(
        fld.domain,
        ExtractedFieldDomain::Presence | ExtractedFieldDomain::Occupancy
    ) {
        return false;
    }
    then_body.iter().all(|s| {
        matches!(
            s,
            AbsStmt::Assign { ilvm_field, expr } if ilvm_field == &fld.ilvm_name && expr == "false"
        )
    })
}

pub(super) fn closure_identity_guard_slot(
    expr: &Expression<'_>,
    slots: &BTreeMap<String, ClosureSlot>,
) -> Option<String> {
    match expr {
        Expression::ParenthesizedExpression(p) => closure_identity_guard_slot(&p.expression, slots),
        Expression::ChainExpression(ce) => match &ce.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(sm) => {
                extract_closure_slot_read(&sm.object, slots)
                    .or_else(|| closure_identity_guard_slot(&sm.object, slots))
            }
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                if let Some(mem) = call.callee.as_member_expression()
                    && matches!(mem, MemberExpression::StaticMemberExpression(s) if s.property.name == "get")
                {
                    extract_closure_slot_read(mem.object(), slots)
                } else {
                    None
                }
            }
            _ => None,
        },
        Expression::StaticMemberExpression(sm) => extract_closure_slot_read(expr, slots)
            .or_else(|| extract_closure_slot_read(&sm.object, slots)),
        Expression::CallExpression(call) => {
            if let Some(mem) = call.callee.as_member_expression()
                && matches!(mem, MemberExpression::StaticMemberExpression(s) if s.property.name == "get")
            {
                extract_closure_slot_read(mem.object(), slots)
            } else {
                None
            }
        }
        _ => extract_closure_slot_read(expr, slots),
    }
}

pub(super) fn is_closure_identity_cleanup_guard(
    test: &Expression<'_>,
    slots: &BTreeMap<String, ClosureSlot>,
    field_map: &BTreeMap<String, ExtractedField>,
    then_body: &[AbsStmt],
    else_body: &[AbsStmt],
) -> bool {
    if !else_body.is_empty() || then_body.is_empty() {
        return false;
    }
    let inner = match test {
        Expression::ParenthesizedExpression(p) => &p.expression,
        other => other,
    };
    let Expression::BinaryExpression(be) = inner else {
        return false;
    };
    if !matches!(
        be.operator,
        BinaryOperator::StrictEquality | BinaryOperator::Equality
    ) {
        return false;
    }
    let matched_slot = if let Some(s) = closure_identity_guard_slot(&be.left, slots)
        && !is_ts_literal_expr(&be.right)
    {
        Some(s)
    } else if let Some(s) = closure_identity_guard_slot(&be.right, slots)
        && !is_ts_literal_expr(&be.left)
    {
        Some(s)
    } else {
        None
    };
    let Some(sname) = matched_slot else {
        return false;
    };
    let Some(fld) = field_map.get(&sname) else {
        return false;
    };
    if !matches!(
        fld.domain,
        ExtractedFieldDomain::Presence | ExtractedFieldDomain::Occupancy
    ) {
        return false;
    }
    then_body.iter().all(|s| {
        matches!(
            s,
            AbsStmt::Assign { ilvm_field, expr } if ilvm_field == &fld.ilvm_name && expr == "false"
        )
    })
}

pub(super) fn extract_ts_ctor_init(
    stmt: &Statement<'_>,
    field_map: &BTreeMap<String, ExtractedField>,
    is_react_component: bool,
    out: &mut BTreeMap<String, String>,
) {
    if let Statement::ExpressionStatement(es) = stmt
        && let Expression::AssignmentExpression(ae) = &es.expression
        && let Some(fname) = ts_assign_target_this_prop(&ae.left)
    {
        if is_react_component && fname == "state" {
            for (k, vexpr) in extract_react_state_object_entries(&ae.right) {
                if let Some(fld) = field_map.get(&k)
                    && let Some(v) = ts_rhs_for_field(vexpr, fld)
                {
                    out.insert(k, v);
                }
            }
            return;
        }
        if let Some(fld) = field_map.get(&fname)
            && let Some(v) = ts_rhs_for_field(&ae.right, fld)
        {
            out.insert(fname, v);
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) struct TsLowerEnv<'a, 'b> {
    pub(super) src: &'a str,
    pub(super) field_map: &'b BTreeMap<String, ExtractedField>,
    pub(super) super_clears: &'b BTreeMap<String, Vec<AbsStmt>>,
    pub(super) getters: &'b BTreeMap<String, &'a Expression<'a>>,
    pub(super) helpers: &'b BTreeMap<String, Vec<AbsStmt>>,
    pub(super) v06_enabled: bool,
    pub(super) v06_frontend: bool,
    pub(super) is_react_component: bool,
}

/// Collect returned arrow/function closures (`return () => { ... }`, `return function() { ... }`,
/// `const f = () => { ... }; return f;`, `return { dispose: () => { ... } }`) from a TS/JS
/// method body without descending into nested function bodies.
type TsReturnedClosureSlice<'a> = (bool, u32, &'a [Statement<'a>], Option<&'a Expression<'a>>);

pub(super) fn collect_ts_returned_closures<'a>(
    stmts: &'a [Statement<'a>],
) -> Vec<TsReturnedClosureSlice<'a>> {
    let mut local_fns: BTreeMap<&'a str, TsReturnedClosureSlice<'a>> = BTreeMap::new();
    let mut out = Vec::new();

    fn unwrap_ts_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
        loop {
            match expr {
                Expression::ParenthesizedExpression(p) => expr = &p.expression,
                Expression::TSAsExpression(a) => expr = &a.expression,
                Expression::TSSatisfiesExpression(s) => expr = &s.expression,
                Expression::TSNonNullExpression(n) => expr = &n.expression,
                _ => return expr,
            }
        }
    }

    fn extract_fn_slice<'a>(expr: &'a Expression<'a>) -> Option<TsReturnedClosureSlice<'a>> {
        match unwrap_ts_expr(expr) {
            Expression::ArrowFunctionExpression(af) => match &af.body {
                oxc_ast::ast::ArrowFunctionBody::FunctionBody(fb) => {
                    Some((af.r#async, af.span.start, fb.statements.as_slice(), None))
                }
                other => other
                    .as_expression()
                    .map(|expr| (af.r#async, af.span.start, &[][..], Some(expr))),
            },
            Expression::FunctionExpression(fe) => fe
                .body
                .as_ref()
                .map(|b| (fe.r#async, fe.span.start, b.statements.as_slice(), None)),
            _ => None,
        }
    }

    fn walk<'a>(
        stmts: &'a [Statement<'a>],
        local_fns: &mut BTreeMap<&'a str, TsReturnedClosureSlice<'a>>,
        out: &mut Vec<TsReturnedClosureSlice<'a>>,
    ) {
        for s in stmts {
            match s {
                Statement::FunctionDeclaration(fd) => {
                    if let (Some(id), Some(body)) = (&fd.id, &fd.body) {
                        local_fns.insert(
                            id.name.as_str(),
                            (fd.r#async, fd.span.start, body.statements.as_slice(), None),
                        );
                    }
                }
                Statement::VariableDeclaration(vd) => {
                    for decl in &vd.declarations {
                        if let oxc_ast::ast::BindingPattern::BindingIdentifier(bi) = &decl.id
                            && let Some(init) = &decl.init
                            && let Some(slice) = extract_fn_slice(init)
                        {
                            local_fns.insert(bi.name.as_str(), slice);
                        }
                    }
                }
                Statement::ReturnStatement(ret) => {
                    if let Some(arg) = &ret.argument {
                        let inner = unwrap_ts_expr(arg);
                        if let Some(slice) = extract_fn_slice(inner) {
                            out.push(slice);
                        } else if let Expression::Identifier(id) = inner {
                            if let Some(&slice) = local_fns.get(id.name.as_str()) {
                                out.push(slice);
                            }
                        } else if let Expression::ObjectExpression(oe) = inner {
                            for prop in &oe.properties {
                                if let oxc_ast::ast::ObjectPropertyKind::ObjectProperty(op) = prop {
                                    if let Some(slice) = extract_fn_slice(&op.value) {
                                        out.push(slice);
                                    } else if let Expression::Identifier(id) =
                                        unwrap_ts_expr(&op.value)
                                        && let Some(&slice) = local_fns.get(id.name.as_str())
                                    {
                                        out.push(slice);
                                    }
                                }
                            }
                        }
                    }
                }
                Statement::BlockStatement(bs) => walk(&bs.body, local_fns, out),
                Statement::IfStatement(ifs) => {
                    walk(std::slice::from_ref(&ifs.consequent), local_fns, out);
                    if let Some(alt) = &ifs.alternate {
                        walk(std::slice::from_ref(alt), local_fns, out);
                    }
                }
                Statement::TryStatement(ts) => {
                    walk(&ts.block.body, local_fns, out);
                    if let Some(h) = &ts.handler {
                        walk(&h.body.body, local_fns, out);
                    }
                    if let Some(f) = &ts.finalizer {
                        walk(&f.body, local_fns, out);
                    }
                }
                _ => {}
            }
        }
    }

    walk(stmts, &mut local_fns, &mut out);
    out
}

pub(super) fn lower_ts_stmts<'a>(
    stmts: &'a [Statement<'a>],
    env: &TsLowerEnv<'_, '_>,
    current_method: Option<&str>,
    ctx: &mut TsTryCtx<'a>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    for stmt in stmts {
        match stmt {
            Statement::BlockStatement(bs) => lower_ts_stmts(
                &bs.body,
                env,
                current_method,
                ctx,
                binder,
                cp_count,
                out,
            ),
            Statement::ExpressionStatement(es) => lower_ts_expr(
                &es.expression,
                env,
                current_method,
                ctx,
                binder,
                cp_count,
                out,
            ),
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init {
                        if let oxc_ast::ast::BindingPattern::BindingIdentifier(id) = &decl.id
                            && let Some(cb) = ts_local_callback(init)
                        {
                            ctx.local_callbacks.insert(id.name.to_string(), cb);
                            continue;
                        }
                        lower_ts_expr(init, env, current_method, ctx, binder, cp_count, out);
                    }
                }
            }
            Statement::IfStatement(ifs) => {
                let mut then_body = Vec::new();
                let then_mark = ctx.deferred_settlements.len();
                lower_ts_stmts(
                    std::slice::from_ref(&ifs.consequent),
                    env,
                    current_method,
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
                    lower_ts_stmts(
                        std::slice::from_ref(alt),
                        env,
                        current_method,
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
                    && is_ts_identity_cleanup_guard(&ifs.test, env.field_map, &then_body, &else_body)
                {
                    out.extend(then_body);
                    continue;
                }
                let cond = extract_ts_cond_with_getters(
                    &ifs.test,
                    env.src,
                    env.field_map,
                    env.getters,
                    env.is_react_component,
                    binder,
                    0,
                );
                if let Some(c) = cond {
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
                    let mut dummy_cp = *cp_count;
                    let prev_cleanup = ctx.in_cleanup;
                    ctx.in_cleanup = true;
                    lower_ts_stmts(
                        &fin.body,
                        env,
                        current_method,
                        ctx,
                        binder,
                        &mut dummy_cp,
                        &mut fin_stmts,
                    );
                    ctx.in_cleanup = prev_cleanup;
                }
                let mut catch_stmts = Vec::new();
                if let Some(handler) = &ts.handler {
                    let mut dummy_cp = *cp_count;
                    lower_ts_stmts(
                        &handler.body.body,
                        env,
                        current_method,
                        ctx,
                        binder,
                        &mut dummy_cp,
                        &mut catch_stmts,
                    );
                }
                if !fin_stmts.is_empty() {
                    ctx.finally_stack.push(fin_stmts.clone());
                }
                if !catch_stmts.is_empty() {
                    ctx.catch_stack.push(catch_stmts);
                }
                lower_ts_stmts(
                    &ts.block.body,
                    env,
                    current_method,
                    ctx,
                    binder,
                    cp_count,
                    out,
                );
                if ts.handler.is_some() && !ctx.catch_stack.is_empty() {
                    ctx.catch_stack.pop();
                }
                if !fin_stmts.is_empty() {
                    ctx.finally_stack.pop();
                    out.extend(fin_stmts);
                }
            }
            Statement::ThrowStatement(th) => {
                let mut err_path = ctx.error_cleanup();
                if *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                    // Direct throw unconditionally enters error cleanup
                    out.append(&mut err_path);
                } else {
                    out.push(AbsStmt::ReturnErr(format!(
                        "throw_L{}",
                        byte_offset_to_line(env.src, th.span.start as usize)
                    )));
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    lower_ts_expr(arg, env, current_method, ctx, binder, cp_count, out);
                    if ctx.in_derived_state_from_error {
                        for (k, vexpr) in extract_react_state_object_entries(arg) {
                            if let Some(fld) = env.field_map.get(&k)
                                && let Some(val) = ts_rhs_for_field(vexpr, fld)
                            {
                                out.push(AbsStmt::Assign {
                                    ilvm_field: fld.ilvm_name.clone(),
                                    expr: val,
                                });
                            }
                        }
                    }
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

pub(super) fn lower_ts_expr<'a>(
    expr: &'a Expression<'a>,
    env: &TsLowerEnv<'_, '_>,
    current_method: Option<&str>,
    ctx: &mut TsTryCtx<'a>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    match expr {
        Expression::AssignmentExpression(ae) => {
            lower_ts_expr(&ae.right, env, current_method, ctx, binder, cp_count, out);
            if let Some(raw_fname) = ts_assign_target_this_prop(&ae.left) {
                // Resolve direct field OR backing field of a trivial getter/setter pair (`this.state = X` -> `this._state = X`)
                let resolved_fld = env.field_map.get(&raw_fname).or_else(|| {
                    env.getters
                        .get(&raw_fname)
                        .and_then(|g| ts_expr_this_prop(g))
                        .and_then(|bf| env.field_map.get(&bf))
                });
                if let Some(fld) = resolved_fld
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
            lower_ts_expr(&aw.argument, env, current_method, ctx, binder, cp_count, out);
            if *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                *cp_count += 1;
                out.push(AbsStmt::IoCheckpoint {
                    line: byte_offset_to_line(env.src, aw.span.start as usize),
                    reason: "await".to_string(),
                    on_error: ctx.error_cleanup(),
                    on_cancel: ctx.cancel_cleanup(),
                });
            }
        }
        Expression::CallExpression(ce) => {
            lower_ts_call(ce, env, current_method, ctx, binder, cp_count, out);
        }
        Expression::UnaryExpression(ue) => {
            lower_ts_expr(&ue.argument, env, current_method, ctx, binder, cp_count, out);
        }
        Expression::ChainExpression(ce) => match &ce.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                lower_ts_call(call, env, current_method, ctx, binder, cp_count, out);
            }
            oxc_ast::ast::ChainElement::StaticMemberExpression(sm) => {
                lower_ts_expr(&sm.object, env, current_method, ctx, binder, cp_count, out);
            }
            oxc_ast::ast::ChainElement::ComputedMemberExpression(cm) => {
                lower_ts_expr(&cm.object, env, current_method, ctx, binder, cp_count, out);
                lower_ts_expr(&cm.expression, env, current_method, ctx, binder, cp_count, out);
            }
            oxc_ast::ast::ChainElement::TSNonNullExpression(nn) => {
                lower_ts_expr(&nn.expression, env, current_method, ctx, binder, cp_count, out);
            }
            _ => {}
        },
        Expression::LogicalExpression(le) => {
            lower_ts_expr(&le.left, env, current_method, ctx, binder, cp_count, out);
            lower_ts_expr(&le.right, env, current_method, ctx, binder, cp_count, out);
        }
        Expression::ConditionalExpression(ce) => {
            lower_ts_expr(&ce.test, env, current_method, ctx, binder, cp_count, out);
            lower_ts_expr(&ce.consequent, env, current_method, ctx, binder, cp_count, out);
            lower_ts_expr(&ce.alternate, env, current_method, ctx, binder, cp_count, out);
        }
        Expression::SequenceExpression(se) => {
            for e in &se.expressions {
                lower_ts_expr(e, env, current_method, ctx, binder, cp_count, out);
            }
        }
        Expression::TSAsExpression(a) => {
            lower_ts_expr(&a.expression, env, current_method, ctx, binder, cp_count, out);
        }
        Expression::TSNonNullExpression(n) => {
            lower_ts_expr(&n.expression, env, current_method, ctx, binder, cp_count, out);
        }
        Expression::TSSatisfiesExpression(s) => {
            lower_ts_expr(&s.expression, env, current_method, ctx, binder, cp_count, out);
        }
        Expression::NewExpression(ne) => {
            // Lower `new Promise((resolve, reject) => { ... })` executor callbacks so async TS
            // methods wrapping child_process/socket init in `new Promise(...)` preserve state writes.
            let is_promise_ctor = matches!(
                &ne.callee,
                Expression::Identifier(id) if id.name == "Promise"
            );
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    if is_promise_ctor {
                        match e {
                            Expression::ArrowFunctionExpression(af) => {
                                match &af.body {
                                    oxc_ast::ast::ArrowFunctionBody::FunctionBody(fb) => {
                                        lower_ts_stmts(
                                            &fb.statements,
                                            env,
                                            current_method,
                                            ctx,
                                            binder,
                                            cp_count,
                                            out,
                                        );
                                    }
                                    other => {
                                        if let Some(ex) = other.as_expression() {
                                            lower_ts_expr(
                                                ex,
                                                env,
                                                current_method,
                                                ctx,
                                                binder,
                                                cp_count,
                                                out,
                                            );
                                        }
                                    }
                                }
                                continue;
                            }
                            Expression::FunctionExpression(fe) => {
                                if let Some(body) = &fe.body {
                                    lower_ts_stmts(
                                        &body.statements,
                                        env,
                                        current_method,
                                        ctx,
                                        binder,
                                        cp_count,
                                        out,
                                    );
                                    continue;
                                }
                            }
                            _ => {}
                        }
                    }
                    lower_ts_expr(e, env, current_method, ctx, binder, cp_count, out);
                }
            }
            if env.v06_frontend
                && is_sync_throwing_browser_ctor(expr)
                && *cp_count < MAX_CHECKPOINTS_PER_FLOW
            {
                *cp_count += 1;
                out.push(AbsStmt::IoCheckpoint {
                    line: byte_offset_to_line(env.src, ne.span.start as usize),
                    reason: "browser_ctor_throw".to_string(),
                    on_error: ctx.error_cleanup(),
                    on_cancel: ctx.error_cleanup(),
                });
            }
        }
        Expression::ParenthesizedExpression(pe) => {
            lower_ts_expr(&pe.expression, env, current_method, ctx, binder, cp_count, out)
        }
        _ => {}
    }
}

pub(super) fn lower_ts_settlement_cb<'a>(
    arg_expr: &'a Expression<'a>,
    env: &TsLowerEnv<'_, '_>,
    current_method: Option<&str>,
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
            lower_ts_stmts(s, env, current_method, ctx, binder, &mut dummy_cp, &mut cb_stmts);
        }
        LocalTsCallback::Expr(e) => {
            lower_ts_expr(e, env, current_method, ctx, binder, &mut dummy_cp, &mut cb_stmts);
        }
    }
    ctx.in_cleanup = prev_cleanup;
    if !cb_stmts.is_empty() {
        ctx.deferred_settlements.extend(cb_stmts);
    }
}

pub(super) fn lower_ts_call<'a>(
    ce: &'a CallExpression<'a>,
    env: &TsLowerEnv<'_, '_>,
    current_method: Option<&str>,
    ctx: &mut TsTryCtx<'a>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    // assert(cond) / invariant(cond) precondition guard on tracked fields
    if let Some((cond, _)) = extract_ts_assert_call(ce, env.src, env.field_map) {
        out.push(AbsStmt::If {
            cond: AbsCond::Not(Box::new(cond)),
            then_body: vec![AbsStmt::ReturnErr("assert_failed".to_string())],
            else_body: Vec::new(),
        });
        return;
    }

    // clearTimeout(this.t) / clearInterval(this.t) / cancelAnimationFrame(this.t)
    if let Expression::Identifier(id) = &ce.callee
        && (matches!(id.name.as_str(), "clearTimeout" | "clearInterval")
            || (env.v06_frontend && id.name.as_str() == "cancelAnimationFrame"))
        && let Some(arg_expr) = ce.arguments.first().and_then(|a| a.as_expression())
        && let Some(pname) = ts_expr_this_or_react_prop(arg_expr, env.is_react_component)
        && let Some(fld) = env.field_map.get(&pname)
    {
        out.push(AbsStmt::Assign {
            ilvm_field: fld.ilvm_name.clone(),
            expr: "false".to_string(),
        });
        return;
    }

    if let Some(mem) = ce.callee.as_member_expression() {
        let mname: Option<String> = match mem {
            MemberExpression::StaticMemberExpression(s) => Some(s.property.name.to_string()),
            MemberExpression::PrivateFieldExpression(p) => Some(format!("#{}", p.field.name)),
            _ => None,
        };
        if let Some(mname) = mname {
            // window.clearTimeout(this.t) / globalThis.clearInterval(this.state.t) / window.cancelAnimationFrame(this.t)
            if env.v06_frontend
                && matches!(
                    mname.as_str(),
                    "clearTimeout" | "clearInterval" | "cancelAnimationFrame"
                )
                && let Some(arg_expr) = ce.arguments.first().and_then(|a| a.as_expression())
                && let Some(pname) = ts_expr_this_or_react_prop(arg_expr, env.is_react_component)
                && let Some(fld) = env.field_map.get(&pname)
            {
                out.push(AbsStmt::Assign {
                    ilvm_field: fld.ilvm_name.clone(),
                    expr: "false".to_string(),
                });
                return;
            }
            // React `this.setState({ k: v })` / `this.setState(prev => ({ k: v }))`
            if env.is_react_component
                && matches!(mem.object(), Expression::ThisExpression(_))
                && mname == "setState"
            {
                for (k, vexpr) in extract_set_state_object_entries(ce) {
                    lower_ts_expr(vexpr, env, current_method, ctx, binder, cp_count, out);
                    if let Some(fld) = env.field_map.get(&k)
                        && let Some(val) = ts_rhs_for_field(vexpr, fld)
                    {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: val,
                        });
                    }
                }
                return;
            }
            // Promise settlement chaining: `.finally(cb)` and symmetric `.then(settled, settled)`
            if mname == "finally" {
                lower_ts_expr(mem.object(), env, current_method, ctx, binder, cp_count, out);
                if let Some(cb_arg) = ce.arguments.first().and_then(|a| a.as_expression()) {
                    lower_ts_settlement_cb(cb_arg, env, current_method, ctx, binder, cp_count);
                }
                return;
            }
            if mname == "then" {
                lower_ts_expr(mem.object(), env, current_method, ctx, binder, cp_count, out);
                if let (Some(ok_arg), Some(err_arg)) = (
                    ce.arguments.first().and_then(|a| a.as_expression()),
                    ce.arguments.get(1).and_then(|a| a.as_expression()),
                ) && let (Expression::Identifier(id1), Expression::Identifier(id2)) =
                    (ok_arg, err_arg)
                    && id1.name == id2.name
                {
                    lower_ts_settlement_cb(ok_arg, env, current_method, ctx, binder, cp_count);
                    return;
                }
                return;
            }
            if mname == "catch" {
                lower_ts_expr(mem.object(), env, current_method, ctx, binder, cp_count, out);
                return;
            }
            // super.close() -> inline ancestor clears
            if matches!(mem.object(), Expression::Super(_)) {
                if let Some(stmts) = env.super_clears.get(mname.as_str()) {
                    out.extend(stmts.clone());
                }
                return;
            }
            // Intra-class private/protected helper inlining: `this._helper()` / `this.#helper()`
            if matches!(mem.object(), Expression::ThisExpression(_))
                && current_method != Some(mname.as_str())
                && let Some(helper_stmts) = env.helpers.get(mname.as_str())
            {
                let err_cl = ctx.error_cleanup();
                let cancel_cl = ctx.cancel_cleanup();
                inline_helper_stmts_with_try_ctx(
                    helper_stmts,
                    binder,
                    cp_count,
                    &err_cl,
                    &cancel_cl,
                    env.v06_enabled,
                    out,
                );
                return;
            }
            // this.<field>.<method>(...) or React this.state.<field>.<method>(...)
            if let Some(fname) = ts_expr_this_or_react_prop(mem.object(), env.is_react_component)
                && let Some(fld) = env.field_map.get(&fname)
            {
                match (&fld.domain, mname.as_str()) {
                    (ExtractedFieldDomain::Occupancy, "set" | "add" | "push" | "unshift") => {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "true".to_string(),
                        });
                    }
                    (ExtractedFieldDomain::Presence, "next" | "emit") => {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "true".to_string(),
                        });
                    }
                    (
                        ExtractedFieldDomain::Occupancy | ExtractedFieldDomain::Presence,
                        "clear"
                        | "abort"
                        | "close"
                        | "cancel"
                        | "dispose"
                        | "destroy"
                        | "stop"
                        | "complete"
                        | "unsubscribe"
                        | "removeAllListeners",
                    ) => {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "false".to_string(),
                        });
                    }
                    _ => {}
                }
            } else {
                // Recurse on chained receiver expressions like `a().b()`
                lower_ts_expr(mem.object(), env, current_method, ctx, binder, cp_count, out);
            }
        }
    }

    for arg in &ce.arguments {
        if let Some(e) = arg.as_expression() {
            lower_ts_expr(e, env, current_method, ctx, binder, cp_count, out);
        }
    }
}

pub(super) fn extract_ts_cond(
    expr: &Expression<'_>,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    binder: &mut ExtCondBinder,
) -> Option<AbsCond> {
    let empty_getters = BTreeMap::new();
    extract_ts_cond_with_getters(expr, src, field_map, &empty_getters, false, binder, 0)
}

pub(super) fn extract_ts_cond_with_getters(
    expr: &Expression<'_>,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    getters: &BTreeMap<String, &Expression<'_>>,
    is_react_component: bool,
    binder: &mut ExtCondBinder,
    depth: usize,
) -> Option<AbsCond> {
    match expr {
        Expression::ParenthesizedExpression(p) => extract_ts_cond_with_getters(
            &p.expression,
            src,
            field_map,
            getters,
            is_react_component,
            binder,
            depth,
        ),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            let inner = extract_ts_cond_with_getters(
                &u.argument,
                src,
                field_map,
                getters,
                is_react_component,
                binder,
                depth,
            )?;
            Some(AbsCond::Not(Box::new(inner)))
        }
        Expression::LogicalExpression(le) => {
            let l = extract_ts_cond_with_getters(
                &le.left,
                src,
                field_map,
                getters,
                is_react_component,
                binder,
                depth,
            )?;
            let r = extract_ts_cond_with_getters(
                &le.right,
                src,
                field_map,
                getters,
                is_react_component,
                binder,
                depth,
            )?;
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
            if is_eq || is_ne {
                let lhs_fld = ts_expr_this_or_react_prop(&be.left, is_react_component).and_then(
                    |fname| {
                        field_map.get(&fname).or_else(|| {
                            getters
                                .get(&fname)
                                .and_then(|g| ts_expr_this_or_react_prop(g, is_react_component))
                                .and_then(|bf| field_map.get(&bf))
                        })
                    },
                );
                if let Some(fld) = lhs_fld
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
            }
            let span = oxc_span::GetSpan::span(expr);
            let slice = src
                .get(span.start as usize..span.end as usize)
                .unwrap_or("ext");
            binder.bind(slice.to_string())
        }
        _ => {
            if let Some(fname) = ts_expr_this_or_react_prop(expr, is_react_component) {
                if let Some(fld) = field_map.get(&fname) {
                    return Some(AbsCond::FieldBool {
                        ilvm_field: fld.ilvm_name.clone(),
                        expected: true,
                    });
                }
                if depth < 2
                    && let Some(g_expr) = getters.get(&fname)
                {
                    return extract_ts_cond_with_getters(
                        g_expr,
                        src,
                        field_map,
                        getters,
                        is_react_component,
                        binder,
                        depth + 1,
                    );
                }
            }
            let span = oxc_span::GetSpan::span(expr);
            let slice = src
                .get(span.start as usize..span.end as usize)
                .unwrap_or("ext");
            binder.bind(slice.to_string())
        }
    }
}

fn ts_expr_this_or_react_prop(expr: &Expression<'_>, is_react_component: bool) -> Option<String> {
    if is_react_component
        && let Some(p) = extract_react_this_state_prop(expr)
    {
        return Some(p);
    }
    ts_expr_this_prop(expr)
}

pub(super) fn ts_prop_key_name(key: &oxc_ast::ast::PropertyKey<'_>) -> Option<String> {
    match key {
        oxc_ast::ast::PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        oxc_ast::ast::PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name)),
        _ => None,
    }
}

pub(super) fn ts_expr_this_prop(expr: &Expression<'_>) -> Option<String> {
    match expr {
        Expression::StaticMemberExpression(sm) if matches!(sm.object, Expression::ThisExpression(_)) => {
            Some(sm.property.name.to_string())
        }
        Expression::PrivateFieldExpression(pf) if matches!(pf.object, Expression::ThisExpression(_)) => {
            Some(format!("#{}", pf.field.name))
        }
        Expression::ComputedMemberExpression(cm)
            if matches!(cm.object, Expression::ThisExpression(_)) =>
        {
            if let Expression::Identifier(id) = &cm.expression {
                Some(format!("[{}]", id.name))
            } else {
                None
            }
        }
        Expression::ChainExpression(ce) => match &ce.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(sm)
                if matches!(sm.object, Expression::ThisExpression(_)) =>
            {
                Some(sm.property.name.to_string())
            }
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn ts_assign_target_this_prop(target: &AssignmentTarget<'_>) -> Option<String> {
    match target {
        AssignmentTarget::StaticMemberExpression(sm)
            if matches!(sm.object, Expression::ThisExpression(_)) =>
        {
            Some(sm.property.name.to_string())
        }
        AssignmentTarget::PrivateFieldExpression(pf)
            if matches!(pf.object, Expression::ThisExpression(_)) =>
        {
            Some(format!("#{}", pf.field.name))
        }
        AssignmentTarget::ComputedMemberExpression(cm)
            if matches!(cm.object, Expression::ThisExpression(_)) =>
        {
            if let Expression::Identifier(id) = &cm.expression {
                Some(format!("[{}]", id.name))
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn ts_rhs_for_field(expr: &Expression<'_>, fld: &ExtractedField) -> Option<String> {
    let mut expr = expr;
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            Expression::TSNonNullExpression(n) => expr = &n.expression,
            _ => break,
        }
    }
    match &fld.domain {
        ExtractedFieldDomain::Bool => match expr {
            Expression::BooleanLiteral(b) => Some(if b.value { "true" } else { "false" }.to_string()),
            _ => None,
        },
        ExtractedFieldDomain::Presence => match expr {
            Expression::NullLiteral(_) => Some("false".to_string()),
            Expression::Identifier(id) if id.name == "undefined" => Some("false".to_string()),
            Expression::BooleanLiteral(b) => Some(if b.value { "true" } else { "false" }.to_string()),
            _ => Some("true".to_string()),
        },
        ExtractedFieldDomain::Occupancy => match expr {
            Expression::NewExpression(ne) => {
                if let Expression::Identifier(id) = &ne.callee
                    && matches!(id.name.as_str(), "Map" | "Set" | "WeakMap" | "WeakSet" | "Array")
                    && ne.arguments.is_empty()
                {
                    return Some("false".to_string());
                }
                None
            }
            Expression::ArrayExpression(ae) if ae.elements.is_empty() => Some("false".to_string()),
            Expression::NullLiteral(_) => Some("false".to_string()),
            Expression::Identifier(id) if id.name == "undefined" => Some("false".to_string()),
            _ => None,
        },
        ExtractedFieldDomain::Enum {
            enum_name,
            variants,
        } => match_ts_enum_expr_variant(expr, enum_name, variants),
    }
}

