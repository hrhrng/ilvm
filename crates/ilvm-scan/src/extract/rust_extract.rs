use std::collections::{BTreeMap, BTreeSet};

use syn::spanned::Spanned;
use syn::{Block, Expr, ImplItem, Item, Pat, Stmt, UnOp};

use crate::model::{AstStateField, Language, TypeStateMatrix};
use crate::workspace::{
    normalize_rel_path, peel_rust_wrapper_inner_type, rust_same_module_family,
};
use super::annotations::*;
use super::assertions::*;
use super::ir_render::*;
use super::util::*;
use super::{
    AbsCond, AbsStmt, ExtractedField, ExtractedFieldDomain, ExtractedFlow, ExtractedFsm,
    ExtractedInvariant, ExtractedLiveness, ExtractedParam, MAX_CHECKPOINTS_PER_FLOW,
    MAX_EXT_PARAMS_PER_FLOW, MAX_FLOWS_PER_TYPE, RustWorkspacePreIndex,
    build_rust_workspace_pre_index,
};

pub(super) fn extract_rust_fsm(
    all_files: &[(&str, &str)],
    matrix: &TypeStateMatrix,
    rust_pre_index: Option<&RustWorkspacePreIndex>,
    v06_enabled: bool,
    sync_fsm_enabled: bool,
) -> Result<ExtractedFsm, String> {
    // 1. Reuse workspace-wide enum index (zero cross-crate recall loss) and parse ONLY the
    //    target file + its Rust module family instead of re-parsing the entire workspace per type.
    let owned_index;
    let pre_index = match rust_pre_index {
        Some(idx) => idx,
        None => {
            owned_index = build_rust_workspace_pre_index(all_files);
            &owned_index
        }
    };
    let workspace_enums = &pre_index.workspace_enums;
    let target_file_norm = normalize_rel_path(&matrix.file);

    let mut parsed_files: Vec<(&str, syn::File)> = Vec::new();
    for &(file_idx, ref p_norm) in &pre_index.rust_files {
        if *p_norm != target_file_norm && !rust_same_module_family(p_norm, &target_file_norm) {
            continue;
        }
        let (path, src) = all_files[file_idx];
        let Ok(f) = syn::parse_file(src) else {
            continue;
        };
        parsed_files.push((path, f));
    }

    // 2. Locate target struct definition and inspect enum-typed fields, direct std state fields,
    // and wrapper inner fields (so even clean explicit-enum structs not flagged by `fsm-scan`
    // extract all their `bool`/`Option`/collection/handle fields faithfully!).
    let mut struct_enum_fields: Vec<(String, String)> = Vec::new();
    let mut direct_ast_fields: Vec<AstStateField> = Vec::new();
    let mut wrapper_field_names: BTreeSet<String> = BTreeSet::new();
    let mut used_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut derives_default = false;

    let mut struct_line_ranges: Vec<(&str, Vec<(usize, usize)>)> = Vec::new();
    let mut target_struct_ranges: Vec<(usize, usize)> = Vec::new();
    for (path, f) in &parsed_files {
        if normalize_rel_path(path) != target_file_norm {
            continue;
        }
        for item in &f.items {
            if let Item::Struct(st) = item
                && st.ident == matrix.type_name
            {
                let start = st.span().start().line;
                let end = st.span().end().line.max(start);
                target_struct_ranges.push((start, end));
                if rust_attrs_derive_default(&st.attrs) {
                    derives_default = true;
                }
                if let syn::Fields::Named(named) = &st.fields {
                    for fld in &named.named {
                        let Some(ident) = &fld.ident else { continue };
                        let fname = ident.to_string();
                        let ty_str = compact_rust_type(&fld.ty);
                        let base_ty = ty_str
                            .split('<')
                            .next()
                            .unwrap_or(&ty_str)
                            .rsplit("::")
                            .next()
                            .unwrap_or(&ty_str)
                            .trim();
                        if let Some(vars) = workspace_enums.get(base_ty)
                            && vars.len() >= 2
                            && vars.len() <= 16
                        {
                            let safe_enum = sanitize_pascal_ident(base_ty, "E");
                            let safe_vars: Vec<String> = vars
                                .iter()
                                .map(|v| sanitize_pascal_ident(v, "V"))
                                .collect();
                            used_enums.insert(safe_enum.clone(), safe_vars);
                            struct_enum_fields.push((fname.clone(), safe_enum));
                        } else if let Some(kind) = classify_rust_field_kind(base_ty) {
                            let mut synthetic = AstStateField {
                                name: fname.clone(),
                                ty: ty_str.clone(),
                                kind: kind.to_string(),
                                populated_in: BTreeSet::new(),
                                cleared_in: BTreeSet::new(),
                                read_in: BTreeSet::new(),
                                guarded_in: BTreeSet::new(),
                            };
                            // Mark synthetic fields as potentially mutated; post-flow pruning removes unused ones.
                            synthetic.populated_in.insert("<ast>".to_string());
                            direct_ast_fields.push(synthetic);
                        }
                        if peel_rust_wrapper_inner_type(&ty_str).is_some() {
                            wrapper_field_names.insert(fname);
                        }
                    }
                }
            }
        }
    }

    let combined_state_fields = if matrix.state_fields.is_empty() {
        direct_ast_fields
    } else {
        let mut merged = matrix.state_fields.clone();
        for df in direct_ast_fields {
            if !merged.iter().any(|m| m.name == df.name) {
                merged.push(df);
            }
        }
        merged
    };

    let mut fields =
        build_extracted_fields(&combined_state_fields, &used_enums, &struct_enum_fields);
    let sync_analysis_opt = if sync_fsm_enabled {
        let mut target_st: Option<&syn::ItemStruct> = None;
        let mut meths: Vec<(&str, &syn::ImplItemFn)> = Vec::new();
        for (path, f) in &parsed_files {
            let p_norm = normalize_rel_path(path);
            for item in &f.items {
                match item {
                    Item::Struct(st)
                        if p_norm == target_file_norm && st.ident == matrix.type_name =>
                    {
                        target_st = Some(st);
                    }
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
                        if base_self == matrix.type_name {
                            for assoc in &imp.items {
                                if let ImplItem::Fn(m) = assoc
                                    && m.sig
                                        .inputs
                                        .first()
                                        .is_some_and(|a| matches!(a, syn::FnArg::Receiver(_)))
                                {
                                    meths.push((path, m));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        target_st.map(|st| {
            crate::sync_fsm::analyze_rust_struct_sync(st, &matrix.file, &meths)
        })
    } else {
        None
    };
    let has_sync_fsm = sync_analysis_opt
        .as_ref()
        .is_some_and(|a| a.has_any_closable_chan_or_lock_ops());
    if fields.is_empty() && !has_sync_fsm {
        return Err(format!(
            "type `{}` has no extractable finite state fields",
            matrix.type_name
        ));
    }
    let field_map: BTreeMap<String, ExtractedField> = fields
        .iter()
        .map(|f| (f.source_name.clone(), f.clone()))
        .collect();

    // 3. Collect outer wrapper structs in the same module family that wrap `matrix.type_name`
    //    inside `Mutex<T>` / `Arc<Mutex<T>>` / `RwLock<T>` / `RefCell<T>` (e.g., `JwtBearerGrant`
    //    holding `cache: Mutex<Cache>`) so wrapper methods mutating `Cache` are faithfully modeled.
    let mut outer_wrappers: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (_, f) in &parsed_files {
        collect_rust_outer_wrappers(&f.items, &matrix.type_name, &mut outer_wrappers);
    }

    // 4. Collect all matching `impl` / `impl Drop` blocks (and outer wrapper `impl`s) across same module family
    let mut flows: Vec<ExtractedFlow> = Vec::new();
    let mut has_teardown = false;
    let mut init_overrides: BTreeMap<String, String> = BTreeMap::new();
    let mut used_flow_names: BTreeSet<String> = BTreeSet::new();
    let mut ctor_candidates: Vec<(String, Vec<ExtractedParam>)> = Vec::new();
    let mut impls_default = derives_default;
    let mut adopted_fields: BTreeSet<String> = BTreeSet::new();
    let mut overwritten_presence_fields: BTreeSet<String> = BTreeSet::new();

    // Method lookup from matrix to know which methods are structurally teardown/constructor
    let matrix_methods: BTreeMap<&str, &crate::model::MethodFieldSummary> = matrix
        .methods
        .iter()
        .map(|m| (m.method_name.as_str(), m))
        .collect();

    for (path, f) in &parsed_files {
        let p_norm = normalize_rel_path(path);
        if p_norm != target_file_norm && !rust_same_module_family(&p_norm, &target_file_norm) {
            continue;
        }
        collect_rust_impls(
            &f.items,
            &matrix.type_name,
            &field_map,
            &wrapper_field_names,
            &outer_wrappers,
            &matrix_methods,
            &mut init_overrides,
            &mut flows,
            &mut has_teardown,
            &mut used_flow_names,
            &mut ctor_candidates,
            &mut impls_default,
            &mut adopted_fields,
            &mut overwritten_presence_fields,
            v06_enabled,
        );
    }

    // Pick best constructor structurally: prefer fewest parameters (0-arg first),
    // falling back to `Default::default` when implemented/derived.
    ctor_candidates.sort_by_key(|(name, params)| (params.len(), name.clone()));
    let (ctor_name, ctor_params, is_default_constructible) =
        if let Some((cname, cparams)) = ctor_candidates.into_iter().next() {
            let zero_arg = cparams.is_empty();
            if !zero_arg && impls_default {
                (Some("default".to_string()), Vec::new(), true)
            } else {
                (Some(cname), cparams, zero_arg || impls_default)
            }
        } else if impls_default {
            (Some("default".to_string()), Vec::new(), true)
        } else {
            (None, Vec::new(), false)
        };

    // Apply constructor initial values first so assertion invariant mining evaluates exact `Init`.
    for fld in &mut fields {
        if let Some(init_val) = init_overrides.get(&fld.source_name) {
            fld.init_expr = init_val.clone();
        }
    }

    // Collect `@ilvm-invariant` / `@ilvm-eventually` comment annotations and sound relational
    // `assert!` / `debug_assert!` invariants across the target struct and all matching `impl` blocks.
    let mut user_invariants: Vec<ExtractedInvariant> = Vec::new();
    let mut user_liveness: Vec<ExtractedLiveness> = Vec::new();
    let mut used_inv_ids: BTreeSet<String> = BTreeSet::new();
    let mut seen_inv_exprs: BTreeSet<String> = BTreeSet::new();
    let mut inv_seq = 1usize;
    let mut live_seq = 1usize;
    let has_rust_lifetime_end = flows
        .iter()
        .any(|f| f.is_drop || f.consumes_self_terminally);
    let mut raw_assert_conds: Vec<(AbsCond, usize, bool)> = Vec::new();

    for (path, f) in &parsed_files {
        let p_norm = normalize_rel_path(path);
        if p_norm != target_file_norm && !rust_same_module_family(&p_norm, &target_file_norm) {
            continue;
        }
        let mut ranges: Vec<(usize, usize)> = if p_norm == target_file_norm {
            target_struct_ranges.clone()
        } else {
            Vec::new()
        };
        collect_rust_impl_spans_and_asserts(
            &f.items,
            &matrix.type_name,
            &field_map,
            &wrapper_field_names,
            &mut ranges,
            &mut raw_assert_conds,
        );
        if !ranges.is_empty() {
            struct_line_ranges.push((path, ranges));
        }
    }
    for (path, ranges) in &struct_line_ranges {
        if let Some((_, src_text)) = all_files.iter().find(|(p, _)| *p == *path) {
            collect_annotation_invariants(
                src_text,
                ranges,
                &fields,
                &used_enums,
                has_teardown,
                has_rust_lifetime_end,
                &mut inv_seq,
                &mut live_seq,
                &mut used_inv_ids,
                &mut seen_inv_exprs,
                &mut user_invariants,
                &mut user_liveness,
            )?;
        }
    }
    let mut assert_seq = 1usize;
    for (cond, line, in_inv_method) in raw_assert_conds {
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

    let mut referenced_fields = BTreeSet::new();
    for fl in &flows {
        collect_referenced_fields_stmts(&fl.body, &mut referenced_fields);
    }
    for inv in &user_invariants {
        collect_ident_tokens(&inv.expr, &mut referenced_fields);
    }
    for lv in &user_liveness {
        if let Some(trig) = &lv.trigger {
            collect_ident_tokens(trig, &mut referenced_fields);
        }
        collect_ident_tokens(&lv.goal, &mut referenced_fields);
    }
    if !referenced_fields.is_empty() {
        fields.retain(|f| referenced_fields.contains(&f.ilvm_name));
    }

    flows.truncate(MAX_FLOWS_PER_TYPE);

    let mut fsm = ExtractedFsm {
        file: matrix.file.clone(),
        line: matrix.line,
        language: Language::Rust,
        type_name: matrix.type_name.clone(),
        module_name: to_snake_module(&matrix.type_name),
        enums: used_enums,
        fields,
        has_teardown,
        ctor_name,
        ctor_params,
        is_default_constructible,
        flows,
        user_invariants,
        user_liveness,
        adopted_fields,
        overwritten_presence_fields,
        ilvm_source: String::new(),
    };
    if let Some(ref sa) = sync_analysis_opt {
        crate::sync_fsm::inject_sync_into_extracted_fsm(&mut fsm, sa);
    }
    if fsm.fields.is_empty() {
        return Err(format!(
            "type `{}` has no extractable finite state fields",
            matrix.type_name
        ));
    }
    Ok(fsm)
}

pub(super) fn collect_rust_outer_wrappers(
    items: &[Item],
    target_type: &str,
    out: &mut BTreeMap<String, BTreeSet<String>>,
) {
    for item in items {
        match item {
            Item::Struct(st) if st.ident != target_type => {
                if let syn::Fields::Named(named) = &st.fields {
                    for fld in &named.named {
                        let Some(ident) = &fld.ident else { continue };
                        let ty_str = compact_rust_type(&fld.ty);
                        if peel_rust_wrapper_inner_type(&ty_str).as_deref() == Some(target_type) {
                            out.entry(st.ident.to_string())
                                .or_default()
                                .insert(ident.to_string());
                        }
                    }
                }
            }
            Item::Mod(m) => {
                if let Some((_, sub)) = &m.content {
                    collect_rust_outer_wrappers(sub, target_type, out);
                }
            }
            _ => {}
        }
    }
}

pub(super) fn collect_rust_enums(items: &[Item], out: &mut BTreeMap<String, Vec<String>>) {
    for item in items {
        match item {
            Item::Enum(en) => {
                let vars: Vec<String> = en.variants.iter().map(|v| v.ident.to_string()).collect();
                if vars.len() >= 2 {
                    out.entry(en.ident.to_string()).or_insert(vars);
                }
            }
            Item::Mod(m) => {
                if let Some((_, sub)) = &m.content {
                    collect_rust_enums(sub, out);
                }
            }
            _ => {}
        }
    }
}

pub(super) fn rust_attrs_derive_default(attrs: &[syn::Attribute]) -> bool {
    for attr in attrs {
        if !attr.path().is_ident("derive") {
            continue;
        }
        let mut found = false;
        let _ = attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("Default") {
                found = true;
            }
            Ok(())
        });
        if found {
            return true;
        }
    }
    false
}

pub(super) fn rust_sig_returns_self(output: &syn::ReturnType, target_type: &str) -> bool {
    let syn::ReturnType::Type(_, ty) = output else {
        return false;
    };
    let s = compact_rust_type(ty);
    s == "Self" || s == target_type
}

/// True if a method returns `Self` / `target_type` directly OR wrapped in `Result<Self, _>` /
/// `Option<Self>` (fluent/fallible builder that hands ownership back to the caller).
pub(super) fn rust_sig_returns_self_or_wrapped(output: &syn::ReturnType, target_type: &str) -> bool {
    let syn::ReturnType::Type(_, ty) = output else {
        return false;
    };
    let s = compact_rust_type(ty);
    if s == "Self" || s == target_type {
        return true;
    }
    if let Some((_, inner)) = s.split_once('<')
        && let Some(inner) = inner.strip_suffix('>')
    {
        let first_arg = inner.split(',').next().unwrap_or("").trim();
        let first_base = first_arg
            .split('<')
            .next()
            .unwrap_or(first_arg)
            .rsplit("::")
            .next()
            .unwrap_or(first_arg)
            .trim();
        if first_base == "Self" || first_base == target_type {
            return true;
        }
    }
    false
}

pub(super) fn rust_sig_returns_result(output: &syn::ReturnType) -> bool {
    let syn::ReturnType::Type(_, ty) = output else {
        return false;
    };
    let s = compact_rust_type(ty);
    let base = s.split('<').next().unwrap_or(&s).rsplit("::").next().unwrap_or(&s);
    base == "Result"
}

pub(super) fn extract_rust_fn_params(
    sig: &syn::Signature,
    v06_enabled: bool,
) -> (bool, bool, Vec<ExtractedParam>) {
    let mut is_mut_self = false;
    let mut consumes_self = false;
    let mut params = Vec::new();
    for arg in &sig.inputs {
        match arg {
            syn::FnArg::Receiver(r) => {
                if r.reference.is_some() {
                    consumes_self = false;
                    is_mut_self = r.mutability.is_some();
                } else if v06_enabled && r.colon_token.is_some() {
                    // Explicit arbitrary self types like `self: Pin<&mut Self>`, `self: &mut Self`,
                    // `self: Arc<Self>`, `self: Rc<Self>` do NOT consume `self` by value.
                    let ty_s = compact_rust_type(&r.ty);
                    let is_borrowed_or_pinned = ty_s.contains('&')
                        || ty_s.starts_with("Pin<")
                        || ty_s.starts_with("Arc<")
                        || ty_s.starts_with("Rc<");
                    consumes_self = !is_borrowed_or_pinned;
                    is_mut_self = r.mutability.is_some() || ty_s.contains("&mut");
                } else {
                    consumes_self = true;
                    is_mut_self = r.mutability.is_some();
                }
            }
            syn::FnArg::Typed(pt) => {
                let pname = match pt.pat.as_ref() {
                    Pat::Ident(pi) => pi.ident.to_string(),
                    _ => format!("arg_{}", params.len()),
                };
                params.push(ExtractedParam {
                    name: pname,
                    ty: compact_rust_type(&pt.ty),
                    has_default: false,
                });
            }
        }
    }
    (is_mut_self, consumes_self, params)
}

pub(super) struct RustLowerState<'a> {
    pub(super) guard_aliases: BTreeSet<String>,
    pub(super) binder: ExtCondBinder,
    pub(super) cp_count: usize,
    pub(super) adopted_fields: &'a mut BTreeSet<String>,
    pub(super) overwritten_presence_fields: &'a mut BTreeSet<String>,
    pub(super) v06_enabled: bool,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_rust_impls(
    items: &[Item],
    target_type: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    outer_wrappers: &BTreeMap<String, BTreeSet<String>>,
    matrix_methods: &BTreeMap<&str, &crate::model::MethodFieldSummary>,
    init_overrides: &mut BTreeMap<String, String>,
    flows: &mut Vec<ExtractedFlow>,
    has_teardown: &mut bool,
    used_flow_names: &mut BTreeSet<String>,
    ctor_candidates: &mut Vec<(String, Vec<ExtractedParam>)>,
    impls_default: &mut bool,
    adopted_fields: &mut BTreeSet<String>,
    overwritten_presence_fields: &mut BTreeSet<String>,
    v06_enabled: bool,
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
                let (is_outer_wrapper, active_wrapper_fields): (bool, &BTreeSet<String>) =
                    if base_self == target_type {
                        (false, wrapper_fields)
                    } else if let Some(outer_wfs) = outer_wrappers.get(base_self) {
                        (true, outer_wfs)
                    } else {
                        continue;
                    };
                let is_drop_impl = !is_outer_wrapper
                    && imp.trait_.as_ref().is_some_and(|(_, path, _)| {
                        path.segments.last().is_some_and(|s| s.ident == "Drop")
                    });
                let is_default_impl = !is_outer_wrapper
                    && imp.trait_.as_ref().is_some_and(|(_, path, _)| {
                        path.segments.last().is_some_and(|s| s.ident == "Default")
                    });
                if is_default_impl {
                    *impls_default = true;
                }

                for assoc in &imp.items {
                    let ImplItem::Fn(method) = assoc else {
                        continue;
                    };
                    let mname = method.sig.ident.to_string();
                    let has_self = method
                        .sig
                        .inputs
                        .first()
                        .is_some_and(|a| matches!(a, syn::FnArg::Receiver(_)));

                    if !has_self {
                        if !is_outer_wrapper {
                            // Constructor: inspect struct literal initializers for `Self { ... }`
                            extract_rust_ctor_inits(&method.block, field_map, init_overrides);
                            if imp.trait_.is_none()
                                && rust_sig_returns_self(&method.sig.output, target_type)
                            {
                                let (_, _, cparams) = extract_rust_fn_params(&method.sig, v06_enabled);
                                ctor_candidates.push((mname, cparams));
                            }
                        }
                        continue;
                    }

                    let qual_name = format!("{base_self}::{mname}");
                    let meta = if is_outer_wrapper {
                        matrix_methods
                            .get(qual_name.as_str())
                            .or_else(|| matrix_methods.get(mname.as_str()))
                            .copied()
                    } else {
                        matrix_methods.get(mname.as_str()).copied()
                    };
                    if meta.is_some_and(|m| m.is_constructor || m.is_fluent_builder_step) {
                        continue;
                    }

                    let is_teardown = is_drop_impl || meta.is_some_and(|m| m.is_teardown);
                    let mut state = RustLowerState {
                        guard_aliases: BTreeSet::new(),
                        binder: ExtCondBinder::new(),
                        cp_count: 0,
                        adopted_fields,
                        overwritten_presence_fields,
                        v06_enabled,
                    };
                    let mut body = Vec::new();
                    lower_rust_block(
                        &method.block,
                        field_map,
                        active_wrapper_fields,
                        &mut state,
                        &mut body,
                    );
                    let body = prune_noop_stmts(body);
                    let outer_emit = if is_outer_wrapper {
                        has_field_assign(&body)
                    } else {
                        has_effect_or_assign(&body) || is_drop_impl
                    };
                    if outer_emit {
                        let ext_params = retain_used_ext_params(&body, state.binder.params);
                        let (is_mut_self, consumes_self, params) =
                            extract_rust_fn_params(&method.sig, v06_enabled);
                        let consumes_self_terminally = !is_outer_wrapper
                            && consumes_self
                            && !rust_sig_returns_self_or_wrapped(&method.sig.output, target_type);
                        let returns_result = rust_sig_returns_result(&method.sig.output);

                        if is_teardown {
                            *has_teardown = true;
                        }
                        let base_flow = if is_drop_impl {
                            "drop".to_string()
                        } else if is_teardown {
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

                        flows.push(ExtractedFlow {
                            source_name: if is_outer_wrapper {
                                qual_name.clone()
                            } else {
                                mname.clone()
                            },
                            ilvm_name,
                            line: method.sig.ident.span().start().line,
                            is_async: method.sig.asyncness.is_some(),
                            is_teardown,
                            is_drop: is_drop_impl,
                            is_mut_self,
                            consumes_self,
                            consumes_self_terminally,
                            returns_result,
                            params,
                            ext_params,
                            body,
                        });
                    }

                    // v0.6 Returned Closures & Disposal Callbacks (Issue #5):
                    if v06_enabled && !is_outer_wrapper && !is_drop_impl {
                        let ret_closures = collect_rust_returned_closures(&method.block);
                        let mut seen_ret_bodies: Vec<Vec<AbsStmt>> = Vec::new();
                        for (ret_is_async, ret_line, ret_expr) in ret_closures {
                            let mut rstate = RustLowerState {
                                guard_aliases: BTreeSet::new(),
                                binder: ExtCondBinder::new(),
                                cp_count: 0,
                                adopted_fields,
                                overwritten_presence_fields,
                                v06_enabled,
                            };
                            let mut rbody = Vec::new();
                            lower_rust_expr(
                                ret_expr,
                                field_map,
                                active_wrapper_fields,
                                &mut rstate,
                                &mut rbody,
                            );
                            let rbody = prune_noop_stmts(rbody);
                            if !has_effect_or_assign(&rbody) || seen_ret_bodies.contains(&rbody) {
                                continue;
                            }
                            seen_ret_bodies.push(rbody.clone());
                            let rext = retain_used_ext_params(&rbody, rstate.binder.params);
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
                                line: ret_line,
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
            Item::Mod(m) => {
                if let Some((_, sub)) = &m.content {
                    collect_rust_impls(
                        sub,
                        target_type,
                        field_map,
                        wrapper_fields,
                        outer_wrappers,
                        matrix_methods,
                        init_overrides,
                        flows,
                        has_teardown,
                        used_flow_names,
                        ctor_candidates,
                        impls_default,
                        adopted_fields,
                        overwritten_presence_fields,
                        v06_enabled,
                    );
                }
            }
            _ => {}
        }
    }
}

pub(super) fn collect_rust_returned_closures(block: &Block) -> Vec<(bool, usize, &Expr)> {
    let mut out = Vec::new();
    fn inspect_ret<'a>(expr: &'a Expr, out: &mut Vec<(bool, usize, &'a Expr)>) {
        match expr {
            Expr::Closure(cl) => {
                out.push((false, cl.span().start().line, &cl.body));
            }
            Expr::Paren(p) => inspect_ret(&p.expr, out),
            Expr::Call(c) => {
                // Box::new(move || { ... })
                if c.args.len() == 1
                    && let Some(arg) = c.args.first()
                {
                    inspect_ret(arg, out);
                }
            }
            _ => {}
        }
    }
    fn walk_block<'a>(block: &'a Block, out: &mut Vec<(bool, usize, &'a Expr)>) {
        for (idx, stmt) in block.stmts.iter().enumerate() {
            match stmt {
                Stmt::Expr(Expr::Return(er), _) => {
                    if let Some(inner) = &er.expr {
                        inspect_ret(inner, out);
                    }
                }
                Stmt::Expr(expr, None) if idx + 1 == block.stmts.len() => {
                    inspect_ret(expr, out);
                }
                Stmt::Expr(Expr::If(ei), _) => {
                    walk_block(&ei.then_branch, out);
                    if let Some((_, eb)) = &ei.else_branch
                        && let Expr::Block(b) = eb.as_ref()
                    {
                        walk_block(&b.block, out);
                    }
                }
                Stmt::Expr(Expr::Block(b), _) => walk_block(&b.block, out),
                _ => {}
            }
        }
    }
    walk_block(block, &mut out);
    out
}

pub(super) fn extract_rust_ctor_inits(
    block: &Block,
    field_map: &BTreeMap<String, ExtractedField>,
    init_overrides: &mut BTreeMap<String, String>,
) {
    for stmt in &block.stmts {
        if let Stmt::Expr(expr, _) = stmt {
            scan_rust_struct_init(expr, field_map, init_overrides);
        } else if let Stmt::Local(local) = stmt
            && let Some(init) = &local.init
        {
            scan_rust_struct_init(&init.expr, field_map, init_overrides);
        }
    }
}

pub(super) fn scan_rust_struct_init(
    expr: &Expr,
    field_map: &BTreeMap<String, ExtractedField>,
    out: &mut BTreeMap<String, String>,
) {
    match expr {
        Expr::Struct(es) => {
            for fv in &es.fields {
                if let syn::Member::Named(id) = &fv.member {
                    let name = id.to_string();
                    if let Some(fld) = field_map.get(&name)
                        && let Some(val) = rust_rhs_for_field(&fv.expr, fld)
                    {
                        out.insert(name, val);
                    }
                }
            }
        }
        Expr::Call(ec) => {
            for a in &ec.args {
                scan_rust_struct_init(a, field_map, out);
            }
        }
        Expr::Block(eb) => extract_rust_ctor_inits(&eb.block, field_map, out),
        Expr::Return(er) => {
            if let Some(e) = &er.expr {
                scan_rust_struct_init(e, field_map, out);
            }
        }
        _ => {}
    }
}

pub(super) fn lower_rust_block(
    block: &Block,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    state: &mut RustLowerState<'_>,
    out: &mut Vec<AbsStmt>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Local(local) => {
                if let Some(init) = &local.init {
                    let locks_wrapper = rust_expr_locks_wrapper(&init.expr, wrapper_fields);
                    if let Pat::Ident(pi) = &local.pat
                        && locks_wrapper
                    {
                        state.guard_aliases.insert(pi.ident.to_string());
                    }
                    // Acquiring the lock at method entry before any state mutation cannot leave
                    // torn state on cancel; skip emitting a redundant pre-mutation checkpoint so
                    // real post-mutation `.await` checkpoints stay within budget.
                    if !(locks_wrapper && out.is_empty()) {
                        lower_rust_expr(&init.expr, field_map, wrapper_fields, state, out);
                    }
                    if let Some((_, diverge)) = &init.diverge {
                        let mut div_body = Vec::new();
                        lower_rust_expr(diverge, field_map, wrapper_fields, state, &mut div_body);
                        if !div_body.is_empty()
                            && let Some(c) = state
                                .binder
                                .bind(format!("let_else_L{}", diverge.span().start().line))
                        {
                            out.push(AbsStmt::If {
                                cond: c,
                                then_body: div_body,
                                else_body: Vec::new(),
                            });
                        }
                    }
                }
            }
            Stmt::Expr(expr, _) => {
                lower_rust_expr(expr, field_map, wrapper_fields, state, out);
            }
            _ => {}
        }
    }
}

pub(super) fn lower_rust_expr(
    expr: &Expr,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    state: &mut RustLowerState<'_>,
    out: &mut Vec<AbsStmt>,
) {
    match expr {
        Expr::Assign(assign) => {
            // Evaluate RHS side effects (e.g., `self.x = io().await?`) first
            lower_rust_expr(&assign.right, field_map, wrapper_fields, state, out);
            if let Some(fname) =
                rust_field_access(&assign.left, wrapper_fields, &state.guard_aliases)
                && let Some(fld) = field_map.get(&fname)
                && let Some(val) = rust_rhs_for_field(&assign.right, fld)
            {
                if matches!(fld.domain, ExtractedFieldDomain::Presence) && val == "true" {
                    state
                        .overwritten_presence_fields
                        .insert(fld.ilvm_name.clone());
                }
                out.push(AbsStmt::Assign {
                    ilvm_field: fld.ilvm_name.clone(),
                    expr: val,
                });
            }
        }
        Expr::MethodCall(mc) => {
            // Check receiver & args first for nested `.await` / `?`
            lower_rust_expr(&mc.receiver, field_map, wrapper_fields, state, out);
            for arg in &mc.args {
                lower_rust_expr(arg, field_map, wrapper_fields, state, out);
            }
            let mname = mc.method.to_string();
            if let Some(fname) =
                rust_field_access(&mc.receiver, wrapper_fields, &state.guard_aliases)
                && let Some(fld) = field_map.get(&fname)
            {
                match (&fld.domain, mname.as_str()) {
                    (ExtractedFieldDomain::Presence, "take" | "abort" | "cancel" | "close") => {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "false".to_string(),
                        });
                    }
                    (ExtractedFieldDomain::Presence, "get_or_insert" | "get_or_insert_with") => {
                        state.adopted_fields.insert(fld.ilvm_name.clone());
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "true".to_string(),
                        });
                    }
                    (ExtractedFieldDomain::Presence, "replace" | "insert" | "set") => {
                        state
                            .overwritten_presence_fields
                            .insert(fld.ilvm_name.clone());
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "true".to_string(),
                        });
                    }
                    (ExtractedFieldDomain::Occupancy, "clear" | "drain") => {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "false".to_string(),
                        });
                    }
                    (
                        ExtractedFieldDomain::Occupancy,
                        "insert" | "push" | "push_back" | "push_front" | "extend",
                    ) => {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "true".to_string(),
                        });
                    }
                    (ExtractedFieldDomain::Bool, "store" | "swap") => {
                        if let Some(first_arg) = mc.args.first()
                            && let Some(val) = rust_rhs_for_field(first_arg, fld)
                        {
                            out.push(AbsStmt::Assign {
                                ilvm_field: fld.ilvm_name.clone(),
                                expr: val,
                            });
                        }
                    }
                    _ => {}
                }
            }
        }
        Expr::If(eif) => {
            let cond = extract_rust_cond(
                &eif.cond,
                field_map,
                wrapper_fields,
                &state.guard_aliases,
                &mut state.binder,
            );
            let mut cond_effects = Vec::new();
            if let Expr::Let(el) = &*eif.cond {
                lower_rust_expr(&el.expr, field_map, wrapper_fields, state, &mut cond_effects);
            }
            let mut then_body = Vec::new();
            lower_rust_block(&eif.then_branch, field_map, wrapper_fields, state, &mut then_body);
            let mut else_body = Vec::new();
            if let Some((_, else_expr)) = &eif.else_branch {
                lower_rust_expr(else_expr, field_map, wrapper_fields, state, &mut else_body);
            }
            if !cond_effects.is_empty() {
                if then_body.is_empty() && else_body.is_empty() {
                    // Idiomatic `if let Some(x) = self.inner.borrow_mut().take() { x.cleanup(); }`:
                    // lower the `.take()` effect directly without a dead empty `if`.
                    out.extend(cond_effects);
                    return;
                }
                let clears_tested_presence = matches!(
                    (&cond, cond_effects.as_slice()),
                    (
                        Some(AbsCond::FieldBool {
                            ilvm_field: c_fld,
                            expected: true,
                        }),
                        [AbsStmt::Assign {
                            ilvm_field: a_fld,
                            expr,
                        }]
                    ) if c_fld == a_fld && expr == "false"
                );
                if clears_tested_presence {
                    // Preserve pre-take guard evaluation: test `if has_x`, then clear `has_x = false`
                    // at the entry of `then_body` (in `else_body`, `has_x` is already `false`).
                    cond_effects.extend(then_body);
                    then_body = cond_effects;
                } else {
                    out.extend(cond_effects);
                }
            }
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
        Expr::Match(em) => {
            if let Some(fname) = rust_field_access(&em.expr, wrapper_fields, &state.guard_aliases)
                && let Some(fld) = field_map.get(&fname)
            {
                let mut chain: Option<AbsStmt> = None;
                for arm in em.arms.iter().rev() {
                    let mut arm_body = Vec::new();
                    lower_rust_expr(&arm.body, field_map, wrapper_fields, state, &mut arm_body);
                    if let Some(cond) = rust_pat_cond(&arm.pat, fld) {
                        let else_body = chain.into_iter().collect();
                        chain = Some(AbsStmt::If {
                            cond,
                            then_body: arm_body,
                            else_body,
                        });
                    } else if chain.is_none() {
                        // Wildcard fallback arm
                        if !arm_body.is_empty() {
                            // Wrap if outer arms exist; otherwise append directly
                            if let Some(c) = state.binder.bind(format!("match_default_{fname}")) {
                                chain = Some(AbsStmt::If {
                                    cond: c,
                                    then_body: arm_body,
                                    else_body: Vec::new(),
                                });
                            }
                        }
                    }
                }
                if let Some(st) = chain {
                    out.push(st);
                }
            } else {
                // Match on external expression: lower arms guarded by symbolic condition if stateful
                let mut stateful_arms = Vec::new();
                for arm in &em.arms {
                    let mut arm_body = Vec::new();
                    lower_rust_expr(&arm.body, field_map, wrapper_fields, state, &mut arm_body);
                    if has_effect_or_assign(&arm_body) {
                        stateful_arms.push(arm_body);
                    }
                }
                if stateful_arms.len() == 1 {
                    let arm = stateful_arms.remove(0);
                    if state.v06_enabled
                        && em.arms.len() > 1
                        && has_return_stmt(&arm)
                        && let Some(c) = state
                            .binder
                            .bind(format!("match_{}", em.expr.span().start().line))
                    {
                        out.push(AbsStmt::If {
                            cond: c,
                            then_body: arm,
                            else_body: Vec::new(),
                        });
                    } else {
                        out.extend(arm);
                    }
                } else if stateful_arms.len() >= 2
                    && let Some(c) = state
                        .binder
                        .bind(format!("match_{}", em.expr.span().start().line))
                {
                    let else_body = stateful_arms.remove(1);
                    let then_body = stateful_arms.remove(0);
                    out.push(AbsStmt::If {
                        cond: c,
                        then_body,
                        else_body,
                    });
                }
            }
        }
        Expr::Block(eb) => {
            lower_rust_block(&eb.block, field_map, wrapper_fields, state, out);
        }
        Expr::Loop(el) => {
            lower_rust_block(&el.body, field_map, wrapper_fields, state, out);
        }
        Expr::While(ew) => {
            let cond = extract_rust_cond(
                &ew.cond,
                field_map,
                wrapper_fields,
                &state.guard_aliases,
                &mut state.binder,
            );
            let mut body = Vec::new();
            lower_rust_block(&ew.body, field_map, wrapper_fields, state, &mut body);
            if let Some(c) = cond {
                if branch_is_meaningful(&c, &body, &[]) {
                    out.push(AbsStmt::If {
                        cond: c,
                        then_body: body,
                        else_body: Vec::new(),
                    });
                }
            } else {
                out.extend(body);
            }
        }
        Expr::ForLoop(ef) => {
            lower_rust_expr(&ef.expr, field_map, wrapper_fields, state, out);
            lower_rust_block(&ef.body, field_map, wrapper_fields, state, out);
        }
        Expr::Await(ea) => {
            lower_rust_expr(&ea.base, field_map, wrapper_fields, state, out);
            if state.cp_count < MAX_CHECKPOINTS_PER_FLOW {
                state.cp_count += 1;
                out.push(AbsStmt::IoCheckpoint {
                    line: ea.await_token.span.start().line,
                    reason: "await".to_string(),
                    on_error: vec![AbsStmt::ReturnErr("await_rejected".to_string())],
                    on_cancel: vec![AbsStmt::ReturnErr("await_cancelled".to_string())],
                });
            }
        }
        Expr::Try(et) => {
            let is_guarded = rust_try_has_err_cleanup(&et.expr);
            let inner_is_await = matches!(&*et.expr, Expr::Await(_));
            lower_rust_expr(&et.expr, field_map, wrapper_fields, state, out);
            if !is_guarded && !inner_is_await && state.cp_count < MAX_CHECKPOINTS_PER_FLOW {
                state.cp_count += 1;
                out.push(AbsStmt::IoCheckpoint {
                    line: et.question_token.span.start().line,
                    reason: "try_?".to_string(),
                    on_error: vec![AbsStmt::ReturnErr("try_err".to_string())],
                    on_cancel: vec![AbsStmt::ReturnErr("try_err".to_string())],
                });
            }
        }
        Expr::Return(er) => {
            if let Some(inner) = &er.expr {
                lower_rust_expr(inner, field_map, wrapper_fields, state, out);
                let is_err = matches!(
                    inner.as_ref(),
                    Expr::Call(c)
                        if matches!(
                            &*c.func,
                            Expr::Path(p) if p.path.segments.last().is_some_and(|s| s.ident == "Err")
                        )
                );
                if is_err {
                    out.push(AbsStmt::ReturnErr("early_err".to_string()));
                } else {
                    out.push(AbsStmt::ReturnOk);
                }
            } else {
                out.push(AbsStmt::ReturnOk);
            }
        }
        Expr::Call(ec) => {
            for arg in &ec.args {
                lower_rust_expr(arg, field_map, wrapper_fields, state, out);
            }
        }
        Expr::Paren(ep) => lower_rust_expr(&ep.expr, field_map, wrapper_fields, state, out),
        _ => {}
    }
}

pub(super) fn rust_try_has_err_cleanup(expr: &Expr) -> bool {
    match expr {
        Expr::MethodCall(mc) => {
            let m = mc.method.to_string();
            matches!(m.as_str(), "inspect_err" | "map_err" | "or_else")
                || rust_try_has_err_cleanup(&mc.receiver)
        }
        Expr::Paren(ep) => rust_try_has_err_cleanup(&ep.expr),
        _ => false,
    }
}

pub(super) fn rust_expr_locks_wrapper(expr: &Expr, wrapper_fields: &BTreeSet<String>) -> bool {
    match expr {
        Expr::MethodCall(mc) => {
            let m = mc.method.to_string();
            if matches!(
                m.as_str(),
                "lock" | "try_lock" | "write" | "read" | "borrow_mut" | "borrow" | "unwrap" | "expect"
            ) {
                return rust_expr_locks_wrapper(&mc.receiver, wrapper_fields);
            }
            false
        }
        Expr::Await(ea) => rust_expr_locks_wrapper(&ea.base, wrapper_fields),
        Expr::Try(et) => rust_expr_locks_wrapper(&et.expr, wrapper_fields),
        Expr::Field(ef) => {
            if let syn::Member::Named(id) = &ef.member
                && matches!(&*ef.base, Expr::Path(p) if p.path.is_ident("self"))
            {
                return wrapper_fields.contains(&id.to_string());
            }
            false
        }
        _ => false,
    }
}

pub(super) fn rust_field_access(
    expr: &Expr,
    wrapper_fields: &BTreeSet<String>,
    guard_aliases: &BTreeSet<String>,
) -> Option<String> {
    match expr {
        Expr::Field(ef) => {
            let syn::Member::Named(id) = &ef.member else {
                return None;
            };
            let fname = id.to_string();
            match &*ef.base {
                Expr::Path(p) if p.path.is_ident("self") => Some(fname),
                Expr::Path(p) => {
                    let base = p.path.get_ident()?.to_string();
                    if guard_aliases.contains(&base) {
                        Some(fname)
                    } else {
                        None
                    }
                }
                Expr::Field(inner) => {
                    if let syn::Member::Named(w_id) = &inner.member
                        && matches!(&*inner.base, Expr::Path(p) if p.path.is_ident("self"))
                        && wrapper_fields.contains(&w_id.to_string())
                    {
                        Some(fname)
                    } else {
                        None
                    }
                }
                Expr::MethodCall(mc) if rust_expr_locks_wrapper(&mc.receiver, wrapper_fields) => {
                    Some(fname)
                }
                _ => None,
            }
        }
        Expr::Reference(er) => rust_field_access(&er.expr, wrapper_fields, guard_aliases),
        Expr::Paren(ep) => rust_field_access(&ep.expr, wrapper_fields, guard_aliases),
        Expr::Unary(syn::ExprUnary {
            op: UnOp::Deref(_),
            expr: inner,
            ..
        }) => rust_field_access(inner, wrapper_fields, guard_aliases),
        Expr::Try(et) => rust_field_access(&et.expr, wrapper_fields, guard_aliases),
        Expr::Await(ea) => rust_field_access(&ea.base, wrapper_fields, guard_aliases),
        Expr::MethodCall(mc) => {
            let m = mc.method.to_string();
            if matches!(
                m.as_str(),
                "borrow"
                    | "borrow_mut"
                    | "get_mut"
                    | "as_mut"
                    | "as_ref"
                    | "lock"
                    | "try_lock"
                    | "write"
                    | "read"
                    | "unwrap"
                    | "expect"
                    | "ok"
            ) {
                rust_field_access(&mc.receiver, wrapper_fields, guard_aliases)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn rust_rhs_for_field(expr: &Expr, fld: &ExtractedField) -> Option<String> {
    match &fld.domain {
        ExtractedFieldDomain::Bool => match expr {
            Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Bool(b),
                ..
            }) => Some(if b.value { "true" } else { "false" }.to_string()),
            _ => None,
        },
        ExtractedFieldDomain::Presence => match expr {
            Expr::Path(p) if p.path.segments.last().is_some_and(|s| s.ident == "None") => {
                Some("false".to_string())
            }
            Expr::Call(ec) => {
                if let Expr::Path(p) = &*ec.func
                    && p.path.segments.last().is_some_and(|s| s.ident == "Some")
                {
                    return Some("true".to_string());
                }
                Some("true".to_string())
            }
            _ => None,
        },
        ExtractedFieldDomain::Occupancy => match expr {
            Expr::Call(ec) => {
                if let Expr::Path(p) = &*ec.func
                    && p.path
                        .segments
                        .last()
                        .is_some_and(|s| matches!(s.ident.to_string().as_str(), "new" | "default"))
                {
                    return Some("false".to_string());
                }
                None
            }
            _ => None,
        },
        ExtractedFieldDomain::Enum { variants, .. } => {
            let vname = rust_enum_variant_from_expr(expr)?;
            let safe = sanitize_pascal_ident(&vname, "V");
            variants.iter().find(|v| **v == safe).cloned()
        }
    }
}

pub(super) fn rust_enum_variant_from_expr(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
        Expr::Call(ec) => {
            if let Expr::Path(p) = &*ec.func {
                p.path.segments.last().map(|s| s.ident.to_string())
            } else {
                None
            }
        }
        Expr::Struct(es) => es.path.segments.last().map(|s| s.ident.to_string()),
        _ => None,
    }
}

pub(super) fn rust_pat_cond(pat: &Pat, fld: &ExtractedField) -> Option<AbsCond> {
    match (&fld.domain, pat) {
        (ExtractedFieldDomain::Enum { variants, .. }, Pat::Path(pp)) => {
            let v = pp.path.segments.last()?.ident.to_string();
            let safe = sanitize_pascal_ident(&v, "V");
            variants.iter().find(|x| **x == safe)?;
            Some(AbsCond::FieldEnumEq {
                ilvm_field: fld.ilvm_name.clone(),
                variant: safe,
            })
        }
        (ExtractedFieldDomain::Enum { variants, .. }, Pat::TupleStruct(pt)) => {
            let v = pt.path.segments.last()?.ident.to_string();
            let safe = sanitize_pascal_ident(&v, "V");
            variants.iter().find(|x| **x == safe)?;
            Some(AbsCond::FieldEnumEq {
                ilvm_field: fld.ilvm_name.clone(),
                variant: safe,
            })
        }
        (ExtractedFieldDomain::Enum { variants, .. }, Pat::Struct(ps)) => {
            let v = ps.path.segments.last()?.ident.to_string();
            let safe = sanitize_pascal_ident(&v, "V");
            variants.iter().find(|x| **x == safe)?;
            Some(AbsCond::FieldEnumEq {
                ilvm_field: fld.ilvm_name.clone(),
                variant: safe,
            })
        }
        (ExtractedFieldDomain::Enum { variants, .. }, Pat::Ident(pi)) => {
            let safe = sanitize_pascal_ident(&pi.ident.to_string(), "V");
            variants.iter().find(|x| **x == safe)?;
            Some(AbsCond::FieldEnumEq {
                ilvm_field: fld.ilvm_name.clone(),
                variant: safe,
            })
        }
        (ExtractedFieldDomain::Presence, Pat::TupleStruct(pt))
            if pt.path.segments.last().is_some_and(|s| s.ident == "Some") =>
        {
            Some(AbsCond::FieldBool {
                ilvm_field: fld.ilvm_name.clone(),
                expected: true,
            })
        }
        (ExtractedFieldDomain::Presence, Pat::Ident(pi)) if pi.ident == "None" => {
            Some(AbsCond::FieldBool {
                ilvm_field: fld.ilvm_name.clone(),
                expected: false,
            })
        }
        (ExtractedFieldDomain::Presence, Pat::Path(pp))
            if pp.path.segments.last().is_some_and(|s| s.ident == "None") =>
        {
            Some(AbsCond::FieldBool {
                ilvm_field: fld.ilvm_name.clone(),
                expected: false,
            })
        }
        (
            ExtractedFieldDomain::Bool,
            Pat::Lit(syn::ExprLit {
                lit: syn::Lit::Bool(b),
                ..
            }),
        ) => Some(AbsCond::FieldBool {
            ilvm_field: fld.ilvm_name.clone(),
            expected: b.value,
        }),
        _ => None,
    }
}

pub(super) fn extract_rust_cond(
    expr: &Expr,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    guard_aliases: &BTreeSet<String>,
    binder: &mut ExtCondBinder,
) -> Option<AbsCond> {
    match expr {
        Expr::Paren(ep) => {
            extract_rust_cond(&ep.expr, field_map, wrapper_fields, guard_aliases, binder)
        }
        Expr::Unary(eu) if matches!(eu.op, UnOp::Not(_)) => {
            let at_cap = binder.params.len() >= MAX_EXT_PARAMS_PER_FLOW;
            let inner =
                extract_rust_cond(&eu.expr, field_map, wrapper_fields, guard_aliases, binder)?;
            // If `binder` already hit `MAX_EXT_PARAMS_PER_FLOW` and reused the last parameter
            // for an unrelated external expression, avoid negating it so two independent
            // overflow guards cannot synthetically become `cond_k` and `!cond_k` (dead code).
            if at_cap && matches!(inner, AbsCond::ExternalParam { .. }) {
                return Some(inner);
            }
            Some(AbsCond::Not(Box::new(inner)))
        }
        Expr::Binary(eb) => match eb.op {
            syn::BinOp::And(_) => {
                let l =
                    extract_rust_cond(&eb.left, field_map, wrapper_fields, guard_aliases, binder)?;
                let r = extract_rust_cond(
                    &eb.right,
                    field_map,
                    wrapper_fields,
                    guard_aliases,
                    binder,
                )?;
                Some(AbsCond::And(Box::new(l), Box::new(r)))
            }
            syn::BinOp::Or(_) => {
                let l =
                    extract_rust_cond(&eb.left, field_map, wrapper_fields, guard_aliases, binder)?;
                let r = extract_rust_cond(
                    &eb.right,
                    field_map,
                    wrapper_fields,
                    guard_aliases,
                    binder,
                )?;
                Some(AbsCond::Or(Box::new(l), Box::new(r)))
            }
            syn::BinOp::Eq(_) | syn::BinOp::Ne(_) => {
                let is_eq = matches!(eb.op, syn::BinOp::Eq(_));
                if let Some(fname) = rust_field_access(&eb.left, wrapper_fields, guard_aliases)
                    && let Some(fld) = field_map.get(&fname)
                    && let Some(val) = rust_rhs_for_field(&eb.right, fld)
                {
                    return match &fld.domain {
                        ExtractedFieldDomain::Enum { .. } => Some(if is_eq {
                            AbsCond::FieldEnumEq {
                                ilvm_field: fld.ilvm_name.clone(),
                                variant: val,
                            }
                        } else {
                            AbsCond::FieldEnumNe {
                                ilvm_field: fld.ilvm_name.clone(),
                                variant: val,
                            }
                        }),
                        _ => {
                            let b = val == "true";
                            Some(AbsCond::FieldBool {
                                ilvm_field: fld.ilvm_name.clone(),
                                expected: if is_eq { b } else { !b },
                            })
                        }
                    };
                }
                binder.bind(compact_rust_expr(expr))
            }
            _ => binder.bind(compact_rust_expr(expr)),
        },
        Expr::Let(el) => {
            let target_expr: &Expr = match &*el.expr {
                Expr::MethodCall(mc) if mc.method == "take" => &mc.receiver,
                other => other,
            };
            if let Some(fname) = rust_field_access(target_expr, wrapper_fields, guard_aliases)
                && let Some(fld) = field_map.get(&fname)
                && let Some(cond) = rust_pat_cond(&el.pat, fld)
            {
                return Some(cond);
            }
            binder.bind(compact_rust_expr(expr))
        }
        Expr::MethodCall(mc) => {
            if let Some(fname) = rust_field_access(&mc.receiver, wrapper_fields, guard_aliases)
                && let Some(fld) = field_map.get(&fname)
            {
                match (&fld.domain, mc.method.to_string().as_str()) {
                    (ExtractedFieldDomain::Presence, "is_some") => {
                        return Some(AbsCond::FieldBool {
                            ilvm_field: fld.ilvm_name.clone(),
                            expected: true,
                        });
                    }
                    (ExtractedFieldDomain::Presence, "is_none") => {
                        return Some(AbsCond::FieldBool {
                            ilvm_field: fld.ilvm_name.clone(),
                            expected: false,
                        });
                    }
                    (ExtractedFieldDomain::Occupancy, "is_empty") => {
                        return Some(AbsCond::FieldBool {
                            ilvm_field: fld.ilvm_name.clone(),
                            expected: false,
                        });
                    }
                    (ExtractedFieldDomain::Bool, "load") => {
                        return Some(AbsCond::FieldBool {
                            ilvm_field: fld.ilvm_name.clone(),
                            expected: true,
                        });
                    }
                    _ => {}
                }
            }
            binder.bind(compact_rust_expr(expr))
        }
        _ => {
            if let Some(fname) = rust_field_access(expr, wrapper_fields, guard_aliases)
                && let Some(fld) = field_map.get(&fname)
                && matches!(fld.domain, ExtractedFieldDomain::Bool)
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: true,
                });
            }
            binder.bind(compact_rust_expr(expr))
        }
    }
}

pub(super) fn compact_rust_type(ty: &syn::Type) -> String {
    match ty {
        syn::Type::Path(tp) => {
            let mut out = String::new();
            for (i, seg) in tp.path.segments.iter().enumerate() {
                if i > 0 {
                    out.push_str("::");
                }
                out.push_str(&seg.ident.to_string());
                if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                    out.push('<');
                    for (j, arg) in ab.args.iter().enumerate() {
                        if j > 0 {
                            out.push(',');
                        }
                        if let syn::GenericArgument::Type(t) = arg {
                            out.push_str(&compact_rust_type(t));
                        }
                    }
                    out.push('>');
                }
            }
            out
        }
        syn::Type::Reference(tr) => compact_rust_type(&tr.elem),
        _ => String::new(),
    }
}

pub(super) fn compact_rust_expr(expr: &Expr) -> String {
    match expr {
        Expr::Path(p) => p
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect::<Vec<_>>()
            .join("::"),
        Expr::Field(ef) => {
            let m = match &ef.member {
                syn::Member::Named(id) => id.to_string(),
                syn::Member::Unnamed(idx) => idx.index.to_string(),
            };
            format!("{}.{m}", compact_rust_expr(&ef.base))
        }
        Expr::MethodCall(mc) => {
            format!("{}.{}()", compact_rust_expr(&mc.receiver), mc.method)
        }
        Expr::Call(ec) => format!("{}()", compact_rust_expr(&ec.func)),
        Expr::Unary(eu) => format!("!{}", compact_rust_expr(&eu.expr)),
        Expr::Binary(eb) => format!(
            "{}_{}",
            compact_rust_expr(&eb.left),
            compact_rust_expr(&eb.right)
        ),
        Expr::Paren(ep) => compact_rust_expr(&ep.expr),
        _ => format!("expr_L{}", expr.span().start().line),
    }
}

