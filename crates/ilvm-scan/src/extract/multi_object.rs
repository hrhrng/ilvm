//! Multi-Object & Cross-File Control-Plane Extraction (`Issue #5`).
//!
//! Generalizes extraction beyond single-class and `--pair A,B` to compose real
//! `Controller + Store + Worker + Callback` systems across files in Rust, TypeScript/JS,
//! and Python while maintaining 100% zero-wordlist alpha-invariance:
//! - Automatically discovers transitively owned/coordinated peer types declared in the workspace
//!   from struct/class field type annotations and constructor instantiations.
//! - Resolves cross-object method delegations (`self.worker.stop()` / `this.worker.stop()`) by
//!   inlining the peer's lowered control-plane statements onto prefixed peer state fields (with
//!   caller `try/except/finally` error/cancel cleanup propagation).
//! - Lowers cross-object callback registrations (`this.store.subscribe(() => this.worker.sync())`,
//!   `self.store.on_change(lambda: ...)`, `self.store.on_change(move || { ... })`) into reachable
//!   composed transitions so cross-object teardown leaks, fault tears, and callback resurrections
//!   are caught exhaustively by `ilvm-core`'s native BFS.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use oxc_allocator::Allocator;
use oxc_ast::ast::{ClassElement, Expression, MemberExpression, Statement};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};
use rustpython_parser::ast::{self as py, Expr as PyExpr, Stmt as PyStmt};
use rustpython_parser::{Mode, parse as py_parse};
use syn::spanned::Spanned;
use syn::{Block, Expr, ImplItem, Item, Stmt};

use crate::model::{Language, ScanOptions};
use crate::workspace::{normalize_rel_path, peel_rust_wrapper_inner_type};

use super::annotations::collect_annotation_invariants;
use super::ir_render::{byte_offset_to_line, has_effect_or_assign, prune_noop_stmts, render_extracted_ilvm, retain_used_ext_params};
use super::py_extract::inline_helper_stmts_with_try_ctx;
use super::util::{ExtCondBinder, sanitize_lower_ident, sanitize_pascal_ident, to_snake_module};
use super::{
    AbsCond, AbsStmt, ExtractedField, ExtractedFieldDomain, ExtractedFlow, ExtractedFsm,
    ExtractedInvariant, ExtractedLiveness, MAX_CHECKPOINTS_PER_FLOW,
    collect_declared_type_names_in_file, extract_fsm_from_sources_with_options,
};

const MAX_MULTI_OBJECT_TYPES: usize = 4;
const MAX_MULTI_OBJECT_FLOWS: usize = 24;

#[derive(Debug, Clone)]
struct CrossObjectCallSite {
    /// Calling method source name on `owner_type`.
    caller_method: String,
    /// Peer target type resolved for the owned field.
    peer_type: String,
    /// Method invoked on `self.<field>.<peer_method>(...)`.
    peer_method: String,
}

#[derive(Debug, Clone)]
struct CrossObjectCallbackSite {
    /// Registering method source name on `owner_type`.
    caller_method: String,
    line: usize,
    is_async: bool,
    /// Delegated peer calls executed inside the registered callback body.
    peer_calls: Vec<(String, String)>, // (peer_type, peer_method)
    /// Direct owner-field assignments performed inside the registered callback body (already remapped).
    direct_stmts: Vec<AbsStmt>,
}

/// Extract a composed multi-object `.ilvm` model across workspace files.
pub fn extract_multi_object_fsm<'a>(
    files: impl IntoIterator<Item = (&'a str, &'a str)>,
    target_types: &[&str],
) -> Result<ExtractedFsm, String> {
    extract_multi_object_fsm_with_options(files, target_types, ScanOptions::default())
}

/// Extract a composed multi-object `.ilvm` model across workspace files with explicit [`ScanOptions`].
pub fn extract_multi_object_fsm_with_options<'a>(
    files: impl IntoIterator<Item = (&'a str, &'a str)>,
    target_types: &[&str],
    options: ScanOptions,
) -> Result<ExtractedFsm, String> {
    if target_types.is_empty() {
        return Err("multi-object extraction requires at least one root type name".to_string());
    }
    let all_files: Vec<(&'a str, &'a str)> = files.into_iter().collect();

    // 1. Index all declared types across the workspace (Rust, TS/JS, Python, Go, Java).
    let mut declared_types: BTreeSet<String> = BTreeSet::new();
    for &(path, src) in &all_files {
        for t in collect_declared_type_names_in_file(path, src) {
            declared_types.insert(t);
        }
    }

    // 2. Discover the bounded multi-object ownership/coordination cluster.
    let mut ordered_types: Vec<String> = Vec::new();
    let mut visited_types: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    for &t in target_types {
        let tn = t.trim().to_string();
        if !tn.is_empty() && visited_types.insert(tn.clone()) {
            queue.push_back(tn);
        }
    }

    let auto_expand = target_types.len() == 1;
    let mut ownership_map: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();

    while let Some(cur_type) = queue.pop_front() {
        if ordered_types.len() >= MAX_MULTI_OBJECT_TYPES {
            break;
        }
        let field_peers = discover_owned_peer_fields(&all_files, &cur_type, &declared_types);
        if auto_expand {
            for peer in field_peers.values() {
                if visited_types.len() < MAX_MULTI_OBJECT_TYPES && visited_types.insert(peer.clone())
                {
                    queue.push_back(peer.clone());
                }
            }
        }
        ownership_map.insert(cur_type.clone(), field_peers);
        ordered_types.push(cur_type);
    }

    // Ensure ownership_map is populated for all explicitly requested types too.
    for tn in &ordered_types {
        ownership_map
            .entry(tn.clone())
            .or_insert_with(|| discover_owned_peer_fields(&all_files, tn, &declared_types));
    }

    // 3. Extract each member type individually using the full single-type extractor.
    //    Mask `@ilvm-invariant` / `@ilvm-eventually` lines during per-member extraction so
    //    cross-object annotations (referencing `<peer>_<field>`) are resolved cleanly in Step 8
    //    against the full composed multi-object state schema rather than failing single-type checks.
    let masked_sources: Vec<(String, String)> = all_files
        .iter()
        .map(|&(p, s)| {
            let masked = s
                .lines()
                .map(|line| {
                    let low = line.to_ascii_lowercase();
                    if low.contains("@ilvm-invariant") || low.contains("@ilvm-eventually") {
                        String::new()
                    } else {
                        line.to_string()
                    }
                })
                .collect::<Vec<_>>()
                .join("\n");
            (p.to_string(), masked)
        })
        .collect();
    let masked_refs: Vec<(&str, &str)> = masked_sources
        .iter()
        .map(|(p, s)| (p.as_str(), s.as_str()))
        .collect();

    let mut member_fsms: Vec<ExtractedFsm> = Vec::new();
    for tn in &ordered_types {
        match extract_fsm_from_sources_with_options(masked_refs.iter().copied(), tn, options) {
            Ok(fsm) => member_fsms.push(fsm),
            Err(err) => {
                // Root or explicitly requested type failure is fatal; auto-discovered leaf helpers
                // with no finite state fields are cleanly skipped.
                if target_types.iter().any(|t| t.trim() == tn.as_str()) {
                    return Err(err);
                }
            }
        }
    }

    if member_fsms.is_empty() {
        return Err(format!(
            "multi-object extraction found no extractable stateful types for `{}`",
            target_types.join(",")
        ));
    }
    if member_fsms.len() == 1 {
        return Ok(member_fsms.remove(0));
    }

    // 4. Build unique alpha-invariant prefixes for each member object and compose fields + enums.
    let mut type_prefix: BTreeMap<String, String> = BTreeMap::new();
    let mut used_prefixes: BTreeSet<String> = BTreeSet::new();
    for fsm in &member_fsms {
        let base = to_snake_module(&fsm.type_name);
        let mut pref = base.clone();
        let mut idx = 2usize;
        while !used_prefixes.insert(pref.clone()) {
            pref = format!("{base}_{idx}");
            idx += 1;
        }
        type_prefix.insert(fsm.type_name.clone(), pref);
    }

    let mut composed_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut composed_fields: Vec<ExtractedField> = Vec::new();
    let mut field_remap_by_type: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();

    for fsm in &member_fsms {
        let pref = &type_prefix[&fsm.type_name];
        let mut enum_rename: BTreeMap<String, String> = BTreeMap::new();
        for (ename, variants) in &fsm.enums {
            let new_ename = if !composed_enums.contains_key(ename)
                || composed_enums.get(ename) == Some(variants)
            {
                ename.clone()
            } else {
                sanitize_pascal_ident(&format!("{pref}_{ename}"), "E")
            };
            composed_enums
                .entry(new_ename.clone())
                .or_insert_with(|| variants.clone());
            enum_rename.insert(ename.clone(), new_ename);
        }

        let mut fmap: BTreeMap<String, String> = BTreeMap::new();
        for fld in &fsm.fields {
            let new_ilvm_name = sanitize_lower_ident(&format!("{pref}_{}", fld.ilvm_name), "f");
            let new_domain = match &fld.domain {
                ExtractedFieldDomain::Enum {
                    enum_name,
                    variants,
                } => ExtractedFieldDomain::Enum {
                    enum_name: enum_rename
                        .get(enum_name)
                        .cloned()
                        .unwrap_or_else(|| enum_name.clone()),
                    variants: variants.clone(),
                },
                other => other.clone(),
            };
            let new_init = if let ExtractedFieldDomain::Enum { enum_name, .. } = &new_domain {
                if let Some((_, variant)) = fld.init_expr.split_once("::") {
                    format!("{enum_name}::{variant}")
                } else {
                    fld.init_expr.clone()
                }
            } else {
                fld.init_expr.clone()
            };
            fmap.insert(fld.ilvm_name.clone(), new_ilvm_name.clone());
            composed_fields.push(ExtractedField {
                source_name: format!("{}.{}", fsm.type_name, fld.source_name),
                ilvm_name: new_ilvm_name,
                domain: new_domain,
                init_expr: new_init,
                is_resource: fld.is_resource,
                is_atomic_bool: fld.is_atomic_bool,
                guarded_by: None,
            });
        }
        field_remap_by_type.insert(fsm.type_name.clone(), fmap);
    }

    // 5. Index each member's remapped flow bodies by `(type_name, source_method_name)` for
    //    cross-object delegation inlining.
    let active_member_set: BTreeSet<String> =
        member_fsms.iter().map(|f| f.type_name.clone()).collect();
    let mut remapped_flow_bodies: BTreeMap<(String, String), Vec<AbsStmt>> = BTreeMap::new();
    for fsm in &member_fsms {
        let fmap = &field_remap_by_type[&fsm.type_name];
        for fl in &fsm.flows {
            let rbody = remap_abs_stmts_fields(&fl.body, fmap);
            remapped_flow_bodies.insert((fsm.type_name.clone(), fl.source_name.clone()), rbody);
        }
    }

    // 6. Discover cross-object method delegations & cross-object callback registrations across files.
    let mut delegations_by_type: BTreeMap<String, Vec<CrossObjectCallSite>> = BTreeMap::new();
    let mut callbacks_by_type: BTreeMap<String, Vec<CrossObjectCallbackSite>> = BTreeMap::new();
    if options.v06_semantics_enabled() {
        for fsm in &member_fsms {
            let Some(peer_fields) = ownership_map.get(&fsm.type_name) else {
                continue;
            };
            let filtered_peers: BTreeMap<String, String> = peer_fields
                .iter()
                .filter(|(_, pt)| active_member_set.contains(*pt))
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect();
            if filtered_peers.is_empty() {
                continue;
            }
            let own_fmap = &field_remap_by_type[&fsm.type_name];
            let (calls, cbs) = discover_cross_object_calls_and_callbacks(
                &all_files,
                fsm,
                &filtered_peers,
                own_fmap,
            );
            delegations_by_type.insert(fsm.type_name.clone(), calls);
            callbacks_by_type.insert(fsm.type_name.clone(), cbs);
        }
    }

    // 7. Compose unified flows (member flows with cross-object delegation inlining + cross-object callbacks).
    let mut composed_flows: Vec<ExtractedFlow> = Vec::new();
    let mut used_flow_names: BTreeSet<String> = BTreeSet::new();
    let mut has_teardown = false;

    for (idx, fsm) in member_fsms.iter().enumerate() {
        let pref = &type_prefix[&fsm.type_name];
        let fmap = &field_remap_by_type[&fsm.type_name];
        let calls = delegations_by_type.get(&fsm.type_name);
        let mut emitted_methods: BTreeSet<String> = BTreeSet::new();

        for fl in &fsm.flows {
            if composed_flows.len() >= MAX_MULTI_OBJECT_FLOWS {
                break;
            }
            emitted_methods.insert(fl.source_name.clone());
            let mut body = remap_abs_stmts_fields(&fl.body, fmap);
            let mut binder = ExtCondBinder::new();
            for (pname, hint) in &fl.ext_params {
                let _ = binder.bind(hint.clone());
                let _ = pname;
            }
            // Rebuild binder cleanly from existing body so indices stay dense & exact.
            let mut dense_binder = ExtCondBinder::new();
            let mut cp_count = count_checkpoints(&body);
            body = rebind_stmt_params(&body, &mut dense_binder);

            // Inline all cross-object peer calls made by this method (`self.peer.op()`).
            if let Some(call_list) = calls {
                for cs in call_list
                    .iter()
                    .filter(|c| c.caller_method == fl.source_name)
                {
                    if let Some(peer_body) =
                        remapped_flow_bodies.get(&(cs.peer_type.clone(), cs.peer_method.clone()))
                    {
                        let mut inlined = Vec::new();
                        inline_helper_stmts_with_try_ctx(
                            peer_body,
                            &mut dense_binder,
                            &mut cp_count,
                            &[],
                            &[],
                            true,
                            &mut inlined,
                        );
                        splice_before_trailing_return(&mut body, inlined);
                    }
                }
            }

            let body = prune_noop_stmts(body);
            if !has_effect_or_assign(&body) {
                continue;
            }
            let ext_params = retain_used_ext_params(&body, dense_binder.params);
            let is_teardown = idx == 0 && fl.is_teardown;
            if is_teardown {
                has_teardown = true;
            }
            let raw_name = if is_teardown {
                format!("teardown_{pref}_{}", sanitize_lower_ident(&fl.source_name, "m"))
            } else {
                format!("{pref}_{}", sanitize_lower_ident(&fl.source_name, "m"))
            };
            let mut ilvm_name = raw_name.clone();
            let mut suf = 2usize;
            while !used_flow_names.insert(ilvm_name.clone()) {
                ilvm_name = format!("{raw_name}_{suf}");
                suf += 1;
            }
            composed_flows.push(ExtractedFlow {
                source_name: format!("{}::{}", fsm.type_name, fl.source_name),
                ilvm_name,
                line: fl.line,
                is_async: fl.is_async,
                is_teardown,
                is_drop: false,
                is_mut_self: true,
                consumes_self: false,
                consumes_self_terminally: false,
                returns_result: fl.returns_result,
                params: Vec::new(),
                ext_params,
                body,
            });
        }

        // Also emit pure-delegation methods on `T_i` that had NO local field mutations of their own
        // (e.g. `Controller::shutdown()` ONLY calls `self.worker.stop(); self.store.clear();`)!
        if let Some(call_list) = calls {
            let mut pure_delegate_methods: BTreeMap<String, Vec<&CrossObjectCallSite>> =
                BTreeMap::new();
            for cs in call_list {
                if !emitted_methods.contains(&cs.caller_method) {
                    pure_delegate_methods
                        .entry(cs.caller_method.clone())
                        .or_default()
                        .push(cs);
                }
            }
            for (mname, cs_list) in pure_delegate_methods {
                if composed_flows.len() >= MAX_MULTI_OBJECT_FLOWS {
                    break;
                }
                let mut dense_binder = ExtCondBinder::new();
                let mut cp_count = 0usize;
                let mut body = Vec::new();
                for cs in cs_list {
                    if let Some(peer_body) =
                        remapped_flow_bodies.get(&(cs.peer_type.clone(), cs.peer_method.clone()))
                    {
                        inline_helper_stmts_with_try_ctx(
                            peer_body,
                            &mut dense_binder,
                            &mut cp_count,
                            &[],
                            &[],
                            true,
                            &mut body,
                        );
                    }
                }
                let body = prune_noop_stmts(body);
                if !has_effect_or_assign(&body) {
                    continue;
                }
                let ext_params = retain_used_ext_params(&body, dense_binder.params);
                let raw_name = format!("{pref}_{}", sanitize_lower_ident(&mname, "m"));
                let mut ilvm_name = raw_name.clone();
                let mut suf = 2usize;
                while !used_flow_names.insert(ilvm_name.clone()) {
                    ilvm_name = format!("{raw_name}_{suf}");
                    suf += 1;
                }
                composed_flows.push(ExtractedFlow {
                    source_name: format!("{}::{}", fsm.type_name, mname),
                    ilvm_name,
                    line: fsm.line,
                    is_async: false,
                    is_teardown: false,
                    is_drop: false,
                    is_mut_self: true,
                    consumes_self: false,
                    consumes_self_terminally: false,
                    returns_result: false,
                    params: Vec::new(),
                    ext_params,
                    body,
                });
            }
        }

        // Emit cross-object callback transitions (`this.store.subscribe(() => this.worker.op())`).
        if let Some(cb_list) = callbacks_by_type.get(&fsm.type_name) {
            for cb in cb_list {
                if composed_flows.len() >= MAX_MULTI_OBJECT_FLOWS {
                    break;
                }
                let mut dense_binder = ExtCondBinder::new();
                let mut cp_count = 0usize;
                let mut body = rebind_stmt_params(&cb.direct_stmts, &mut dense_binder);
                for (pt, pm) in &cb.peer_calls {
                    if let Some(peer_body) = remapped_flow_bodies.get(&(pt.clone(), pm.clone())) {
                        inline_helper_stmts_with_try_ctx(
                            peer_body,
                            &mut dense_binder,
                            &mut cp_count,
                            &[],
                            &[],
                            true,
                            &mut body,
                        );
                    }
                }
                let body = prune_noop_stmts(body);
                if !has_effect_or_assign(&body) {
                    continue;
                }
                let ext_params = retain_used_ext_params(&body, dense_binder.params);
                let raw_name = format!("{pref}_{}_cb", sanitize_lower_ident(&cb.caller_method, "m"));
                let mut ilvm_name = raw_name.clone();
                let mut suf = 2usize;
                while !used_flow_names.insert(ilvm_name.clone()) {
                    ilvm_name = format!("{raw_name}_{suf}");
                    suf += 1;
                }
                composed_flows.push(ExtractedFlow {
                    source_name: format!("{}::{}::<callback>", fsm.type_name, cb.caller_method),
                    ilvm_name,
                    line: cb.line,
                    is_async: cb.is_async,
                    is_teardown: false,
                    is_drop: false,
                    is_mut_self: true,
                    consumes_self: false,
                    consumes_self_terminally: false,
                    returns_result: false,
                    params: Vec::new(),
                    ext_params,
                    body,
                });
            }
        }
    }

    // 8. Collect cross-object `@ilvm-invariant` / `@ilvm-eventually` annotations across member files.
    let mut user_invariants: Vec<ExtractedInvariant> = Vec::new();
    let mut user_liveness: Vec<ExtractedLiveness> = Vec::new();
    let mut used_inv_ids: BTreeSet<String> = BTreeSet::new();
    let mut seen_inv_exprs: BTreeSet<String> = BTreeSet::new();
    let mut inv_seq = 1usize;
    let mut live_seq = 1usize;
    let mut seen_files: BTreeSet<String> = BTreeSet::new();
    for fsm in &member_fsms {
        let norm = normalize_rel_path(&fsm.file);
        if !seen_files.insert(norm.clone()) {
            continue;
        }
        if let Some((_, src)) = all_files
            .iter()
            .find(|(p, _)| normalize_rel_path(p) == norm)
        {
            let total_lines = src.lines().count().max(1);
            let _ = collect_annotation_invariants(
                src,
                &[(1, total_lines)],
                &composed_fields,
                &composed_enums,
                has_teardown,
                false,
                &mut inv_seq,
                &mut live_seq,
                &mut used_inv_ids,
                &mut seen_inv_exprs,
                &mut user_invariants,
                &mut user_liveness,
            );
        }
    }

    let root = &member_fsms[0];
    let composed_type_name = sanitize_pascal_ident(
        &member_fsms
            .iter()
            .map(|f| f.type_name.as_str())
            .collect::<Vec<_>>()
            .join("_"),
        "System",
    );
    let module_name = to_snake_module(&composed_type_name);

    let mut composed = ExtractedFsm {
        type_name: composed_type_name,
        module_name,
        file: root.file.clone(),
        line: root.line,
        language: root.language,
        fields: composed_fields,
        enums: composed_enums,
        flows: composed_flows,
        has_teardown,
        ilvm_source: String::new(),
        ctor_name: None,
        ctor_params: Vec::new(),
        is_default_constructible: false,
        user_invariants,
        user_liveness,
        adopted_fields: BTreeSet::new(),
        overwritten_presence_fields: BTreeSet::new(),
    };
    composed.ilvm_source = render_extracted_ilvm(&composed);
    Ok(composed)
}

// ---------------------------------------------------------------------------
// Cross-File Ownership Discovery (Rust, TypeScript/JS, Python)
// ---------------------------------------------------------------------------

fn discover_owned_peer_fields(
    all_files: &[(&str, &str)],
    type_name: &str,
    declared_types: &BTreeSet<String>,
) -> BTreeMap<String, String> {
    let mut out: BTreeMap<String, String> = BTreeMap::new();
    for &(path, src) in all_files {
        if path.ends_with(".rs") {
            if let Ok(file) = syn::parse_file(src) {
                discover_rust_owned_fields(&file.items, type_name, declared_types, &mut out);
            }
        } else if path.ends_with(".ts")
            || path.ends_with(".tsx")
            || path.ends_with(".js")
            || path.ends_with(".jsx")
            || path.ends_with(".mjs")
            || path.ends_with(".mts")
            || path.ends_with(".cjs")
            || path.ends_with(".cts")
        {
            let alloc = Allocator::default();
            let st = SourceType::from_path(path).unwrap_or_else(|_| SourceType::ts());
            let parsed = Parser::new(&alloc, src, st).parse();
            discover_ts_owned_fields(&parsed.program.body, src, type_name, declared_types, &mut out);
        } else if path.ends_with(".py")
            && let Ok(py::Mod::Module(m)) = py_parse(src, Mode::Module, path)
        {
            discover_py_owned_fields(&m.body, type_name, declared_types, &mut out);
        }
    }
    out
}

fn discover_rust_owned_fields(
    items: &[Item],
    target_type: &str,
    declared_types: &BTreeSet<String>,
    out: &mut BTreeMap<String, String>,
) {
    for item in items {
        match item {
            Item::Struct(st) if st.ident == target_type => {
                for f in &st.fields {
                    let Some(ident) = &f.ident else { continue };
                    let raw_ty = quote_free_rust_type(&f.ty);
                    if let Some(peer) = extract_peer_type_from_str(&raw_ty, target_type, declared_types)
                    {
                        out.insert(ident.to_string(), peer);
                    }
                }
            }
            Item::Mod(m) => {
                if let Some((_, sub)) = &m.content {
                    discover_rust_owned_fields(sub, target_type, declared_types, out);
                }
            }
            _ => {}
        }
    }
}

fn quote_free_rust_type(ty: &syn::Type) -> String {
    match ty {
        syn::Type::Path(tp) => {
            let seg = tp.path.segments.last();
            if let Some(s) = seg {
                let mut out = s.ident.to_string();
                if let syn::PathArguments::AngleBracketed(ab) = &s.arguments {
                    let inner: Vec<String> = ab
                        .args
                        .iter()
                        .filter_map(|a| match a {
                            syn::GenericArgument::Type(t) => Some(quote_free_rust_type(t)),
                            _ => None,
                        })
                        .collect();
                    if !inner.is_empty() {
                        out.push('<');
                        out.push_str(&inner.join(", "));
                        out.push('>');
                    }
                }
                out
            } else {
                String::new()
            }
        }
        syn::Type::Reference(tr) => quote_free_rust_type(&tr.elem),
        _ => String::new(),
    }
}

fn extract_peer_type_from_str(
    raw_ty: &str,
    self_type: &str,
    declared_types: &BTreeSet<String>,
) -> Option<String> {
    let trimmed = raw_ty.trim();
    if trimmed.is_empty() {
        return None;
    }
    if let Some(inner) = peel_rust_wrapper_inner_type(trimmed)
        && inner != self_type
        && declared_types.contains(&inner)
    {
        return Some(inner);
    }
    // Check identifier tokens in union/generic annotations (`SubType | undefined`, `Option<SubType>`, `Optional[SubType]`)
    for tok in trimmed.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        if !tok.is_empty() && tok != self_type && declared_types.contains(tok) {
            return Some(tok.to_string());
        }
    }
    None
}

fn discover_ts_owned_fields(
    stmts: &[Statement<'_>],
    src: &str,
    target_type: &str,
    declared_types: &BTreeSet<String>,
    out: &mut BTreeMap<String, String>,
) {
    for s in stmts {
        let cls = match s {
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
        let Some(cls) = cls else { continue };
        let Some(id) = &cls.id else { continue };
        if id.name.as_str() != target_type {
            continue;
        }
        for elem in &cls.body.body {
            match elem {
                ClassElement::PropertyDefinition(pd) => {
                    let Some(pname) = super::ts_extract::ts_prop_key_name(&pd.key) else {
                        continue;
                    };
                    if let Some(ta) = &pd.type_annotation {
                        let span = ta.type_annotation.span();
                        let raw = src
                            .get(span.start as usize..span.end as usize)
                            .unwrap_or("");
                        if let Some(peer) =
                            extract_peer_type_from_str(raw, target_type, declared_types)
                        {
                            out.insert(pname.clone(), peer);
                            continue;
                        }
                    }
                    if let Some(Expression::NewExpression(ne)) = &pd.value
                        && let Expression::Identifier(cid) = &ne.callee
                        && cid.name.as_str() != target_type
                        && declared_types.contains(cid.name.as_str())
                    {
                        out.insert(pname, cid.name.to_string());
                    }
                }
                ClassElement::MethodDefinition(md)
                    if md.kind == oxc_ast::ast::MethodDefinitionKind::Constructor =>
                {
                    let mut param_types: BTreeMap<String, String> = BTreeMap::new();
                    for fp in &md.value.params.items {
                        if let oxc_ast::ast::BindingPattern::BindingIdentifier(bi) = &fp.pattern
                            && let Some(ta) = &fp.type_annotation
                        {
                            let span = ta.type_annotation.span();
                            let raw = src
                                .get(span.start as usize..span.end as usize)
                                .unwrap_or("");
                            if let Some(peer) =
                                extract_peer_type_from_str(raw, target_type, declared_types)
                            {
                                param_types.insert(bi.name.to_string(), peer.clone());
                                if fp.accessibility.is_some() || fp.readonly {
                                    out.insert(bi.name.to_string(), peer);
                                }
                            }
                        }
                    }
                    if let Some(body) = &md.value.body {
                        for st in &body.statements {
                            if let Statement::ExpressionStatement(es) = st
                                && let Expression::AssignmentExpression(ae) = &es.expression
                                && let Some(fname) =
                                    super::ts_extract::ts_assign_target_this_prop(&ae.left)
                            {
                                match &ae.right {
                                    Expression::NewExpression(ne) => {
                                        if let Expression::Identifier(cid) = &ne.callee
                                            && cid.name.as_str() != target_type
                                            && declared_types.contains(cid.name.as_str())
                                        {
                                            out.insert(fname, cid.name.to_string());
                                        }
                                    }
                                    Expression::Identifier(rid) => {
                                        if let Some(peer) = param_types.get(rid.name.as_str()) {
                                            out.insert(fname, peer.clone());
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

fn py_ann_to_str(expr: &PyExpr) -> String {
    match expr {
        PyExpr::Name(n) => n.id.to_string(),
        PyExpr::Attribute(a) => a.attr.to_string(),
        PyExpr::Subscript(s) => format!("{}[{}]", py_ann_to_str(&s.value), py_ann_to_str(&s.slice)),
        PyExpr::BinOp(b) => format!("{} | {}", py_ann_to_str(&b.left), py_ann_to_str(&b.right)),
        PyExpr::Tuple(t) => t
            .elts
            .iter()
            .map(py_ann_to_str)
            .collect::<Vec<_>>()
            .join(", "),
        PyExpr::Constant(c) => match &c.value {
            py::Constant::Str(s) => s.clone(),
            _ => String::new(),
        },
        _ => String::new(),
    }
}

fn discover_py_owned_fields(
    stmts: &[PyStmt],
    target_type: &str,
    declared_types: &BTreeSet<String>,
    out: &mut BTreeMap<String, String>,
) {
    for s in stmts {
        let PyStmt::ClassDef(cls) = s else { continue };
        if cls.name.as_str() != target_type {
            continue;
        }
        for item in &cls.body {
            match item {
                PyStmt::AnnAssign(aa) => {
                    if let PyExpr::Name(n) = aa.target.as_ref() {
                        let raw = py_ann_to_str(&aa.annotation);
                        if let Some(peer) =
                            extract_peer_type_from_str(&raw, target_type, declared_types)
                        {
                            out.insert(n.id.to_string(), peer);
                        }
                    }
                }
                PyStmt::FunctionDef(f) if f.name.as_str() == "__init__" => {
                    let mut param_types: BTreeMap<String, String> = BTreeMap::new();
                    for arg in f.args.args.iter().chain(f.args.kwonlyargs.iter()) {
                        if let Some(ann) = &arg.def.annotation {
                            let raw = py_ann_to_str(ann);
                            if let Some(peer) =
                                extract_peer_type_from_str(&raw, target_type, declared_types)
                            {
                                param_types.insert(arg.def.arg.to_string(), peer);
                            }
                        }
                    }
                    for st in &f.body {
                        match st {
                            PyStmt::AnnAssign(aa) => {
                                if let Some(fname) = super::py_extract::py_expr_self_attr(&aa.target)
                                {
                                    let raw = py_ann_to_str(&aa.annotation);
                                    if let Some(peer) = extract_peer_type_from_str(
                                        &raw,
                                        target_type,
                                        declared_types,
                                    ) {
                                        out.insert(fname, peer);
                                    }
                                }
                            }
                            PyStmt::Assign(a) => {
                                for tgt in &a.targets {
                                    let Some(fname) = super::py_extract::py_expr_self_attr(tgt)
                                    else {
                                        continue;
                                    };
                                    match a.value.as_ref() {
                                        PyExpr::Call(c) => {
                                            if let PyExpr::Name(cn) = c.func.as_ref()
                                                && cn.id.as_str() != target_type
                                                && declared_types.contains(cn.id.as_str())
                                            {
                                                out.insert(fname, cn.id.to_string());
                                            }
                                        }
                                        PyExpr::Name(rn) => {
                                            if let Some(peer) = param_types.get(rn.id.as_str()) {
                                                out.insert(fname, peer.clone());
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Cross-Object Delegation & Callback Discovery (Rust, TypeScript/JS, Python)
// ---------------------------------------------------------------------------

fn discover_cross_object_calls_and_callbacks(
    all_files: &[(&str, &str)],
    owner_fsm: &ExtractedFsm,
    peer_fields: &BTreeMap<String, String>,
    own_fmap: &BTreeMap<String, String>,
) -> (Vec<CrossObjectCallSite>, Vec<CrossObjectCallbackSite>) {
    let mut calls = Vec::new();
    let mut cbs = Vec::new();
    let target_norm = normalize_rel_path(&owner_fsm.file);
    let own_src_to_pref: BTreeMap<String, (&ExtractedField, String)> = owner_fsm
        .fields
        .iter()
        .filter_map(|f| {
            own_fmap
                .get(&f.ilvm_name)
                .map(|pref| (f.source_name.clone(), (f, pref.clone())))
        })
        .collect();

    for &(path, src) in all_files {
        if owner_fsm.language != Language::Rust && normalize_rel_path(path) != target_norm {
            continue;
        }
        match owner_fsm.language {
            Language::Rust if path.ends_with(".rs") => {
                if let Ok(file) = syn::parse_file(src) {
                    scan_rust_cross_calls(
                        &file.items,
                        &owner_fsm.type_name,
                        peer_fields,
                        &own_src_to_pref,
                        &mut calls,
                        &mut cbs,
                    );
                }
            }
            Language::TypeScript => {
                let alloc = Allocator::default();
                let st = SourceType::from_path(path).unwrap_or_else(|_| SourceType::ts());
                let parsed = Parser::new(&alloc, src, st).parse();
                scan_ts_cross_calls(
                    &parsed.program.body,
                    src,
                    &owner_fsm.type_name,
                    peer_fields,
                    &own_src_to_pref,
                    &mut calls,
                    &mut cbs,
                );
            }
            Language::Python => {
                if let Ok(py::Mod::Module(m)) = py_parse(src, Mode::Module, path) {
                    scan_py_cross_calls(
                        &m.body,
                        src,
                        &owner_fsm.type_name,
                        peer_fields,
                        &own_src_to_pref,
                        &mut calls,
                        &mut cbs,
                    );
                }
            }
            _ => {}
        }
    }
    (calls, cbs)
}

fn scan_rust_cross_calls(
    items: &[Item],
    owner_type: &str,
    peer_fields: &BTreeMap<String, String>,
    own_fields: &BTreeMap<String, (&ExtractedField, String)>,
    calls: &mut Vec<CrossObjectCallSite>,
    cbs: &mut Vec<CrossObjectCallbackSite>,
) {
    #[allow(clippy::too_many_arguments)]
    fn walk_expr(
        expr: &Expr,
        caller: &str,
        peer_fields: &BTreeMap<String, String>,
        own_fields: &BTreeMap<String, (&ExtractedField, String)>,
        calls: &mut Vec<CrossObjectCallSite>,
        cbs: &mut Vec<CrossObjectCallbackSite>,
    ) {
        match expr {
            Expr::MethodCall(mc) => {
                let mname = mc.method.to_string();
                if let Some(fname) = rust_self_field_name(&mc.receiver)
                    && let Some(peer_type) = peer_fields.get(&fname)
                {
                    // Check if any arg is a closure registering a cross-object callback
                    let mut had_cb = false;
                    for arg in &mc.args {
                        if let Expr::Closure(cl) = arg {
                            let mut peer_calls = Vec::new();
                            let mut direct_stmts = Vec::new();
                            collect_rust_cb_effects(&cl.body, peer_fields, own_fields, &mut peer_calls, &mut direct_stmts);
                            if !peer_calls.is_empty() || !direct_stmts.is_empty() {
                                had_cb = true;
                                cbs.push(CrossObjectCallbackSite {
                                    caller_method: caller.to_string(),
                                    line: cl.span().start().line,
                                    is_async: false,
                                    peer_calls,
                                    direct_stmts,
                                });
                            }
                        }
                    }
                    if !had_cb {
                        calls.push(CrossObjectCallSite {
                            caller_method: caller.to_string(),
                            peer_type: peer_type.clone(),
                            peer_method: mname,
                        });
                    }
                }
                walk_expr(&mc.receiver, caller, peer_fields, own_fields, calls, cbs);
                for arg in &mc.args {
                    if !matches!(arg, Expr::Closure(_)) {
                        walk_expr(arg, caller, peer_fields, own_fields, calls, cbs);
                    }
                }
            }
            Expr::Block(b) => walk_block(&b.block, caller, peer_fields, own_fields, calls, cbs),
            Expr::If(ei) => {
                walk_expr(&ei.cond, caller, peer_fields, own_fields, calls, cbs);
                walk_block(&ei.then_branch, caller, peer_fields, own_fields, calls, cbs);
                if let Some((_, eb)) = &ei.else_branch {
                    walk_expr(eb, caller, peer_fields, own_fields, calls, cbs);
                }
            }
            Expr::Match(em) => {
                walk_expr(&em.expr, caller, peer_fields, own_fields, calls, cbs);
                for arm in &em.arms {
                    walk_expr(&arm.body, caller, peer_fields, own_fields, calls, cbs);
                }
            }
            Expr::Try(t) => walk_expr(&t.expr, caller, peer_fields, own_fields, calls, cbs),
            Expr::Await(a) => walk_expr(&a.base, caller, peer_fields, own_fields, calls, cbs),
            Expr::Assign(a) => {
                walk_expr(&a.right, caller, peer_fields, own_fields, calls, cbs);
            }
            Expr::Return(r) => {
                if let Some(e) = &r.expr {
                    walk_expr(e, caller, peer_fields, own_fields, calls, cbs);
                }
            }
            Expr::Call(c) => {
                for a in &c.args {
                    walk_expr(a, caller, peer_fields, own_fields, calls, cbs);
                }
            }
            _ => {}
        }
    }

    fn walk_block(
        block: &Block,
        caller: &str,
        peer_fields: &BTreeMap<String, String>,
        own_fields: &BTreeMap<String, (&ExtractedField, String)>,
        calls: &mut Vec<CrossObjectCallSite>,
        cbs: &mut Vec<CrossObjectCallbackSite>,
    ) {
        for st in &block.stmts {
            match st {
                Stmt::Local(loc) => {
                    if let Some(init) = &loc.init {
                        walk_expr(&init.expr, caller, peer_fields, own_fields, calls, cbs);
                    }
                }
                Stmt::Expr(e, _) => walk_expr(e, caller, peer_fields, own_fields, calls, cbs),
                _ => {}
            }
        }
    }

    for item in items {
        match item {
            Item::Impl(imp) => {
                let tail = match imp.self_ty.as_ref() {
                    syn::Type::Path(tp) => tp.path.segments.last().map(|s| s.ident.to_string()),
                    _ => None,
                };
                if tail.as_deref() != Some(owner_type) {
                    continue;
                }
                for ii in &imp.items {
                    if let ImplItem::Fn(m) = ii {
                        let mname = m.sig.ident.to_string();
                        walk_block(&m.block, &mname, peer_fields, own_fields, calls, cbs);
                    }
                }
            }
            Item::Mod(m) => {
                if let Some((_, sub)) = &m.content {
                    scan_rust_cross_calls(sub, owner_type, peer_fields, own_fields, calls, cbs);
                }
            }
            _ => {}
        }
    }
}

fn rust_self_field_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Field(ef) => {
            if let Expr::Path(p) = ef.base.as_ref()
                && p.path.is_ident("self")
                && let syn::Member::Named(id) = &ef.member
            {
                return Some(id.to_string());
            }
            None
        }
        Expr::MethodCall(mc) if matches!(mc.method.to_string().as_str(), "as_mut" | "as_ref" | "unwrap" | "lock" | "borrow_mut") => {
            rust_self_field_name(&mc.receiver)
        }
        Expr::Paren(p) => rust_self_field_name(&p.expr),
        _ => None,
    }
}

fn collect_rust_cb_effects(
    expr: &Expr,
    peer_fields: &BTreeMap<String, String>,
    own_fields: &BTreeMap<String, (&ExtractedField, String)>,
    peer_calls: &mut Vec<(String, String)>,
    direct_stmts: &mut Vec<AbsStmt>,
) {
    match expr {
        Expr::MethodCall(mc) => {
            if let Some(fname) = rust_self_field_name(&mc.receiver)
                && let Some(pt) = peer_fields.get(&fname)
            {
                peer_calls.push((pt.clone(), mc.method.to_string()));
            }
            collect_rust_cb_effects(&mc.receiver, peer_fields, own_fields, peer_calls, direct_stmts);
        }
        Expr::Assign(a) => {
            if let Some(fname) = rust_self_field_name(&a.left)
                && let Some((fld, pref_name)) = own_fields.get(&fname)
                && let Some(val) = super::rust_extract::rust_rhs_for_field(&a.right, fld)
            {
                direct_stmts.push(AbsStmt::Assign {
                    ilvm_field: pref_name.clone(),
                    expr: val,
                });
            }
        }
        Expr::Block(b) => {
            for st in &b.block.stmts {
                if let Stmt::Expr(e, _) = st {
                    collect_rust_cb_effects(e, peer_fields, own_fields, peer_calls, direct_stmts);
                }
            }
        }
        _ => {}
    }
}

fn scan_ts_cross_calls(
    stmts: &[Statement<'_>],
    src: &str,
    owner_type: &str,
    peer_fields: &BTreeMap<String, String>,
    own_fields: &BTreeMap<String, (&ExtractedField, String)>,
    calls: &mut Vec<CrossObjectCallSite>,
    cbs: &mut Vec<CrossObjectCallbackSite>,
) {
    #[allow(clippy::too_many_arguments)]
    fn walk_expr(
        expr: &Expression<'_>,
        src: &str,
        caller: &str,
        peer_fields: &BTreeMap<String, String>,
        own_fields: &BTreeMap<String, (&ExtractedField, String)>,
        calls: &mut Vec<CrossObjectCallSite>,
        cbs: &mut Vec<CrossObjectCallbackSite>,
    ) {
        match expr {
            Expression::CallExpression(ce) => {
                if let Some(mem) = ce.callee.as_member_expression()
                    && let MemberExpression::StaticMemberExpression(sme) = mem
                {
                    let mname = sme.property.name.as_str();
                    if let Some(fname) = super::ts_extract::ts_expr_this_prop(&sme.object)
                        && let Some(peer_type) = peer_fields.get(&fname)
                    {
                        let mut had_cb = false;
                        for arg in &ce.arguments {
                            if let Some(e) = arg.as_expression()
                                && let Some((is_async, span_start, cb_stmts, cb_expr)) =
                                    extract_ts_cb_body(e)
                            {
                                let mut peer_calls = Vec::new();
                                let mut direct_stmts = Vec::new();
                                if let Some(ex) = cb_expr {
                                    collect_ts_cb_expr(
                                        ex,
                                        peer_fields,
                                        own_fields,
                                        &mut peer_calls,
                                        &mut direct_stmts,
                                    );
                                } else {
                                    collect_ts_cb_stmts(
                                        cb_stmts,
                                        peer_fields,
                                        own_fields,
                                        &mut peer_calls,
                                        &mut direct_stmts,
                                    );
                                }
                                if !peer_calls.is_empty() || !direct_stmts.is_empty() {
                                    had_cb = true;
                                    cbs.push(CrossObjectCallbackSite {
                                        caller_method: caller.to_string(),
                                        line: byte_offset_to_line(src, span_start as usize),
                                        is_async,
                                        peer_calls,
                                        direct_stmts,
                                    });
                                }
                            }
                        }
                        if !had_cb {
                            calls.push(CrossObjectCallSite {
                                caller_method: caller.to_string(),
                                peer_type: peer_type.clone(),
                                peer_method: mname.to_string(),
                            });
                        }
                    }
                }
                for arg in &ce.arguments {
                    if let Some(e) = arg.as_expression()
                        && extract_ts_cb_body(e).is_none()
                    {
                        walk_expr(e, src, caller, peer_fields, own_fields, calls, cbs);
                    }
                }
            }
            Expression::AwaitExpression(a) => {
                walk_expr(&a.argument, src, caller, peer_fields, own_fields, calls, cbs)
            }
            Expression::ChainExpression(c) => {
                if let oxc_ast::ast::ChainElement::CallExpression(ce) = &c.expression
                    && let Some(mem) = ce.callee.as_member_expression()
                    && let MemberExpression::StaticMemberExpression(sme) = mem
                    && let Some(fname) = super::ts_extract::ts_expr_this_prop(&sme.object)
                    && let Some(peer_type) = peer_fields.get(&fname)
                {
                    calls.push(CrossObjectCallSite {
                        caller_method: caller.to_string(),
                        peer_type: peer_type.clone(),
                        peer_method: sme.property.name.to_string(),
                    });
                }
            }
            Expression::ParenthesizedExpression(p) => {
                walk_expr(&p.expression, src, caller, peer_fields, own_fields, calls, cbs)
            }
            Expression::AssignmentExpression(a) => {
                walk_expr(&a.right, src, caller, peer_fields, own_fields, calls, cbs)
            }
            _ => {}
        }
    }

    fn walk_stmts(
        stmts: &[Statement<'_>],
        src: &str,
        caller: &str,
        peer_fields: &BTreeMap<String, String>,
        own_fields: &BTreeMap<String, (&ExtractedField, String)>,
        calls: &mut Vec<CrossObjectCallSite>,
        cbs: &mut Vec<CrossObjectCallbackSite>,
    ) {
        for s in stmts {
            match s {
                Statement::ExpressionStatement(es) => {
                    walk_expr(&es.expression, src, caller, peer_fields, own_fields, calls, cbs)
                }
                Statement::VariableDeclaration(vd) => {
                    for d in &vd.declarations {
                        if let Some(init) = &d.init {
                            walk_expr(init, src, caller, peer_fields, own_fields, calls, cbs);
                        }
                    }
                }
                Statement::ReturnStatement(r) => {
                    if let Some(a) = &r.argument {
                        walk_expr(a, src, caller, peer_fields, own_fields, calls, cbs);
                    }
                }
                Statement::BlockStatement(bs) => {
                    walk_stmts(&bs.body, src, caller, peer_fields, own_fields, calls, cbs)
                }
                Statement::IfStatement(ifs) => {
                    walk_stmts(
                        std::slice::from_ref(&ifs.consequent),
                        src,
                        caller,
                        peer_fields,
                        own_fields,
                        calls,
                        cbs,
                    );
                    if let Some(alt) = &ifs.alternate {
                        walk_stmts(
                            std::slice::from_ref(alt),
                            src,
                            caller,
                            peer_fields,
                            own_fields,
                            calls,
                            cbs,
                        );
                    }
                }
                Statement::TryStatement(ts) => {
                    walk_stmts(&ts.block.body, src, caller, peer_fields, own_fields, calls, cbs);
                    if let Some(h) = &ts.handler {
                        walk_stmts(&h.body.body, src, caller, peer_fields, own_fields, calls, cbs);
                    }
                    if let Some(f) = &ts.finalizer {
                        walk_stmts(&f.body, src, caller, peer_fields, own_fields, calls, cbs);
                    }
                }
                _ => {}
            }
        }
    }

    for s in stmts {
        let cls = match s {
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
        let Some(cls) = cls else { continue };
        let Some(id) = &cls.id else { continue };
        if id.name.as_str() != owner_type {
            continue;
        }
        for elem in &cls.body.body {
            if let ClassElement::MethodDefinition(md) = elem
                && matches!(md.kind, oxc_ast::ast::MethodDefinitionKind::Method)
                && let Some(mname) = super::ts_extract::ts_prop_key_name(&md.key)
                && let Some(body) = &md.value.body
            {
                walk_stmts(
                    &body.statements,
                    src,
                    &mname,
                    peer_fields,
                    own_fields,
                    calls,
                    cbs,
                );
            }
        }
    }
}

type TsCbBody<'a> = (bool, u32, &'a [Statement<'a>], Option<&'a Expression<'a>>);

fn extract_ts_cb_body<'a>(expr: &'a Expression<'a>) -> Option<TsCbBody<'a>> {
    match expr {
        Expression::ArrowFunctionExpression(af) => match &af.body {
            oxc_ast::ast::ArrowFunctionBody::FunctionBody(fb) => {
                Some((af.r#async, af.span.start, fb.statements.as_slice(), None))
            }
            other => other
                .as_expression()
                .map(|e| (af.r#async, af.span.start, &[][..], Some(e))),
        },
        Expression::FunctionExpression(fe) => fe
            .body
            .as_ref()
            .map(|b| (fe.r#async, fe.span.start, b.statements.as_slice(), None)),
        Expression::ParenthesizedExpression(p) => extract_ts_cb_body(&p.expression),
        _ => None,
    }
}

fn collect_ts_cb_expr(
    expr: &Expression<'_>,
    peer_fields: &BTreeMap<String, String>,
    own_fields: &BTreeMap<String, (&ExtractedField, String)>,
    peer_calls: &mut Vec<(String, String)>,
    direct_stmts: &mut Vec<AbsStmt>,
) {
    match expr {
        Expression::CallExpression(ce) => {
            if let Some(mem) = ce.callee.as_member_expression()
                && let MemberExpression::StaticMemberExpression(sme) = mem
                && let Some(fname) = super::ts_extract::ts_expr_this_prop(&sme.object)
                && let Some(pt) = peer_fields.get(&fname)
            {
                peer_calls.push((pt.clone(), sme.property.name.to_string()));
            }
        }
        Expression::AssignmentExpression(ae) => {
            if let Some(fname) = super::ts_extract::ts_assign_target_this_prop(&ae.left)
                && let Some((fld, pref_name)) = own_fields.get(&fname)
                && let Some(val) = super::ts_extract::ts_rhs_for_field(&ae.right, fld)
            {
                direct_stmts.push(AbsStmt::Assign {
                    ilvm_field: pref_name.clone(),
                    expr: val,
                });
            }
        }
        Expression::AwaitExpression(a) => {
            collect_ts_cb_expr(&a.argument, peer_fields, own_fields, peer_calls, direct_stmts)
        }
        _ => {}
    }
}

fn collect_ts_cb_stmts(
    stmts: &[Statement<'_>],
    peer_fields: &BTreeMap<String, String>,
    own_fields: &BTreeMap<String, (&ExtractedField, String)>,
    peer_calls: &mut Vec<(String, String)>,
    direct_stmts: &mut Vec<AbsStmt>,
) {
    for s in stmts {
        match s {
            Statement::ExpressionStatement(es) => {
                collect_ts_cb_expr(&es.expression, peer_fields, own_fields, peer_calls, direct_stmts)
            }
            Statement::BlockStatement(bs) => {
                collect_ts_cb_stmts(&bs.body, peer_fields, own_fields, peer_calls, direct_stmts)
            }
            Statement::IfStatement(ifs) => {
                collect_ts_cb_stmts(
                    std::slice::from_ref(&ifs.consequent),
                    peer_fields,
                    own_fields,
                    peer_calls,
                    direct_stmts,
                );
                if let Some(alt) = &ifs.alternate {
                    collect_ts_cb_stmts(
                        std::slice::from_ref(alt),
                        peer_fields,
                        own_fields,
                        peer_calls,
                        direct_stmts,
                    );
                }
            }
            _ => {}
        }
    }
}

fn scan_py_cross_calls(
    stmts: &[PyStmt],
    src: &str,
    owner_type: &str,
    peer_fields: &BTreeMap<String, String>,
    own_fields: &BTreeMap<String, (&ExtractedField, String)>,
    calls: &mut Vec<CrossObjectCallSite>,
    cbs: &mut Vec<CrossObjectCallbackSite>,
) {
    #[allow(clippy::too_many_arguments)]
    fn walk_expr(
        expr: &PyExpr,
        src: &str,
        caller: &str,
        local_defs: &BTreeMap<&str, (bool, usize, &[PyStmt])>,
        peer_fields: &BTreeMap<String, String>,
        own_fields: &BTreeMap<String, (&ExtractedField, String)>,
        calls: &mut Vec<CrossObjectCallSite>,
        cbs: &mut Vec<CrossObjectCallbackSite>,
    ) {
        match expr {
            PyExpr::Await(a) => walk_expr(
                &a.value,
                src,
                caller,
                local_defs,
                peer_fields,
                own_fields,
                calls,
                cbs,
            ),
            PyExpr::Call(c) => {
                if let PyExpr::Attribute(attr) = c.func.as_ref()
                    && let Some(fname) = super::py_extract::py_expr_self_attr(&attr.value)
                    && let Some(peer_type) = peer_fields.get(&fname)
                {
                    let mut had_cb = false;
                    for arg in &c.args {
                        match arg {
                            PyExpr::Lambda(lam) => {
                                let mut peer_calls = Vec::new();
                                let direct_stmts = Vec::new();
                                collect_py_cb_expr(
                                    &lam.body,
                                    peer_fields,
                                    &mut peer_calls,
                                );
                                if !peer_calls.is_empty() || !direct_stmts.is_empty() {
                                    had_cb = true;
                                    cbs.push(CrossObjectCallbackSite {
                                        caller_method: caller.to_string(),
                                        line: byte_offset_to_line(src, lam.range.start().to_usize()),
                                        is_async: false,
                                        peer_calls,
                                        direct_stmts,
                                    });
                                }
                            }
                            PyExpr::Name(n) => {
                                if let Some(&(is_async, off, body)) = local_defs.get(n.id.as_str()) {
                                    let mut peer_calls = Vec::new();
                                    let mut direct_stmts = Vec::new();
                                    collect_py_cb_stmts(
                                        body,
                                        peer_fields,
                                        own_fields,
                                        &mut peer_calls,
                                        &mut direct_stmts,
                                    );
                                    if !peer_calls.is_empty() || !direct_stmts.is_empty() {
                                        had_cb = true;
                                        cbs.push(CrossObjectCallbackSite {
                                            caller_method: caller.to_string(),
                                            line: byte_offset_to_line(src, off),
                                            is_async,
                                            peer_calls,
                                            direct_stmts,
                                        });
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    if !had_cb {
                        calls.push(CrossObjectCallSite {
                            caller_method: caller.to_string(),
                            peer_type: peer_type.clone(),
                            peer_method: attr.attr.to_string(),
                        });
                    }
                }
                for arg in &c.args {
                    walk_expr(
                        arg,
                        src,
                        caller,
                        local_defs,
                        peer_fields,
                        own_fields,
                        calls,
                        cbs,
                    );
                }
            }
            _ => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn walk_stmts<'a>(
        stmts: &'a [PyStmt],
        src: &str,
        caller: &str,
        local_defs: &mut BTreeMap<&'a str, (bool, usize, &'a [PyStmt])>,
        peer_fields: &BTreeMap<String, String>,
        own_fields: &BTreeMap<String, (&ExtractedField, String)>,
        calls: &mut Vec<CrossObjectCallSite>,
        cbs: &mut Vec<CrossObjectCallbackSite>,
    ) {
        for s in stmts {
            match s {
                PyStmt::FunctionDef(f) => {
                    local_defs.insert(
                        f.name.as_str(),
                        (false, f.range.start().to_usize(), f.body.as_slice()),
                    );
                }
                PyStmt::AsyncFunctionDef(f) => {
                    local_defs.insert(
                        f.name.as_str(),
                        (true, f.range.start().to_usize(), f.body.as_slice()),
                    );
                }
                PyStmt::Expr(es) => walk_expr(
                    &es.value,
                    src,
                    caller,
                    local_defs,
                    peer_fields,
                    own_fields,
                    calls,
                    cbs,
                ),
                PyStmt::Assign(a) => walk_expr(
                    &a.value,
                    src,
                    caller,
                    local_defs,
                    peer_fields,
                    own_fields,
                    calls,
                    cbs,
                ),
                PyStmt::If(pif) => {
                    walk_stmts(
                        &pif.body,
                        src,
                        caller,
                        local_defs,
                        peer_fields,
                        own_fields,
                        calls,
                        cbs,
                    );
                    walk_stmts(
                        &pif.orelse,
                        src,
                        caller,
                        local_defs,
                        peer_fields,
                        own_fields,
                        calls,
                        cbs,
                    );
                }
                PyStmt::Try(pt) => {
                    walk_stmts(
                        &pt.body,
                        src,
                        caller,
                        local_defs,
                        peer_fields,
                        own_fields,
                        calls,
                        cbs,
                    );
                    for h in &pt.handlers {
                        let py::ExceptHandler::ExceptHandler(eh) = h;
                        walk_stmts(
                            &eh.body,
                            src,
                            caller,
                            local_defs,
                            peer_fields,
                            own_fields,
                            calls,
                            cbs,
                        );
                    }
                    walk_stmts(
                        &pt.finalbody,
                        src,
                        caller,
                        local_defs,
                        peer_fields,
                        own_fields,
                        calls,
                        cbs,
                    );
                }
                PyStmt::With(w) => walk_stmts(
                    &w.body,
                    src,
                    caller,
                    local_defs,
                    peer_fields,
                    own_fields,
                    calls,
                    cbs,
                ),
                PyStmt::AsyncWith(w) => walk_stmts(
                    &w.body,
                    src,
                    caller,
                    local_defs,
                    peer_fields,
                    own_fields,
                    calls,
                    cbs,
                ),
                _ => {}
            }
        }
    }

    for s in stmts {
        let PyStmt::ClassDef(cls) = s else { continue };
        if cls.name.as_str() != owner_type {
            continue;
        }
        for item in &cls.body {
            let (mname, body) = match item {
                PyStmt::FunctionDef(f) if f.name.as_str() != "__init__" => {
                    (f.name.as_str(), f.body.as_slice())
                }
                PyStmt::AsyncFunctionDef(f) => (f.name.as_str(), f.body.as_slice()),
                _ => continue,
            };
            let mut local_defs = BTreeMap::new();
            walk_stmts(
                body,
                src,
                mname,
                &mut local_defs,
                peer_fields,
                own_fields,
                calls,
                cbs,
            );
        }
    }
}

fn collect_py_cb_expr(
    expr: &PyExpr,
    peer_fields: &BTreeMap<String, String>,
    peer_calls: &mut Vec<(String, String)>,
) {
    match expr {
        PyExpr::Await(a) => collect_py_cb_expr(&a.value, peer_fields, peer_calls),
        PyExpr::Call(c) => {
            if let PyExpr::Attribute(attr) = c.func.as_ref()
                && let Some(fname) = super::py_extract::py_expr_self_attr(&attr.value)
                && let Some(pt) = peer_fields.get(&fname)
            {
                peer_calls.push((pt.clone(), attr.attr.to_string()));
            }
        }
        _ => {}
    }
}

fn collect_py_cb_stmts(
    stmts: &[PyStmt],
    peer_fields: &BTreeMap<String, String>,
    own_fields: &BTreeMap<String, (&ExtractedField, String)>,
    peer_calls: &mut Vec<(String, String)>,
    direct_stmts: &mut Vec<AbsStmt>,
) {
    for s in stmts {
        match s {
            PyStmt::Expr(es) => collect_py_cb_expr(&es.value, peer_fields, peer_calls),
            PyStmt::Assign(a) => {
                for t in &a.targets {
                    if let Some(fname) = super::py_extract::py_expr_self_attr(t)
                        && let Some((fld, pref_name)) = own_fields.get(&fname)
                        && let Some(val) = super::py_extract::py_rhs_for_field(&a.value, fld)
                    {
                        direct_stmts.push(AbsStmt::Assign {
                            ilvm_field: pref_name.clone(),
                            expr: val,
                        });
                    }
                }
            }
            PyStmt::If(pif) => {
                collect_py_cb_stmts(&pif.body, peer_fields, own_fields, peer_calls, direct_stmts);
                collect_py_cb_stmts(
                    &pif.orelse,
                    peer_fields,
                    own_fields,
                    peer_calls,
                    direct_stmts,
                );
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Abstract IR Remapping Helpers
// ---------------------------------------------------------------------------

fn remap_abs_cond_fields(cond: &AbsCond, fmap: &BTreeMap<String, String>) -> AbsCond {
    match cond {
        AbsCond::FieldBool {
            ilvm_field,
            expected,
        } => AbsCond::FieldBool {
            ilvm_field: fmap
                .get(ilvm_field)
                .cloned()
                .unwrap_or_else(|| ilvm_field.clone()),
            expected: *expected,
        },
        AbsCond::FieldEnumEq {
            ilvm_field,
            variant,
        } => AbsCond::FieldEnumEq {
            ilvm_field: fmap
                .get(ilvm_field)
                .cloned()
                .unwrap_or_else(|| ilvm_field.clone()),
            variant: variant.clone(),
        },
        AbsCond::FieldEnumNe {
            ilvm_field,
            variant,
        } => AbsCond::FieldEnumNe {
            ilvm_field: fmap
                .get(ilvm_field)
                .cloned()
                .unwrap_or_else(|| ilvm_field.clone()),
            variant: variant.clone(),
        },
        AbsCond::FieldCmp { left, right, eq } => AbsCond::FieldCmp {
            left: fmap.get(left).cloned().unwrap_or_else(|| left.clone()),
            right: fmap.get(right).cloned().unwrap_or_else(|| right.clone()),
            eq: *eq,
        },
        AbsCond::Not(inner) => AbsCond::Not(Box::new(remap_abs_cond_fields(inner, fmap))),
        AbsCond::And(l, r) => AbsCond::And(
            Box::new(remap_abs_cond_fields(l, fmap)),
            Box::new(remap_abs_cond_fields(r, fmap)),
        ),
        AbsCond::Or(l, r) => AbsCond::Or(
            Box::new(remap_abs_cond_fields(l, fmap)),
            Box::new(remap_abs_cond_fields(r, fmap)),
        ),
        AbsCond::ExternalParam {
            param_name,
            source_hint,
        } => AbsCond::ExternalParam {
            param_name: param_name.clone(),
            source_hint: source_hint.clone(),
        },
    }
}

fn remap_abs_stmts_fields(stmts: &[AbsStmt], fmap: &BTreeMap<String, String>) -> Vec<AbsStmt> {
    stmts
        .iter()
        .map(|s| match s {
            AbsStmt::Assign { ilvm_field, expr } => AbsStmt::Assign {
                ilvm_field: fmap
                    .get(ilvm_field)
                    .cloned()
                    .unwrap_or_else(|| ilvm_field.clone()),
                expr: expr.clone(),
            },
            AbsStmt::IoCheckpoint {
                line,
                reason,
                on_error,
                on_cancel,
            } => AbsStmt::IoCheckpoint {
                line: *line,
                reason: reason.clone(),
                on_error: remap_abs_stmts_fields(on_error, fmap),
                on_cancel: remap_abs_stmts_fields(on_cancel, fmap),
            },
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => AbsStmt::If {
                cond: remap_abs_cond_fields(cond, fmap),
                then_body: remap_abs_stmts_fields(then_body, fmap),
                else_body: remap_abs_stmts_fields(else_body, fmap),
            },
            AbsStmt::ReturnOk => AbsStmt::ReturnOk,
            AbsStmt::ReturnErr(msg) => AbsStmt::ReturnErr(msg.clone()),
        })
        .collect()
}

fn rebind_cond(cond: &AbsCond, binder: &mut ExtCondBinder) -> Option<AbsCond> {
    match cond {
        AbsCond::ExternalParam { source_hint, .. } => binder.bind(source_hint.clone()),
        AbsCond::Not(inner) => Some(AbsCond::Not(Box::new(rebind_cond(inner, binder)?))),
        AbsCond::And(l, r) => Some(AbsCond::And(
            Box::new(rebind_cond(l, binder)?),
            Box::new(rebind_cond(r, binder)?),
        )),
        AbsCond::Or(l, r) => Some(AbsCond::Or(
            Box::new(rebind_cond(l, binder)?),
            Box::new(rebind_cond(r, binder)?),
        )),
        other => Some(other.clone()),
    }
}

fn rebind_stmt_params(stmts: &[AbsStmt], binder: &mut ExtCondBinder) -> Vec<AbsStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        match s {
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let tb = rebind_stmt_params(then_body, binder);
                let eb = rebind_stmt_params(else_body, binder);
                if let Some(rc) = rebind_cond(cond, binder) {
                    out.push(AbsStmt::If {
                        cond: rc,
                        then_body: tb,
                        else_body: eb,
                    });
                } else {
                    out.extend(tb);
                    out.extend(eb);
                }
            }
            AbsStmt::IoCheckpoint {
                line,
                reason,
                on_error,
                on_cancel,
            } => out.push(AbsStmt::IoCheckpoint {
                line: *line,
                reason: reason.clone(),
                on_error: rebind_stmt_params(on_error, binder),
                on_cancel: rebind_stmt_params(on_cancel, binder),
            }),
            other => out.push(other.clone()),
        }
    }
    out
}

fn count_checkpoints(stmts: &[AbsStmt]) -> usize {
    let mut n = 0usize;
    for s in stmts {
        match s {
            AbsStmt::IoCheckpoint { .. } => n += 1,
            AbsStmt::If {
                then_body,
                else_body,
                ..
            } => {
                n += count_checkpoints(then_body) + count_checkpoints(else_body);
            }
            _ => {}
        }
    }
    n.min(MAX_CHECKPOINTS_PER_FLOW)
}

fn splice_before_trailing_return(body: &mut Vec<AbsStmt>, extra: Vec<AbsStmt>) {
    if extra.is_empty() {
        return;
    }
    if matches!(body.last(), Some(AbsStmt::ReturnOk)) {
        let ret = body.pop().unwrap();
        body.extend(extra);
        body.push(ret);
    } else {
        body.extend(extra);
    }
}
