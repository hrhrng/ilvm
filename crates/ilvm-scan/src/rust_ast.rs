use std::collections::{BTreeMap, BTreeSet};

use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{
    Attribute, BinOp, Block, Expr, ExprAssign, ExprBinary, ExprIf, ExprMatch, ExprMethodCall,
    ExprTry, Fields, FnArg, ImplItem, Item, ItemFn, ItemImpl, Pat, ReturnType, Stmt, Type,
};

use crate::lib_model::{ActiveFileModels, LibraryModelRegistry};
use crate::model::{
    AstFinding, AstScanReport, AstStateField, FindingKind, HelperClearsMap, Language,
    MethodFieldSummary, OuterEnumSummary, ScanOptions, Severity, TypeStateMatrix,
    is_audit_teardown_name,
};
use crate::workspace::{peel_rust_wrapper_inner_type, rust_same_module_family};

/// Canonical workspace-scoped Rust struct identifier: `(file_idx, struct_name)`.
type StructKey = (usize, String);
/// Canonical workspace-scoped Rust enum identifier: `(file_idx, enum_name)`.
type EnumKey = (usize, String);
/// Wrapper field map on an outer struct: `wrapper_field_name -> (target_struct_key, target_known_fields)`.
type WrapperTargetsMap = BTreeMap<String, (StructKey, BTreeMap<String, &'static str>)>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum CallerKind {
    FallibleCtor,
    DropImpl,
    Regular,
}

struct DeferredMethodFinding {
    struct_key: StructKey,
    method_name: String,
    is_pub_or_trait: bool,
    is_by_value_self: bool,
    is_early_return_tear: bool,
    finding: AstFinding,
}

struct RustStructInfo {
    line: usize,
    suppressed_clippy_bools: bool,
    is_serde_dto: bool,
    /// Stdlib state-bearing fields: `field_name -> (compact_ty, kind)`
    fields: BTreeMap<String, (String, &'static str)>,
    /// All fields (including `Notify`, `Condvar`, `Thread`, `AtomicU8`, `Mutex`, `JoinHandle`, etc.)
    all_fields: BTreeMap<String, String>,
}

struct RustEnumInfo {
    line: usize,
    variant_count: usize,
    is_serde_dto: bool,
    is_error_enum: bool,
}

fn resolve_rust_key(
    from_file_idx: usize,
    name: &str,
    files: &[(&str, &str)],
    by_name: &BTreeMap<String, Vec<usize>>,
) -> Option<(usize, String)> {
    let candidates = by_name.get(name)?;
    if candidates.contains(&from_file_idx) {
        return Some((from_file_idx, name.to_string()));
    }
    let family_matches: Vec<usize> = candidates
        .iter()
        .copied()
        .filter(|&c| rust_same_module_family(files[from_file_idx].0, files[c].0))
        .collect();
    if family_matches.len() == 1 {
        return Some((family_matches[0], name.to_string()));
    }
    if candidates.len() == 1 {
        return Some((candidates[0], name.to_string()));
    }
    None
}

/// Pure, zero-I/O single-file Rust AST + path-sensitive intra-procedural CFG + data-flow analyzer (`syn`).
pub fn scan_rust_file(file: &str, src: &str, options: ScanOptions, report: &mut AstScanReport) {
    scan_rust_workspace(&[(file, src)], options, report);
}

/// Pure, zero-I/O workspace-level multi-file Rust AST + CFG + data-flow analyzer (`syn`).
/// Pass 1 parses every `.rs` file once and builds a lightweight cross-file index linking:
/// - split-file `struct` declarations with cross-file `impl` / `impl Drop` / `impl Future` blocks;
/// - `Arc<Mutex<Inner>>` / `RwLock<Inner>` / `Box<Inner>` wrapper fields to their target inner structs;
/// - cross-file bit-shift helpers and `impl Error` enums.
///
/// Uses zero user-identifier wordlists and zero compilation.
pub fn scan_rust_workspace(
    files: &[(&str, &str)],
    options: ScanOptions,
    report: &mut AstScanReport,
) {
    scan_rust_workspace_with_models(files, options, &LibraryModelRegistry::empty(), report);
}

pub fn scan_rust_workspace_with_models(
    files: &[(&str, &str)],
    options: ScanOptions,
    models: &LibraryModelRegistry,
    report: &mut AstScanReport,
) {
    if files.is_empty() {
        return;
    }

    // Isolate large workspaces on a short-lived worker thread so `proc-macro2`'s thread-local
    // `SOURCE_MAP` (which uses monotonic `u32` byte offsets and never frees entries until thread
    // exit) is reclaimed as soon as Stage-1 scanning completes.
    let total_bytes: usize = files.iter().map(|(_, s)| s.len()).sum();
    if files.len() >= 32 || total_bytes >= 1_048_576 {
        let ran = std::thread::scope(|s| {
            std::thread::Builder::new()
                .name("ilvm-rust-scan".to_string())
                .stack_size(16 * 1024 * 1024)
                .spawn_scoped(s, || scan_rust_workspace_inner(files, options, models, report))
                .ok()
                .and_then(|h| h.join().ok())
                .is_some()
        });
        if ran {
            return;
        }
    }

    scan_rust_workspace_inner(files, options, models, report);
}

fn scan_rust_workspace_inner(
    files: &[(&str, &str)],
    options: ScanOptions,
    models: &LibraryModelRegistry,
    report: &mut AstScanReport,
) {
    // Pass 1: Parse each Rust file once and collect all production structs, enums, impls, and free fns
    let mut parsed_files: Vec<Option<syn::File>> = Vec::with_capacity(files.len());
    let mut file_models: Vec<ActiveFileModels> = Vec::with_capacity(files.len());
    for &(file, src) in files {
        report.files_scanned += 1;
        report.rust_files += 1;
        file_models.push(models.active_for_file(Language::Rust, src));
        match syn::parse_file(src) {
            Ok(f) => parsed_files.push(Some(f)),
            Err(err) => {
                report
                    .parse_errors
                    .push(format!("{file}: rust parse error: {err}"));
                parsed_files.push(None);
            }
        }
    }

    let mut structs_by_key: BTreeMap<StructKey, RustStructInfo> = BTreeMap::new();
    let mut structs_by_name: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut enums_by_key: BTreeMap<EnumKey, RustEnumInfo> = BTreeMap::new();
    let mut enums_by_name: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut file_impls: Vec<(usize, &ItemImpl)> = Vec::new();
    let mut file_free_fns: Vec<(usize, &ItemFn)> = Vec::new();
    let mut file_has_small_int_consts: Vec<bool> = vec![false; files.len()];

    for (file_idx, parsed_opt) in parsed_files.iter().enumerate() {
        let Some(parsed) = parsed_opt.as_ref() else {
            continue;
        };
        let mut local_structs = BTreeMap::new();
        let mut local_enums = BTreeMap::new();
        let mut local_impls = Vec::new();
        let mut local_free_fns = Vec::new();
        let mut has_small_int = false;
        collect_prod_items(
            &parsed.items,
            &mut local_structs,
            &mut local_enums,
            &mut local_impls,
            &mut local_free_fns,
            &mut has_small_int,
            options.heuristic_audit,
            &file_models[file_idx],
        );
        file_has_small_int_consts[file_idx] = has_small_int;
        for (sname, sinfo) in local_structs {
            structs_by_name
                .entry(sname.clone())
                .or_default()
                .push(file_idx);
            structs_by_key.insert((file_idx, sname), sinfo);
        }
        for (ename, einfo) in local_enums {
            enums_by_name
                .entry(ename.clone())
                .or_default()
                .push(file_idx);
            enums_by_key.insert((file_idx, ename), einfo);
        }
        for imp in local_impls {
            file_impls.push((file_idx, imp));
        }
        for func in local_free_fns {
            file_free_fns.push((file_idx, func));
        }
    }

    // Resolve wrapper-inner links (`Arc<Mutex<Inner>>`, `RwLock<Inner>`, `Box<Inner>`, etc.)
    let mut wrapper_targets_by_struct: BTreeMap<StructKey, WrapperTargetsMap> = BTreeMap::new();
    for (owner_key, sinfo) in &structs_by_key {
        let mut wmap: WrapperTargetsMap = BTreeMap::new();
        for (fname, fty) in &sinfo.all_fields {
            if let Some(inner_name) = peel_rust_wrapper_inner_type(fty)
                && let Some(target_key) =
                    resolve_rust_key(owner_key.0, &inner_name, files, &structs_by_name)
                && target_key != *owner_key
                && let Some(target_info) = structs_by_key.get(&target_key)
                && !target_info.fields.is_empty()
            {
                let target_known: BTreeMap<String, &'static str> = target_info
                    .fields
                    .iter()
                    .map(|(k, (_, kind))| (k.clone(), *kind))
                    .collect();
                wmap.insert(fname.clone(), (target_key, target_known));
                report.workspace_links.wrapper_inner_links += 1;
            }
        }
        if !wmap.is_empty() {
            wrapper_targets_by_struct.insert(owner_key.clone(), wmap);
        }
    }
    let empty_wrappers: WrapperTargetsMap = BTreeMap::new();

    // 1-hop workspace call graph: which free functions execute bit-shifts (`<<` / `>>`)
    let mut shift_helper_fns: BTreeSet<String> = BTreeSet::new();
    let mut enum_methods_or_fns: BTreeMap<EnumKey, BTreeSet<String>> = BTreeMap::new();
    let mut enum_delegates_to_other_enum: BTreeSet<EnumKey> = BTreeSet::new();
    let mut error_enums: BTreeSet<EnumKey> = BTreeSet::new();

    for (file_idx, func) in &file_free_fns {
        let fname = func.sig.ident.to_string();
        if block_has_bit_shift(&func.block) {
            shift_helper_fns.insert(fname.clone());
        }
        // Under `--core`, identify free functions taking a local/resolved enum and matching on it
        if options.audit_outer_enums && block_has_match_or_matches(&func.block) {
            let mut param_types = BTreeSet::new();
            for input in &func.sig.inputs {
                if let FnArg::Typed(pt) = input {
                    collect_type_idents(&pt.ty, &mut param_types);
                }
            }
            for pty in &param_types {
                if let Some(ekey) = resolve_rust_key(*file_idx, pty, files, &enums_by_name) {
                    enum_methods_or_fns
                        .entry(ekey)
                        .or_default()
                        .insert(fname.clone());
                }
            }
        }
    }

    // Per-struct analysis state keyed by canonical `StructKey = (owner_file_idx, struct_name)`
    let mut field_tracks: BTreeMap<StructKey, BTreeMap<String, AstStateField>> = BTreeMap::new();
    let mut method_tracks: BTreeMap<StructKey, Vec<MethodFieldSummary>> = BTreeMap::new();
    let mut has_drop_map: BTreeMap<StructKey, bool> = BTreeMap::new();
    let mut is_future_driver: BTreeMap<StructKey, bool> = BTreeMap::new();
    let mut struct_has_bit_packed_cas: BTreeMap<StructKey, bool> = BTreeMap::new();
    let mut struct_has_atomic_cas_or_arith: BTreeMap<StructKey, bool> = BTreeMap::new();
    let mut struct_has_small_int_consts: BTreeMap<StructKey, bool> = BTreeMap::new();
    let mut struct_non_monotonic_atomics: BTreeMap<StructKey, BTreeSet<String>> = BTreeMap::new();
    let mut struct_mutated_enum_fields: BTreeMap<StructKey, BTreeSet<String>> = BTreeMap::new();
    let mut struct_effectful_cols: BTreeMap<StructKey, BTreeSet<String>> = BTreeMap::new();
    let mut struct_method_callers: BTreeMap<(StructKey, String), BTreeSet<CallerKind>> =
        BTreeMap::new();
    let mut deferred_findings: Vec<DeferredMethodFinding> = Vec::new();

    for (skey, sinfo) in &structs_by_key {
        let mut fmap = BTreeMap::new();
        for (fname, (fty, fkind)) in &sinfo.fields {
            fmap.insert(
                fname.clone(),
                AstStateField {
                    name: fname.clone(),
                    ty: fty.clone(),
                    kind: (*fkind).to_string(),
                    populated_in: BTreeSet::new(),
                    cleared_in: BTreeSet::new(),
                    read_in: BTreeSet::new(),
                    guarded_in: BTreeSet::new(),
                },
            );
        }
        field_tracks.insert(skey.clone(), fmap);
        method_tracks.insert(skey.clone(), Vec::new());
        if file_has_small_int_consts[skey.0] {
            struct_has_small_int_consts.insert(skey.clone(), true);
        }
    }

    // Pass 2: Walk every impl block across the workspace and perform path-sensitive CFG + data-flow analysis
    for (impl_file_idx, item_impl) in &file_impls {
        let file = files[*impl_file_idx].0;
        let Some(type_name) = extract_impl_type_name(&item_impl.self_ty) else {
            continue;
        };
        let trait_name = item_impl
            .trait_
            .as_ref()
            .and_then(|(_, path, _)| path.segments.last().map(|s| s.ident.to_string()));
        let is_drop_impl = trait_name.as_deref() == Some("Drop");
        let is_future_impl = trait_name.as_deref() == Some("Future");

        let resolved_enum = resolve_rust_key(*impl_file_idx, &type_name, files, &enums_by_name);
        if matches!(trait_name.as_deref(), Some("Error"))
            && let Some(ekey) = &resolved_enum
        {
            error_enums.insert(ekey.clone());
        }

        // Under `--core`, classify inherent methods on enums purely by type-theoretic transition signatures
        if options.audit_outer_enums
            && let Some(ekey) = &resolved_enum
            && trait_name.is_none()
        {
            for impl_item in &item_impl.items {
                if let ImplItem::Fn(m) = impl_item
                    && !has_cfg_test(&m.attrs)
                {
                    let mname = m.sig.ident.to_string();
                    let ret_ty = return_type_compact(&m.sig.output);
                    let is_conversion_to_other_enum = returns_other_user_type(&ret_ty, &type_name)
                        && m.sig.inputs.len() == 1
                        && block_is_pure_match_mapping(&m.block);
                    if is_conversion_to_other_enum {
                        enum_delegates_to_other_enum.insert(ekey.clone());
                    } else if is_enum_endomorphic_transition_sig(&m.sig, &type_name)
                        && block_has_match_or_matches(&m.block)
                    {
                        enum_methods_or_fns
                            .entry(ekey.clone())
                            .or_default()
                            .insert(mname);
                    }
                }
            }
        }

        let resolved_struct = resolve_rust_key(*impl_file_idx, &type_name, files, &structs_by_name);
        if let Some((owner_file_idx, _)) = &resolved_struct
            && *owner_file_idx != *impl_file_idx
        {
            report.workspace_links.cross_file_impls += 1;
        }
        let owner_key = resolved_struct
            .clone()
            .unwrap_or_else(|| (*impl_file_idx, type_name.clone()));

        if file_has_small_int_consts[*impl_file_idx] {
            struct_has_small_int_consts.insert(owner_key.clone(), true);
        }
        if is_drop_impl {
            has_drop_map.insert(owner_key.clone(), true);
        }
        if is_future_impl {
            is_future_driver.insert(owner_key.clone(), true);
        }

        let known_fields: BTreeMap<String, &'static str> = resolved_struct
            .as_ref()
            .and_then(|k| structs_by_key.get(k))
            .map(|s| {
                s.fields
                    .iter()
                    .map(|(k, (_, kind))| (k.clone(), *kind))
                    .collect()
            })
            .unwrap_or_default();
        let all_struct_fields: BTreeMap<String, String> = resolved_struct
            .as_ref()
            .and_then(|k| structs_by_key.get(k))
            .map(|s| s.all_fields.clone())
            .unwrap_or_default();
        let wrapper_targets = resolved_struct
            .as_ref()
            .and_then(|k| wrapper_targets_by_struct.get(k))
            .unwrap_or(&empty_wrappers);

        for impl_item in &item_impl.items {
            let ImplItem::Fn(method) = impl_item else {
                continue;
            };
            if has_cfg_test(&method.attrs) {
                continue;
            }
            let mname = method.sig.ident.to_string();
            let mline = method.sig.ident.span().start().line;
            let is_async = method.sig.asyncness.is_some();
            let is_pub_or_trait =
                matches!(method.vis, syn::Visibility::Public(_)) || trait_name.is_some();
            // Pure AST signature: associated fn with no `self` receiver is a constructor/factory
            let is_ctor = !method_has_self_receiver(&method.sig);
            let is_by_value_self = method_is_by_value_self(&method.sig);
            let is_fallible_ctor = is_ctor && return_type_is_result_of_self(&method.sig, &type_name);
            // Pure AST signature: `(mut self, ...) -> Self` or `(&mut self, ...) -> &mut Self`
            let is_fluent = is_rust_fluent_builder_sig(&method.sig, &type_name);
            // Pure Sink-Return signature: returns `()` or `Result<(), _>` (NOT `Poll<...>`, `Option<...>`, or value)
            let is_sink_return = is_rust_sink_return_sig(&method.sig);

            let mut cfg = MethodCfgAnalysis::new(
                &known_fields,
                &all_struct_fields,
                &type_name,
                wrapper_targets,
                options.cf_fp_refinement_enabled(),
                &file_models[*impl_file_idx],
            );
            cfg.analyze_block(&method.block);
            cfg.finalize_early_return_tears();

            // Record intra-type & cross-file call graph edges for caller reachability & constructor-only escape checks
            for callee in &cfg.self_calls {
                struct_method_callers
                    .entry((owner_key.clone(), callee.clone()))
                    .or_default()
                    .insert(if is_drop_impl {
                        CallerKind::DropImpl
                    } else {
                        CallerKind::Regular
                    });
            }
            for callee in &cfg.local_self_calls {
                struct_method_callers
                    .entry((owner_key.clone(), callee.clone()))
                    .or_default()
                    .insert(if is_fallible_ctor {
                        CallerKind::FallibleCtor
                    } else {
                        CallerKind::Regular
                    });
            }
            // Record 1-hop wrapper -> inner struct method calls (`self.inner.lock().cleanup()`)
            for (tkey, callees) in &cfg.wrapper_method_calls {
                for callee in callees {
                    struct_method_callers
                        .entry((tkey.clone(), callee.clone()))
                        .or_default()
                        .insert(if is_drop_impl {
                            CallerKind::DropImpl
                        } else if is_fallible_ctor {
                            CallerKind::FallibleCtor
                        } else {
                            CallerKind::Regular
                        });
                }
            }
            if !cfg.effectful_removed_fields.is_empty() {
                struct_effectful_cols
                    .entry(owner_key.clone())
                    .or_default()
                    .extend(cfg.effectful_removed_fields.iter().cloned());
            }

            // 1-hop workspace call graph: method executes CAS AND (shifts directly OR calls a shift helper)
            let calls_shift_helper = cfg
                .called_free_fns
                .iter()
                .any(|f| shift_helper_fns.contains(f));
            if cfg.has_atomic_cas && (cfg.has_bit_shift || calls_shift_helper) {
                struct_has_bit_packed_cas.insert(owner_key.clone(), true);
            }
            if cfg.has_atomic_cas || cfg.has_atomic_non_monotonic {
                struct_has_atomic_cas_or_arith.insert(owner_key.clone(), true);
            }
            if !cfg.non_monotonic_atomic_fields.is_empty() {
                struct_non_monotonic_atomics
                    .entry(owner_key.clone())
                    .or_default()
                    .extend(cfg.non_monotonic_atomic_fields.iter().cloned());
            }
            if !cfg.mutated_non_std_fields.is_empty() {
                struct_mutated_enum_fields
                    .entry(owner_key.clone())
                    .or_default()
                    .extend(cfg.mutated_non_std_fields.iter().cloned());
            }

            // Update owning struct's matrices
            if let Some(fmap) = field_tracks.get_mut(&owner_key) {
                for f in &cfg.populates {
                    if let Some(sf) = fmap.get_mut(f)
                        && !is_ctor
                    {
                        sf.populated_in.insert(mname.clone());
                    }
                }
                for f in &cfg.clears {
                    if let Some(sf) = fmap.get_mut(f)
                        && !is_ctor
                    {
                        sf.cleared_in.insert(mname.clone());
                    }
                }
                for f in &cfg.reads {
                    if let Some(sf) = fmap.get_mut(f) {
                        sf.read_in.insert(mname.clone());
                    }
                }
                for f in &cfg.guards {
                    if let Some(sf) = fmap.get_mut(f) {
                        sf.guarded_in.insert(mname.clone());
                    }
                }
                if let Some(mlist) = method_tracks.get_mut(&owner_key) {
                    mlist.push(MethodFieldSummary {
                        method_name: mname.clone(),
                        line: mline,
                        is_async,
                        is_constructor: is_ctor,
                        is_teardown: is_drop_impl,
                        is_drop_teardown: is_drop_impl,
                        is_sink_return,
                        is_fluent_builder_step: is_fluent,
                        reads: cfg.reads.clone(),
                        guards: cfg.guards.clone(),
                        populates: cfg.populates.clone(),
                        clears: cfg.clears.clone(),
                        whole_clears: cfg.whole_clears.clone(),
                        bulk_clears: cfg.bulk_clears.clone(),
                        self_calls: cfg.self_calls.clone(),
                        await_points: cfg.await_points,
                        early_exits: cfg.early_exits,
                    });
                }
            }

            // Propagate wrapper-inner field operations (`self.inner.lock().flag = ...`) onto each touched inner struct
            let mut touched_inners: BTreeSet<StructKey> = BTreeSet::new();
            touched_inners.extend(cfg.inner_reads.keys().cloned());
            touched_inners.extend(cfg.inner_guards.keys().cloned());
            touched_inners.extend(cfg.inner_populates.keys().cloned());
            touched_inners.extend(cfg.inner_clears.keys().cloned());
            touched_inners.extend(cfg.inner_effectful_removed.keys().cloned());
            for tkey in touched_inners {
                let outer_label = format!("{type_name}::{mname}");
                let i_reads = cfg.inner_reads.get(&tkey).cloned().unwrap_or_default();
                let i_guards = cfg.inner_guards.get(&tkey).cloned().unwrap_or_default();
                let i_pops = cfg.inner_populates.get(&tkey).cloned().unwrap_or_default();
                let i_clears = cfg.inner_clears.get(&tkey).cloned().unwrap_or_default();
                let i_whole = cfg.inner_whole_clears.get(&tkey).cloned().unwrap_or_default();
                let i_bulk = cfg.inner_bulk_clears.get(&tkey).cloned().unwrap_or_default();

                if let Some(ef) = cfg.inner_effectful_removed.get(&tkey) {
                    struct_effectful_cols
                        .entry(tkey.clone())
                        .or_default()
                        .extend(ef.iter().cloned());
                }
                if is_drop_impl && !i_clears.is_empty() {
                    has_drop_map.insert(tkey.clone(), true);
                }
                if let Some(fmap) = field_tracks.get_mut(&tkey) {
                    for f in &i_pops {
                        if let Some(sf) = fmap.get_mut(f)
                            && !is_ctor
                        {
                            sf.populated_in.insert(outer_label.clone());
                        }
                    }
                    for f in &i_clears {
                        if let Some(sf) = fmap.get_mut(f)
                            && !is_ctor
                        {
                            sf.cleared_in.insert(outer_label.clone());
                        }
                    }
                    for f in &i_reads {
                        if let Some(sf) = fmap.get_mut(f) {
                            sf.read_in.insert(outer_label.clone());
                        }
                    }
                    for f in &i_guards {
                        if let Some(sf) = fmap.get_mut(f) {
                            sf.guarded_in.insert(outer_label.clone());
                        }
                    }
                    if let Some(mlist) = method_tracks.get_mut(&tkey) {
                        mlist.push(MethodFieldSummary {
                            method_name: outer_label,
                            line: mline,
                            is_async,
                            is_constructor: is_ctor,
                            is_teardown: is_drop_impl && !i_clears.is_empty(),
                            is_drop_teardown: is_drop_impl && !i_clears.is_empty(),
                            is_sink_return,
                            is_fluent_builder_step: is_fluent,
                            reads: i_reads,
                            guards: i_guards,
                            populates: i_pops,
                            clears: i_clears,
                            whole_clears: i_whole,
                            bulk_clears: i_bulk,
                            self_calls: cfg
                                .wrapper_method_calls
                                .get(&tkey)
                                .cloned()
                                .unwrap_or_default(),
                            await_points: cfg.await_points,
                            early_exits: cfg.early_exits,
                        });
                    }
                }
            }

            // Defer Pass C & D method findings until workspace caller reachability is resolved
            if !cfg.early_return_torn_fields.is_empty() && !is_ctor {
                let fields: Vec<String> = cfg.early_return_torn_fields.iter().cloned().collect();
                deferred_findings.push(DeferredMethodFinding {
                    struct_key: owner_key.clone(),
                    method_name: mname.clone(),
                    is_pub_or_trait,
                    is_by_value_self,
                    is_early_return_tear: true,
                    finding: AstFinding {
                        severity: Severity::High,
                        kind: FindingKind::EarlyReturnStateTear,
                        patterns: Vec::new(),
                        language: Language::Rust,
                        file: file.to_string(),
                        line: cfg.first_tear_line.unwrap_or(mline),
                        type_name: type_name.clone(),
                        method_name: Some(mname.clone()),
                        caller_scope: None,
                        fields: fields.clone(),
                        summary: format!(
                            "`{}::{}` mutates [{}] before an unguarded `?` early return without rollback/cleanup",
                            type_name,
                            mname,
                            fields.join(", ")
                        ),
                        fix_hint: "Use an RAII guard, `.inspect_err(...)` cleanup, or defer state mutation until after fallible `?` calls succeed.".to_string(),
                    },
                });
            }

            // Pass C2 (Pure receiver-based Future::poll error-handling asymmetry):
            if is_future_impl && mname == "poll" {
                for (recv, try_line, call_name) in &cfg.unguarded_receiver_tries {
                    if cfg.error_handled_receivers.contains(recv) {
                        deferred_findings.push(DeferredMethodFinding {
                            struct_key: owner_key.clone(),
                            method_name: mname.clone(),
                            is_pub_or_trait: true,
                            is_by_value_self: false,
                            is_early_return_tear: false,
                            finding: AstFinding {
                                severity: Severity::High,
                                kind: FindingKind::EarlyReturnStateTear,
                                patterns: Vec::new(),
                                language: Language::Rust,
                                file: file.to_string(),
                                line: *try_line,
                                type_name: type_name.clone(),
                                method_name: Some(mname.clone()),
                                caller_scope: Some("public".to_string()),
                                fields: vec![call_name.clone()],
                                summary: format!(
                                    "`Future::poll` on `{type_name}` propagates `{recv}.{call_name}(...)?` without cleanup, whereas sibling error branches explicitly handle `{recv}`"
                                ),
                                fix_hint: "Attach `.inspect_err(|_| { ...cleanup... })?` before propagating the error out of `poll`.".to_string(),
                            },
                        });
                        break;
                    }
                }
            }

            // Defer Pass D: Intra-procedural async `.await` cancel-safety CFG findings
            if is_async && !cfg.await_cancel_torn_fields.is_empty() {
                let fields: Vec<String> = cfg.await_cancel_torn_fields.iter().cloned().collect();
                deferred_findings.push(DeferredMethodFinding {
                    struct_key: owner_key.clone(),
                    method_name: mname.clone(),
                    is_pub_or_trait,
                    is_by_value_self,
                    is_early_return_tear: false,
                    finding: AstFinding {
                        severity: Severity::High,
                        kind: FindingKind::AsyncAwaitCancelUnsafe,
                        patterns: Vec::new(),
                        language: Language::Rust,
                        file: file.to_string(),
                        line: cfg.first_await_hazard_line.unwrap_or(mline),
                        type_name: type_name.clone(),
                        method_name: Some(mname.clone()),
                        caller_scope: None,
                        fields: fields.clone(),
                        summary: format!(
                            "async `{}::{}` mutates [{}] before `.await` and clears/finalizes after `.await` — dropping the Future at `.await` leaves torn/leaked state",
                            type_name,
                            mname,
                            fields.join(", ")
                        ),
                        fix_hint: "Guard the pre-`.await` mutation with a `Drop` guard (RAII) or split into explicit persisted checkpoints (Begin -> Effect -> Commit).".to_string(),
                    },
                });
            }

            // Pass D2: Async spawn/acquire before `.await`, published/registered only after `.await`
            if is_async && !cfg.async_unhanded_resources.is_empty() {
                let vars: Vec<String> = cfg.async_unhanded_resources.iter().cloned().collect();
                deferred_findings.push(DeferredMethodFinding {
                    struct_key: owner_key.clone(),
                    method_name: mname.clone(),
                    is_pub_or_trait,
                    is_by_value_self,
                    is_early_return_tear: false,
                    finding: AstFinding {
                        severity: Severity::High,
                        kind: FindingKind::AsyncAwaitCancelUnsafe,
                        patterns: Vec::new(),
                        language: Language::Rust,
                        file: file.to_string(),
                        line: cfg.first_await_hazard_line.unwrap_or(mline),
                        type_name: type_name.clone(),
                        method_name: Some(mname.clone()),
                        caller_scope: None,
                        fields: vars.clone(),
                        summary: format!(
                            "async `{}::{}` acquires [{}] before `.await` and inserts/stores it into `self` after `.await` — cancelling at `.await` can orphan the live resource",
                            type_name,
                            mname,
                            vars.join(", ")
                        ),
                        fix_hint: "Encode explicit startup handoff state or register an abort guard before `.await`.".to_string(),
                    },
                });
            }
        }
    }

    // Resolve deferred method findings with workspace caller scope & escape-analysis suppression
    for mut df in deferred_findings {
        let scope = if df.is_pub_or_trait {
            "public"
        } else if let Some(callers) =
            struct_method_callers.get(&(df.struct_key.clone(), df.method_name.clone()))
        {
            if !callers.is_empty() && callers.iter().all(|c| *c == CallerKind::FallibleCtor) {
                "constructor_only"
            } else if !callers.is_empty() && callers.iter().all(|c| *c == CallerKind::DropImpl) {
                "drop_only"
            } else {
                "internal_only"
            }
        } else {
            "internal_only"
        };
        if df.is_early_return_tear && (df.is_by_value_self || scope == "constructor_only") {
            continue;
        }
        df.finding.caller_scope = Some(scope.to_string());
        report.findings.push(df.finding);
    }

    // Rule 4: Outer Stateful Enum triage (only under `--core`, pure endomorphic transition check)
    if options.audit_outer_enums {
        for (ekey, einfo) in &enums_by_key {
            let (e_file_idx, ename) = ekey;
            let file = files[*e_file_idx].0;
            if einfo.variant_count < 2 || einfo.is_error_enum || error_enums.contains(ekey) {
                continue;
            }
            let delegated = enum_delegates_to_other_enum.contains(ekey);
            let fns: Vec<String> = enum_methods_or_fns
                .get(ekey)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default();
            let has_logic = !delegated && !fns.is_empty();
            report.outer_stateful_enums.push(OuterEnumSummary {
                file: file.to_string(),
                line: einfo.line,
                name: ename.clone(),
                variant_count: einfo.variant_count,
                has_transition_logic: has_logic,
                is_serde_dto: einfo.is_serde_dto,
                methods_or_fns: fns.clone(),
            });
            if has_logic {
                report.findings.push(AstFinding {
                    severity: Severity::Medium,
                    kind: FindingKind::OuterStatefulEnum,
                    patterns: Vec::new(),
                    language: Language::Rust,
                    file: file.to_string(),
                    line: einfo.line,
                    type_name: ename.clone(),
                    method_name: None,
                    caller_scope: None,
                    fields: fns.clone(),
                    summary: format!(
                        "outer enum `{ename}` ({} variants) has transition/validation logic outside `--core`: [{}]",
                        einfo.variant_count,
                        fns.join(", ")
                    ),
                    fix_hint: format!(
                        "Evaluate whether `{ename}` is a P0 lifecycle/upgrade state machine that should be moved into `--core`."
                    ),
                });
            }
        }
    }

    // Build per-struct matrices & emit unified IMPLICIT_FSM + ASYMMETRIC_CLEANUP (pure data-flow)
    for (skey, sinfo) in &structs_by_key {
        let (s_file_idx, sname) = skey;
        let file = files[*s_file_idx].0;
        let has_small_int_consts = *struct_has_small_int_consts.get(skey).unwrap_or(&false);
        let Some(fmap) = field_tracks.get(skey) else {
            continue;
        };
        let mut methods = method_tracks.get(skey).cloned().unwrap_or_default();
        let has_drop = *has_drop_map.get(skey).unwrap_or(&false);

        // 1-hop intra-type call-graph propagation for clears / whole_clears / bulk_clears
        let helper_clears: HelperClearsMap = methods
            .iter()
            .map(|m| {
                (
                    m.method_name.clone(),
                    (m.clears.clone(), m.whole_clears.clone(), m.bulk_clears.clone()),
                )
            })
            .collect();
        for m in &mut methods {
            let calls: Vec<String> = m.self_calls.iter().cloned().collect();
            for callee in calls {
                if let Some((c, wc, bc)) = helper_clears.get(&callee) {
                    m.clears.extend(c.iter().cloned());
                    m.whole_clears.extend(wc.iter().cloned());
                    m.bulk_clears.extend(bc.iter().cloned());
                }
            }
            // Pure Sink-Teardown semantics (zero method-name matching):
            // `impl Drop`, OR a Sink-returning (`()` / `Result<(), _>`) method that populates 0 resources,
            // releases ≥1 resource wholly, AND either performs a bulk release (`.clear()`/`.drain()`/`.abort()`)
            // OR releases/transitions ≥2 distinct fields (excludes single `Option::take()` step consumption!).
            if !m.is_teardown && !m.is_constructor && m.is_sink_return {
                let whole_clears_res = m.whole_clears.iter().any(|f| {
                    fmap.get(f)
                        .is_some_and(|sf| matches!(sf.kind.as_str(), "option" | "collection" | "handle"))
                });
                let bulk_clears_res = m.bulk_clears.iter().any(|f| {
                    fmap.get(f)
                        .is_some_and(|sf| matches!(sf.kind.as_str(), "option" | "collection" | "handle"))
                });
                let populates_res = m.populates.iter().any(|f| {
                    fmap.get(f)
                        .is_some_and(|sf| matches!(sf.kind.as_str(), "option" | "collection" | "handle"))
                });
                let multi_field_teardown = m.whole_clears.len() >= 2
                    || (whole_clears_res && m.populates.iter().any(|f| {
                        fmap.get(f).is_some_and(|sf| matches!(sf.kind.as_str(), "bool" | "atomic_bool"))
                    }));
                if whole_clears_res && !populates_res && (bulk_clears_res || multi_field_teardown) {
                    m.is_teardown = true;
                }
            }
            // Opt-in `--audit` heuristic: lifecycle-named teardown methods clearing ≥1 tracked
            // resource without populating resources.
            if options.heuristic_audit
                && !m.is_teardown
                && !m.is_constructor
                && is_audit_teardown_name(&m.method_name)
                && !m.clears.is_empty()
            {
                let populates_res = m.populates.iter().any(|f| {
                    fmap.get(f)
                        .is_some_and(|sf| matches!(sf.kind.as_str(), "option" | "collection" | "handle"))
                });
                if !populates_res {
                    m.is_teardown = true;
                }
            }
        }

        let has_teardown = has_drop || methods.iter().any(|m| m.is_teardown);

        // Pure DTO Filter: Serde DTO with zero non-constructor mutating methods
        let non_ctor_mutating: Vec<&MethodFieldSummary> = methods
            .iter()
            .filter(|m| !m.is_constructor && (!m.populates.is_empty() || !m.clears.is_empty()))
            .collect();
        if sinfo.is_serde_dto && non_ctor_mutating.is_empty() && !sinfo.suppressed_clippy_bools {
            continue;
        }

        // Pure Fluent Builder Filter (zero `*Builder`/`*Config` name lists!):
        // Every non-constructor mutating method is a consuming/chaining builder setter (`mut self -> Self`
        // or `&mut self -> &mut Self`). Read-only `validate(&self)` does not make a builder a runtime FSM.
        let any_field_guarded = fmap.values().any(|sf| !sf.guarded_in.is_empty());
        let is_pure_builder = !non_ctor_mutating.is_empty()
            && non_ctor_mutating.iter().all(|m| m.is_fluent_builder_step);
        if is_pure_builder {
            continue;
        }

        // Pure Active State Variables: mutated AND (participates in control-flow guard OR non-monotone populate+clear)
        let active_fields: Vec<AstStateField> = fmap
            .values()
            .filter(|sf| sf.is_active_state_var())
            .cloned()
            .collect();

        // Pure AST Explicit-Enum Governance check:
        // Only a *mutated* non-primitive/non-std field (e.g. `self.phase = ...` / `self.lifecycle.commit(...)`)
        // counts as an active governing FSM — NOT an immutable resource variant enum like `ProcessHandle`.
        let has_mutated_fsm_field = struct_mutated_enum_fields
            .get(skey)
            .is_some_and(|s| !s.is_empty());

        let governed_and_clean = has_mutated_fsm_field && active_fields.len() < 2;

        // Pure RAII Single-Teardown Handle check (zero name lists!):
        // Owns a `JoinHandle` and ONLY mutates in constructor or teardown (zero active non-teardown mutators)
        let owns_join_handle = sinfo.all_fields.values().any(|ty| ty.contains("JoinHandle"));
        let pure_raii_handle = owns_join_handle
            && non_ctor_mutating.iter().all(|m| m.is_teardown)
            && !any_field_guarded;

        let mut fsm_patterns: Vec<String> = Vec::new();
        let mut fsm_fields: BTreeMap<String, String> = BTreeMap::new();
        let mut fsm_notes: Vec<String> = Vec::new();
        let mut combo_states_opt: Option<u64> = None;

        // Pattern 1: multi_flag (≥2 active state-machine variables under pure data-flow!)
        if !governed_and_clean
            && !pure_raii_handle
            && (active_fields.len() >= 2
                || (sinfo.suppressed_clippy_bools
                    && !active_fields.is_empty()
                    && fmap.len() >= 2))
        {
            let bits = active_fields.len().clamp(2, 30) as u32;
            let combo_states = 1u64 << bits;
            combo_states_opt = Some(combo_states);
            fsm_patterns.push("multi_flag".to_string());
            for f in &active_fields {
                fsm_fields.insert(f.name.clone(), f.kind.clone());
            }
            fsm_notes.push(format!(
                "~{combo_states} implicit states across {} active (guarded/toggled) fields{}",
                active_fields.len(),
                if sinfo.suppressed_clippy_bools {
                    " (with #[allow(clippy::struct_excessive_bools)])"
                } else {
                    ""
                }
            ));
        }

        // Pattern 2: atomic_encoded (pure type + CAS/1-hop-shift + non-monotonic atomic arithmetic;
        // pure `fetch_add`-only unguarded telemetry counters are excluded by monotonicity!)
        if !governed_and_clean {
            let small_atomics: Vec<(String, String)> = sinfo
                .all_fields
                .iter()
                .filter(|(_, ty)| ty.contains("AtomicU8") || ty.contains("AtomicU16"))
                .map(|(n, ty)| (n.clone(), ty.clone()))
                .collect();
            let u64_atomics: Vec<(String, String)> = sinfo
                .all_fields
                .iter()
                .filter(|(_, ty)| ty.contains("AtomicU64") || ty.contains("AtomicUsize"))
                .map(|(n, ty)| (n.clone(), ty.clone()))
                .collect();
            let non_monotonic_atomics: Vec<(String, String)> = sinfo
                .all_fields
                .iter()
                .filter(|(n, ty)| {
                    (ty.contains("AtomicU32") || ty.contains("AtomicU64") || ty.contains("AtomicU8"))
                        && (struct_non_monotonic_atomics
                            .get(skey)
                            .is_some_and(|s| s.contains(*n))
                            || fmap.get(*n).is_some_and(|sf| !sf.guarded_in.is_empty()))
                })
                .map(|(n, ty)| (n.clone(), ty.clone()))
                .collect();
            let has_waiter = has_sync_waiter_field(&sinfo.all_fields);
            let has_bool_atomic = sinfo.all_fields.values().any(|ty| ty.contains("AtomicBool"));
            let bit_packed = *struct_has_bit_packed_cas.get(skey).unwrap_or(&false);
            let has_cas_or_arith = *struct_has_atomic_cas_or_arith.get(skey).unwrap_or(&false);

            if !small_atomics.is_empty() && (has_waiter || has_small_int_consts || has_cas_or_arith)
            {
                fsm_patterns.push("atomic_encoded".to_string());
                for (n, ty) in small_atomics {
                    fsm_fields.insert(n, ty);
                }
                fsm_notes.push("AtomicU8/AtomicU16 phase states + waiter/consts/CAS".to_string());
            } else if !u64_atomics.is_empty() && bit_packed {
                fsm_patterns.push("atomic_encoded".to_string());
                for (n, ty) in u64_atomics {
                    fsm_fields.insert(n, ty);
                }
                fsm_notes.push("bit-packed AtomicU64 with 1-hop shift + compare_exchange".to_string());
            } else if non_monotonic_atomics.len() >= 2 && (has_bool_atomic || has_waiter) {
                fsm_patterns.push("atomic_encoded".to_string());
                for (n, ty) in non_monotonic_atomics {
                    fsm_fields.insert(n, ty);
                }
                fsm_notes.push("non-monotonic atomic counters (fetch_sub/CAS/guarded) + close/waiter".to_string());
            }
        }

        // Pattern 3: coupled_collections (pure data-flow coupling OR disjoint Set+Map / multi-concurrent-map)
        if !governed_and_clean {
            let collection_fields: Vec<(String, String)> = sinfo
                .all_fields
                .iter()
                .filter(|(_, ty)| is_collection_type_with_audit(ty, options.heuristic_audit))
                .map(|(n, ty)| (n.clone(), ty.clone()))
                .collect();
            if collection_fields.len() >= 2 {
                let col_names: BTreeSet<&str> =
                    collection_fields.iter().map(|(n, _)| n.as_str()).collect();
                // Criterion A (Pure Data-Flow Transfer): some method removes from C1 and inserts into C2
                let has_transfer_edge = methods.iter().any(|m| {
                    !m.is_constructor
                        && m.clears.iter().any(|c1| {
                            col_names.contains(c1.as_str())
                                && m.populates
                                    .iter()
                                    .any(|c2| c2 != c1 && col_names.contains(c2.as_str()))
                        })
                });
                // Criterion B (Pure Data-Flow Co-Mutation): ≥2 active collections mutated in the same method
                let active_cols: BTreeSet<&str> = active_fields
                    .iter()
                    .filter(|f| f.kind == "collection")
                    .map(|f| f.name.as_str())
                    .collect();
                let has_active_comutation = active_cols.len() >= 2
                    && methods.iter().any(|m| {
                        !m.is_constructor
                            && m.populates
                                .union(&m.clears)
                                .filter(|f| active_cols.contains(f.as_str()))
                                .count()
                                >= 2
                    });
                // Criterion C (Structural Disjoint-Table Shape for external-impl inner structs):
                // Set + Map/Deque ONLY if the struct has no own methods (external owner) AND has a
                // VecDeque/concurrent map (excludes static immutable options/graph structs!),
                // OR ≥2 concurrent/locked maps.
                let has_set = collection_fields
                    .iter()
                    .any(|(_, ty)| ty.contains("HashSet") || ty.contains("BTreeSet") || ty.contains("IndexSet"));
                let has_queue_or_concurrent_map = collection_fields.iter().any(|(_, ty)| {
                    ty.contains("VecDeque")
                        || ty.contains("DashMap")
                        || ty.contains("ConcurrentHashMap")
                        || (ty.contains("Mutex<")
                            && is_collection_type_with_audit(ty, options.heuristic_audit))
                });
                let concurrent_maps = collection_fields
                    .iter()
                    .filter(|(_, ty)| {
                        ty.contains("ConcurrentHashMap")
                            || ty.contains("DashMap")
                            || (ty.contains("Mutex<")
                                && is_collection_type_with_audit(ty, options.heuristic_audit))
                    })
                    .count();

                // Opt-in `--audit` heuristic: ≥2 ecosystem collections with ≥1 mutated/guarded collection
                // and co-access across any non-constructor method (catches `IndexMap`/`FuturesUnordered`/`TimeCache`).
                let audit_col_coupling = options.heuristic_audit
                    && !active_cols.is_empty()
                    && methods.iter().any(|m| {
                        !m.is_constructor
                            && m.populates
                                .iter()
                                .chain(m.clears.iter())
                                .chain(m.reads.iter())
                                .filter(|f| col_names.contains(f.as_str()))
                                .collect::<BTreeSet<_>>()
                                .len()
                                >= 2
                    });

                if has_transfer_edge
                    || has_active_comutation
                    || (methods.is_empty() && has_set && has_queue_or_concurrent_map)
                    || concurrent_maps >= 2
                    || audit_col_coupling
                {
                    // Keep only active collections when methods exist; otherwise report the structural set
                    let reported_cols: Vec<(String, String)> = if active_cols.len() >= 2 {
                        collection_fields
                            .into_iter()
                            .filter(|(n, _)| active_cols.contains(n.as_str()))
                            .collect()
                    } else {
                        collection_fields
                    };
                    if reported_cols.len() >= 2 {
                        let is_audit_only = !has_transfer_edge
                            && !has_active_comutation
                            && !(methods.is_empty() && has_set && has_queue_or_concurrent_map)
                            && concurrent_maps < 2;
                        fsm_patterns.push(if is_audit_only {
                            "audit_coupled_collections".to_string()
                        } else {
                            "coupled_collections".to_string()
                        });
                        for (n, ty) in &reported_cols {
                            fsm_fields.insert(n.clone(), ty.clone());
                        }
                        fsm_notes.push(format!(
                            "{} {}collections",
                            reported_cols.len(),
                            if is_audit_only {
                                "audit-coupled "
                            } else {
                                "data-flow-coupled "
                            }
                        ));
                    }
                }
            }
        }

        // Pattern 4: barrier_drain (stdlib sync waiter paired with mutable atomic/lock/token state)
        if !governed_and_clean && !pure_raii_handle {
            let sync_waiters: Vec<(String, String)> = sinfo
                .all_fields
                .iter()
                .filter(|(_, ty)| is_sync_waiter_type(ty))
                .map(|(n, ty)| (n.clone(), ty.clone()))
                .collect();
            let sync_state: Vec<(String, String)> = sinfo
                .all_fields
                .iter()
                .filter(|(_, ty)| {
                    ty.contains("AtomicBool")
                        || ty.contains("AtomicU64")
                        || ty.contains("AtomicUsize")
                        || ty.contains("AtomicU32")
                        || ty.contains("Mutex<")
                        || ty.contains("RwLock<")
                        || ty.contains("CancellationToken")
                })
                .map(|(n, ty)| (n.clone(), ty.clone()))
                .collect();
            let has_cancel_token = sinfo
                .all_fields
                .values()
                .any(|ty| ty.contains("CancellationToken"));
            if (!sync_waiters.is_empty() && !sync_state.is_empty())
                || (has_cancel_token && sync_state.len() >= 2)
            {
                fsm_patterns.push("barrier_drain".to_string());
                for (n, ty) in sync_state {
                    fsm_fields.insert(n, ty);
                }
                for (n, ty) in sync_waiters {
                    fsm_fields.insert(n, ty);
                }
                fsm_notes.push("sync waiter paired with atomic/lock/cancellation state".to_string());
            }
        }

        // Pattern 5 (Stage-1 Heuristic Candidate Locator ONLY — never emits a direct finding!):
        // Under `--audit`, widen Stage-1 candidate matrices to include async poll drivers
        // (`poll`/`poll_next`/`poll_ready`) and ecosystem collection structs (`IndexMap`/
        // `FuturesUnordered`/`TimeCache`) so Stage-2 formal BFS (`fsm-check`) renders the verdict.
        let mut matrix_emitted = false;
        if !fsm_patterns.is_empty() {
            let audit_only_fsm = fsm_patterns.iter().all(|p| p.starts_with("audit_"));
            let field_list: Vec<String> = fsm_fields
                .into_iter()
                .map(|(n, ty)| format!("{n}:{ty}"))
                .collect();
            if !audit_only_fsm {
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::ImplicitFsm,
                    patterns: fsm_patterns.clone(),
                    language: Language::Rust,
                    file: file.to_string(),
                    line: sinfo.line,
                    type_name: sname.clone(),
                    method_name: None,
                    caller_scope: None,
                    fields: field_list.clone(),
                    summary: format!(
                        "struct `{sname}` [{}]: {} [{}]",
                        fsm_patterns.join("+"),
                        fsm_notes.join("; "),
                        field_list.join(", ")
                    ),
                    fix_hint: format!(
                        "Consolidate implicit lifecycle state into an explicit pure FSM (run `ilvm fsm-scan --scaffold {sname}` for a starter `.ilvm` spec)."
                    ),
                });
            }

            if let Some(combo_states) = combo_states_opt.or_else(|| {
                if active_fields.len() >= 2 {
                    Some(1u64 << (active_fields.len().min(30) as u32))
                } else if audit_only_fsm && !fmap.is_empty() {
                    Some(1u64 << (fmap.len().clamp(1, 30) as u32))
                } else {
                    None
                }
            }) {
                let candidate_fields: Vec<AstStateField> = if active_fields.len() >= 2 {
                    active_fields.clone()
                } else {
                    fmap.values().cloned().collect()
                };
                report.matrices.push(TypeStateMatrix {
                    file: file.to_string(),
                    line: sinfo.line,
                    language: Language::Rust,
                    type_name: sname.clone(),
                    suppressed_clippy_bools: sinfo.suppressed_clippy_bools,
                    has_teardown_method: has_teardown,
                    state_fields: candidate_fields,
                    methods: methods.clone(),
                    combo_states,
                });
                matrix_emitted = true;
            }
        }

        if options.heuristic_audit && !matrix_emitted && !governed_and_clean && !pure_raii_handle {
            let has_poll_driver = methods.iter().any(|m| {
                matches!(
                    m.method_name.as_str(),
                    "poll" | "poll_next" | "poll_ready" | "poll_close" | "poll_flush"
                )
            });
            let mutated_state_fields: Vec<AstStateField> =
                fmap.values().filter(|sf| sf.is_mutated()).cloned().collect();
            if (has_poll_driver && !mutated_state_fields.is_empty())
                || (has_teardown && !mutated_state_fields.is_empty())
            {
                let combo_states = 1u64 << (mutated_state_fields.len().clamp(1, 30) as u32);
                report.matrices.push(TypeStateMatrix {
                    file: file.to_string(),
                    line: sinfo.line,
                    language: Language::Rust,
                    type_name: sname.clone(),
                    suppressed_clippy_bools: sinfo.suppressed_clippy_bools,
                    has_teardown_method: has_teardown,
                    state_fields: fmap.values().cloned().collect(),
                    methods: methods.clone(),
                    combo_states,
                });
            }
        }

        // Pass B: Asymmetric Init/Teardown Cleanup (pure data-flow + Rust Drop ownership semantics)
        let teardown_methods: Vec<&MethodFieldSummary> =
            methods.iter().filter(|m| m.is_teardown).collect();
        let drop_only_teardown =
            !teardown_methods.is_empty() && teardown_methods.iter().all(|m| m.is_drop_teardown);
        let effectful_cols = struct_effectful_cols.get(skey);
        if !teardown_methods.is_empty() && !pure_raii_handle {
            let mut cleared_in_teardown: BTreeSet<String> = BTreeSet::new();
            for tm in &teardown_methods {
                cleared_in_teardown.extend(tm.clears.iter().cloned());
            }
            let tracked_resources: Vec<String> = fmap
                .values()
                .filter(|f| {
                    let basic = matches!(f.kind.as_str(), "option" | "collection" | "handle")
                        && !f.populated_in.is_empty()
                        && (f.kind == "handle"
                            || !f.cleared_in.is_empty()
                            || !f.guarded_in.is_empty());
                    if !basic {
                        return false;
                    }
                    // Rust ownership semantics: in `Drop::drop(&mut self)`, owned plain-data fields
                    // (e.g. `Option<PathBuf>`, `HashMap<K, PlainSnapshot>`) are auto-dropped by rustc
                    // without calling `.clear()`. Only handles, shared `Arc<...>`, or collections
                    // whose elements require explicit release calls need manual cleanup in `Drop`.
                    if drop_only_teardown {
                        f.kind == "handle"
                            || effectful_cols.is_some_and(|s| s.contains(&f.name))
                            || f.ty.contains("Arc<")
                            || f.ty.contains("JoinHandle")
                            || f.ty.contains("AbortHandle")
                            || f.ty.contains("Child")
                            || f.ty.contains("Sender")
                            || f.ty.contains("RawFd")
                            || f.ty.contains("OwnedFd")
                    } else {
                        true
                    }
                })
                .map(|f| f.name.clone())
                .collect();

            if !tracked_resources.is_empty() && !cleared_in_teardown.is_empty() {
                let cleared_tracked_count = cleared_in_teardown
                    .iter()
                    .filter(|name| {
                        fmap.get(*name).is_some_and(|sf| {
                            matches!(sf.kind.as_str(), "collection" | "timer" | "handle" | "option")
                        })
                    })
                    .count();
                let uncleaned: Vec<String> = tracked_resources
                    .into_iter()
                    .filter(|name| !cleared_in_teardown.contains(name))
                    .collect();
                if !uncleaned.is_empty() {
                    let td_names: Vec<&str> = teardown_methods
                        .iter()
                        .map(|m| m.method_name.as_str())
                        .collect();
                    let mut patterns = Vec::new();
                    if cleared_tracked_count >= 2 && uncleaned.len() <= 2 {
                        patterns.push("sibling_teardown_omission".to_string());
                    }
                    report.findings.push(AstFinding {
                        severity: Severity::High,
                        kind: FindingKind::AsymmetricCleanup,
                        patterns,
                        language: Language::Rust,
                        file: file.to_string(),
                        line: sinfo.line,
                        type_name: sname.clone(),
                        method_name: Some(td_names.join(",")),
                        caller_scope: None,
                        fields: uncleaned.clone(),
                        summary: format!(
                            "struct `{sname}` teardown [{}] clears some fields but never releases tracked resource(s) [{}]",
                            td_names.join(", "),
                            uncleaned.join(", ")
                        ),
                        fix_hint: "Clear/take/drain every tracked handle or lifecycle map in Drop/teardown paths to prevent resource leaks.".to_string(),
                    });
                }
            }
        }

        // Pass B3: Missing Teardown Cleanup (pure data-flow):
        // Collection populated in one method and whose removed elements are passed to an effectful
        // release call in another method, yet the struct has NEITHER `impl Drop` NOR any bulk
        // `.drain()`/`.clear()` teardown path.
        if !has_drop && !pure_raii_handle
            && let Some(ecols) = effectful_cols
        {
            let missing_teardown: Vec<String> = ecols
                .iter()
                .filter(|col| {
                    fmap.get(*col)
                        .is_some_and(|sf| sf.kind == "collection" && !sf.populated_in.is_empty())
                        && !methods.iter().any(|m| m.bulk_clears.contains(*col))
                })
                .cloned()
                .collect();
            if !missing_teardown.is_empty() {
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::MissingTeardownCleanup,
                    patterns: Vec::new(),
                    language: Language::Rust,
                    file: file.to_string(),
                    line: sinfo.line,
                    type_name: sname.clone(),
                    method_name: None,
                    caller_scope: None,
                    fields: missing_teardown.clone(),
                    summary: format!(
                        "struct `{sname}` stores effectfully-released resources in [{}] (insert + remove-then-release) without `impl Drop` or any bulk `.drain()`/`.clear()` teardown",
                        missing_teardown.join(", ")
                    ),
                    fix_hint: "Implement `Drop` or an explicit teardown method that drains the collection and releases every remaining resource.".to_string(),
                });
            }
        }

        // Pass B2: Detaching `JoinHandle` held alongside live channels/collections without `impl Drop`
        if !has_drop && !pure_raii_handle {
            let unguarded_joins: Vec<String> = sinfo
                .all_fields
                .iter()
                .filter(|(_, ty)| {
                    ty.contains("JoinHandle<")
                        && !ty.starts_with("Option<")
                        && !ty.contains("AbortOnDropHandle")
                })
                .map(|(n, _)| n.clone())
                .collect();
            let has_sibling_io_or_queue = sinfo.all_fields.values().any(|ty| {
                ty.contains("Sender<") || ty.contains("Receiver<") || is_collection_type(ty)
            });
            let joins_never_cleared = unguarded_joins
                .iter()
                .all(|j| !methods.iter().any(|m| m.clears.contains(j)));
            if !unguarded_joins.is_empty() && has_sibling_io_or_queue && joins_never_cleared {
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::AsymmetricCleanup,
                    patterns: Vec::new(),
                    language: Language::Rust,
                    file: file.to_string(),
                    line: sinfo.line,
                    type_name: sname.clone(),
                    method_name: None,
                    caller_scope: None,
                    fields: unguarded_joins.clone(),
                    summary: format!(
                        "struct `{sname}` owns JoinHandle [{}] alongside live channels/queues without `impl Drop` — dropping detaches the background task instead of aborting it",
                        unguarded_joins.join(", ")
                    ),
                    fix_hint: "Implement `Drop` calling `.abort()` on the JoinHandle (or wrap it in an abort-on-drop guard).".to_string(),
                });
            }
        }
    }

    // Pass 4: Pure structural CFG checks across all free functions and impl methods:
    // (A) Sibling `match` arm cleanup asymmetry (≥2 shared cleanup anchors, missing slot call)
    // (B) Phase-2 unraced `.await` while holding a workspace-verified `impl Drop` RAII guard
    for &(file_idx, func) in &file_free_fns {
        let file = files[file_idx].0;
        let fn_name = func.sig.ident.to_string();
        check_rust_sibling_arm_cleanup_asymmetry(file, &fn_name, &fn_name, &func.block, report);
        if func.sig.asyncness.is_some() {
            check_rust_phase2_unraced_await(
                file,
                &fn_name,
                &fn_name,
                &func.sig,
                &func.block,
                file_idx,
                files,
                &structs_by_name,
                &has_drop_map,
                report,
            );
        }
    }
    for &(file_idx, imp) in &file_impls {
        let file = files[file_idx].0;
        let owner_name = extract_impl_type_name(&imp.self_ty).unwrap_or_else(|| "impl".to_string());
        for impl_item in &imp.items {
            let ImplItem::Fn(method) = impl_item else {
                continue;
            };
            if has_cfg_test(&method.attrs) {
                continue;
            }
            let mname = method.sig.ident.to_string();
            check_rust_sibling_arm_cleanup_asymmetry(
                file,
                &owner_name,
                &mname,
                &method.block,
                report,
            );
            if method.sig.asyncness.is_some() {
                check_rust_phase2_unraced_await(
                    file,
                    &owner_name,
                    &mname,
                    &method.sig,
                    &method.block,
                    file_idx,
                    files,
                    &structs_by_name,
                    &has_drop_map,
                    report,
                );
            }
        }
    }

    // Pass 4C: Rust Synchronous Re-entrant State Tear Before Resource Arming (`sync_reentrant_arm_after_stop`)
    detect_rust_sync_reentrant_arm_after_stop(files, &file_impls, report);
}

#[allow(clippy::too_many_arguments)]
fn collect_prod_items<'a>(
    items: &'a [Item],
    structs: &mut BTreeMap<String, RustStructInfo>,
    enums: &mut BTreeMap<String, RustEnumInfo>,
    impls: &mut Vec<&'a ItemImpl>,
    free_fns: &mut Vec<&'a ItemFn>,
    has_small_int_consts: &mut bool,
    heuristic_audit: bool,
    file_models: &ActiveFileModels,
) {
    for item in items {
        match item {
            Item::Mod(m) => {
                if has_cfg_test(&m.attrs) {
                    continue;
                }
                if let Some((_, sub_items)) = &m.content {
                    collect_prod_items(
                        sub_items,
                        structs,
                        enums,
                        impls,
                        free_fns,
                        has_small_int_consts,
                        heuristic_audit,
                        file_models,
                    );
                }
            }
            Item::Const(c) => {
                if has_cfg_test(&c.attrs) {
                    continue;
                }
                let ty = compact_type(&c.ty);
                if matches!(ty.as_str(), "u8" | "u16") {
                    *has_small_int_consts = true;
                }
            }
            Item::Enum(e) => {
                if has_cfg_test(&e.attrs) {
                    continue;
                }
                enums.insert(
                    e.ident.to_string(),
                    RustEnumInfo {
                        line: e.ident.span().start().line,
                        variant_count: e.variants.len(),
                        is_serde_dto: has_serde_derive(&e.attrs),
                        is_error_enum: has_error_derive(&e.attrs),
                    },
                );
            }
            Item::Struct(s) => {
                if has_cfg_test(&s.attrs) {
                    continue;
                }
                if let Fields::Named(named) = &s.fields {
                    let mut fields = BTreeMap::new();
                    let mut all_fields = BTreeMap::new();
                    for f in &named.named {
                        if let Some(ident) = &f.ident {
                            let fname = ident.to_string();
                            let fty = compact_type(&f.ty);
                            let modeled_kind = file_models.classify_type(&fty);
                            let classified = classify_rust_type_with_audit(&fty, heuristic_audit);
                            let final_kind = match (modeled_kind, classified) {
                                (Some("handle"), None | Some("option")) => Some("handle"),
                                (_, k) => k,
                            };
                            if let Some(kind) = final_kind {
                                fields.insert(fname.clone(), (fty.clone(), kind));
                            }
                            all_fields.insert(fname, fty);
                        }
                    }
                    if !all_fields.is_empty() {
                        structs.insert(
                            s.ident.to_string(),
                            RustStructInfo {
                                line: s.ident.span().start().line,
                                suppressed_clippy_bools: has_clippy_excessive_bools(&s.attrs),
                                is_serde_dto: has_serde_derive(&s.attrs),
                                fields,
                                all_fields,
                            },
                        );
                    }
                }
            }
            Item::Impl(imp) => {
                if has_cfg_test(&imp.attrs) {
                    continue;
                }
                impls.push(imp);
            }
            Item::Fn(func) => {
                if has_cfg_test(&func.attrs) {
                    continue;
                }
                free_fns.push(func);
            }
            _ => {}
        }
    }
}

fn method_has_self_receiver(sig: &syn::Signature) -> bool {
    sig.inputs
        .first()
        .is_some_and(|arg| matches!(arg, FnArg::Receiver(_)))
}

fn method_is_by_value_self(sig: &syn::Signature) -> bool {
    matches!(
        sig.inputs.first(),
        Some(FnArg::Receiver(recv)) if recv.reference.is_none()
    )
}

fn return_type_is_result_of_self(sig: &syn::Signature, type_name: &str) -> bool {
    let ret = return_type_compact(&sig.output);
    ret.starts_with("Result<Self,")
        || ret.starts_with(&format!("Result<{type_name},"))
        || ret == "io::Result<Self>"
        || ret == format!("io::Result<{type_name}>")
}

fn is_rust_sink_return_sig(sig: &syn::Signature) -> bool {
    match &sig.output {
        ReturnType::Default => true,
        ReturnType::Type(_, ty) => {
            let compact = compact_type(ty);
            compact == "()"
                || compact == "Other" // tuple `()` parses as Type::Tuple -> "Other"
                || compact.starts_with("Result<Other,")
                || compact.starts_with("Result<(),")
                || compact.starts_with("io::Result<Other>")
                || compact.starts_with("io::Result<()>")
        }
    }
}

fn is_rust_fluent_builder_sig(sig: &syn::Signature, type_name: &str) -> bool {
    let Some(FnArg::Receiver(recv)) = sig.inputs.first() else {
        return false;
    };
    let ret = return_type_compact(&sig.output);
    let returns_self = ret == "Self"
        || ret == "&Self"
        || ret == "&mut Self"
        || ret == type_name
        || ret == format!("&{type_name}")
        || ret == format!("&mut {type_name}");
    if !returns_self {
        return false;
    }
    // Consuming `mut self -> Self` or chaining `&mut self -> &mut Self`
    (recv.reference.is_none() && recv.mutability.is_some())
        || (recv.reference.is_some() && recv.mutability.is_some())
}

fn return_type_compact(ret: &ReturnType) -> String {
    match ret {
        ReturnType::Default => "()".to_string(),
        ReturnType::Type(_, ty) => match &**ty {
            Type::Reference(r) => {
                if r.mutability.is_some() {
                    format!("&mut {}", compact_type(&r.elem))
                } else {
                    format!("&{}", compact_type(&r.elem))
                }
            }
            other => compact_type(other),
        },
    }
}

fn returns_other_user_type(ret_ty: &str, self_enum: &str) -> bool {
    let base = ret_ty
        .trim_start_matches('&')
        .trim_start_matches("mut ")
        .rsplit("::")
        .next()
        .unwrap_or("")
        .split('<')
        .next()
        .unwrap_or("");
    !base.is_empty()
        && base != "Self"
        && base != self_enum
        && base.chars().next().is_some_and(|c| c.is_ascii_uppercase())
        && !matches!(
            base,
            "Option" | "Result" | "String" | "Vec" | "Box" | "Cow" | "Ordering"
        )
}

fn block_is_pure_match_mapping(block: &Block) -> bool {
    block.stmts.len() == 1
        && matches!(
            block.stmts.first(),
            Some(Stmt::Expr(Expr::Match(_), None))
        )
}

/// Pure type-theoretic state-transition signature on enum `E`:
/// endomorphism `E -> E | Option<E> | Result<E, _>`, mutable transition `&mut self`,
/// or transition predicate `(self, E) -> bool`. Excludes error accessors & formatting helpers.
fn is_enum_endomorphic_transition_sig(sig: &syn::Signature, enum_name: &str) -> bool {
    let Some(FnArg::Receiver(recv)) = sig.inputs.first() else {
        return false;
    };
    if recv.mutability.is_some() {
        return true;
    }
    let ret = return_type_compact(&sig.output);
    if ret == "Self"
        || ret == enum_name
        || ret == "Option<Self>"
        || ret == format!("Option<{enum_name}>")
        || ret.starts_with("Result<Self,")
        || ret.starts_with(&format!("Result<{enum_name},"))
    {
        return true;
    }
    if ret == "bool" && sig.inputs.len() >= 2 {
        // Takes another `Self` / `enum_name` parameter (transition compatibility matrix `E × E -> bool`)
        let mut arg_types = BTreeSet::new();
        for arg in sig.inputs.iter().skip(1) {
            if let FnArg::Typed(pt) = arg {
                collect_type_idents(&pt.ty, &mut arg_types);
            }
        }
        return arg_types.contains("Self") || arg_types.contains(enum_name);
    }
    false
}

fn has_error_derive(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        if !a.path().is_ident("derive") {
            return false;
        }
        let s = tokens_compact(&a.meta);
        s.contains("Error")
    })
}

fn block_has_match_or_matches(block: &Block) -> bool {
    let mut found = false;
    struct MatchFinder<'a>(&'a mut bool);
    impl<'ast> Visit<'ast> for MatchFinder<'_> {
        fn visit_expr_match(&mut self, _: &'ast ExprMatch) {
            *self.0 = true;
        }
        fn visit_macro(&mut self, node: &'ast syn::Macro) {
            if node.path.is_ident("matches") {
                *self.0 = true;
            }
        }
    }
    MatchFinder(&mut found).visit_block(block);
    found
}

fn block_has_bit_shift(block: &Block) -> bool {
    let mut found = false;
    struct ShiftFinder<'a>(&'a mut bool);
    impl<'ast> Visit<'ast> for ShiftFinder<'_> {
        fn visit_expr_binary(&mut self, node: &'ast ExprBinary) {
            if matches!(node.op, BinOp::Shl(_) | BinOp::Shr(_)) {
                *self.0 = true;
            }
            visit::visit_expr_binary(self, node);
        }
    }
    ShiftFinder(&mut found).visit_block(block);
    found
}

fn is_collection_type(ty: &str) -> bool {
    is_collection_type_with_audit(ty, false)
}

fn is_collection_type_with_audit(ty: &str, audit: bool) -> bool {
    let std_col = ty.contains("HashMap")
        || ty.contains("FxHashMap")
        || ty.contains("BTreeMap")
        || ty.contains("DashMap")
        || ty.contains("ConcurrentHashMap")
        || ty.contains("HashSet")
        || ty.contains("BTreeSet")
        || ty.contains("VecDeque");
    if std_col || !audit {
        return std_col;
    }
    ty.contains("IndexMap")
        || ty.contains("IndexSet")
        || ty.contains("FuturesUnordered")
        || ty.contains("FuturesOrdered")
        || ty.contains("SlotMap")
        || ty.contains("Slab")
        || ty.contains("TimeCache")
        || ty.contains("LruCache")
        || ty.contains("SmallVec")
}

fn is_sync_waiter_type(ty: &str) -> bool {
    ty.contains("Notify")
        || ty.contains("Condvar")
        || ty.contains("Semaphore")
        || ty.contains("Barrier")
        || ty == "Thread"
        || ty.ends_with("::Thread")
}

fn has_sync_waiter_field(all_fields: &BTreeMap<String, String>) -> bool {
    all_fields.values().any(|ty| is_sync_waiter_type(ty))
}

/// Pure AST-type classifier (uses stdlib type constructors only — zero field-name inspection!).
/// When `audit` is true (`--audit`), also includes common ecosystem stateful collections.
fn classify_rust_type_with_audit(ty: &str, audit: bool) -> Option<&'static str> {
    if ty == "bool" {
        return Some("bool");
    }
    if ty.contains("AtomicBool") {
        return Some("atomic_bool");
    }
    if ty.contains("OnceLock") || ty.contains("OnceCell") {
        return Some("once_lock");
    }
    if is_collection_type_with_audit(ty, audit) {
        return Some("collection");
    }
    if let Some(opt_pos) = ty.find("Option<")
        && ty.ends_with('>')
    {
        let after = &ty[opt_pos + "Option<".len()..];
        let inner = after.split('>').next().unwrap_or("");
        if !matches!(
            inner,
            "String" | "u8" | "u16" | "u32" | "u64" | "usize" | "i32" | "i64" | "f64" | "bool"
        ) {
            return Some("option");
        }
    }
    if ty.contains("JoinHandle")
        || ty.contains("AbortHandle")
        || ty.contains("UdpSender")
        || ty.contains("Child")
        || ty.contains("Timer")
    {
        return Some("handle");
    }
    None
}

fn has_serde_derive(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        if !a.path().is_ident("derive") {
            return false;
        }
        let s = tokens_compact(&a.meta);
        s.contains("Serialize") || s.contains("Deserialize")
    })
}

fn has_cfg_test(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        if !a.path().is_ident("cfg") {
            return false;
        }
        let s = tokens_compact(&a.meta);
        s.contains("test") && !s.contains("not(test)")
    })
}

fn has_clippy_excessive_bools(attrs: &[Attribute]) -> bool {
    attrs
        .iter()
        .any(|a| tokens_compact(&a.meta).contains("struct_excessive_bools"))
}

fn tokens_compact<T: QuoteLikeDisplay>(val: &T) -> String {
    val.to_compact_string()
}

trait QuoteLikeDisplay {
    fn to_compact_string(&self) -> String;
}

impl QuoteLikeDisplay for syn::Meta {
    fn to_compact_string(&self) -> String {
        match self {
            syn::Meta::Path(p) => path_to_string(p),
            syn::Meta::List(ml) => format!("{}({})", path_to_string(&ml.path), ml.tokens),
            syn::Meta::NameValue(nv) => path_to_string(&nv.path),
        }
    }
}

fn path_to_string(p: &syn::Path) -> String {
    p.segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join("::")
}

fn compact_type(ty: &Type) -> String {
    match ty {
        Type::Path(tp) => {
            let mut segs = Vec::new();
            for s in &tp.path.segments {
                let mut part = s.ident.to_string();
                if let syn::PathArguments::AngleBracketed(ab) = &s.arguments {
                    let args: Vec<String> = ab
                        .args
                        .iter()
                        .filter_map(|a| match a {
                            syn::GenericArgument::Type(inner) => Some(compact_type(inner)),
                            _ => None,
                        })
                        .collect();
                    if !args.is_empty() {
                        part.push('<');
                        part.push_str(&args.join(", "));
                        part.push('>');
                    }
                }
                segs.push(part);
            }
            segs.join("::")
        }
        Type::Reference(r) => format!("&{}", compact_type(&r.elem)),
        Type::TraitObject(_) => "dyn".to_string(),
        _ => "Other".to_string(),
    }
}

fn extract_impl_type_name(ty: &Type) -> Option<String> {
    if let Type::Path(tp) = ty {
        tp.path.segments.last().map(|s| s.ident.to_string())
    } else {
        None
    }
}

fn collect_type_idents(ty: &Type, out: &mut BTreeSet<String>) {
    struct TypeCollector<'a>(&'a mut BTreeSet<String>);
    impl<'ast> Visit<'ast> for TypeCollector<'_> {
        fn visit_path(&mut self, node: &'ast syn::Path) {
            for seg in &node.segments {
                let s = seg.ident.to_string();
                if s.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                    self.0.insert(s);
                }
            }
            visit::visit_path(self, node);
        }
    }
    TypeCollector(out).visit_type(ty);
}

fn block_definitely_diverges(block: &Block) -> bool {
    let Some(last) = block.stmts.last() else {
        return false;
    };
    match last {
        Stmt::Expr(expr, _) => expr_definitely_diverges(expr),
        _ => false,
    }
}

fn expr_definitely_diverges(expr: &Expr) -> bool {
    match expr {
        Expr::Return(_) | Expr::Break(_) | Expr::Continue(_) => true,
        Expr::Block(b) => block_definitely_diverges(&b.block),
        Expr::If(eif) => {
            block_definitely_diverges(&eif.then_branch)
                && eif
                    .else_branch
                    .as_ref()
                    .is_some_and(|(_, e)| expr_definitely_diverges(e))
        }
        Expr::Match(em) => {
            !em.arms.is_empty() && em.arms.iter().all(|a| expr_definitely_diverges(&a.body))
        }
        Expr::Macro(m) => {
            m.mac.path.is_ident("panic")
                || m.mac.path.is_ident("unreachable")
                || m.mac.path.is_ident("todo")
        }
        _ => false,
    }
}

struct MethodCfgAnalysis<'a> {
    known_fields: &'a BTreeMap<String, &'static str>,
    all_struct_fields: &'a BTreeMap<String, String>,
    type_name: &'a str,
    wrapper_targets: &'a WrapperTargetsMap,
    reads: BTreeSet<String>,
    guards: BTreeSet<String>,
    populates: BTreeSet<String>,
    clears: BTreeSet<String>,
    whole_clears: BTreeSet<String>,
    bulk_clears: BTreeSet<String>,
    self_calls: BTreeSet<String>,
    /// Methods invoked on a local stack instance of `Self`/`TypeName` (e.g. inside `from_env() -> Result<Self>`).
    local_self_calls: BTreeSet<String>,
    local_self_vars: BTreeSet<String>,
    called_free_fns: BTreeSet<String>,
    await_points: usize,
    early_exits: usize,

    // 1-hop local alias map (`let x = self.f;` -> `x => f`)
    local_aliases: BTreeMap<String, String>,
    // Local var bound to an element removed from a collection field (`let v = self.col.remove(...)`)
    removed_col_vars: BTreeMap<String, String>,
    effectful_removed_fields: BTreeSet<String>,

    // Wrapper-Inner tracking (`let mut g = self.inner.lock(); g.flag = true;`)
    wrapper_guard_aliases: BTreeMap<String, String>,
    inner_local_aliases: BTreeMap<String, (StructKey, String)>,
    inner_removed_col_vars: BTreeMap<String, (StructKey, String)>,
    inner_reads: BTreeMap<StructKey, BTreeSet<String>>,
    inner_guards: BTreeMap<StructKey, BTreeSet<String>>,
    inner_populates: BTreeMap<StructKey, BTreeSet<String>>,
    inner_clears: BTreeMap<StructKey, BTreeSet<String>>,
    inner_whole_clears: BTreeMap<StructKey, BTreeSet<String>>,
    inner_bulk_clears: BTreeMap<StructKey, BTreeSet<String>>,
    inner_effectful_removed: BTreeMap<StructKey, BTreeSet<String>>,
    wrapper_method_calls: BTreeMap<StructKey, BTreeSet<String>>,

    // Atomic encoding / bit-packing / mutated explicit-FSM field signals
    has_atomic_cas: bool,
    has_atomic_non_monotonic: bool,
    has_bit_shift: bool,
    non_monotonic_atomic_fields: BTreeSet<String>,
    mutated_non_std_fields: BTreeSet<String>,

    // Path-sensitive intra-procedural CFG tracking
    cf_fp_refinement: bool,
    file_models: &'a ActiveFileModels,
    saved_field_snapshots: BTreeMap<String, String>,
    in_guard: bool,
    in_lazy_option_guard: Option<String>,
    in_error_branch: bool,
    lazy_init_option_fields: BTreeSet<String>,
    non_lazy_mutated_fields: BTreeSet<String>,
    error_cleared_fields: BTreeSet<String>,
    pending_tear_candidates: Vec<(String, usize, bool)>,
    currently_mutated: BTreeSet<String>,
    mutated_before_await: BTreeSet<String>,
    early_return_torn_fields: BTreeSet<String>,
    first_tear_line: Option<usize>,
    await_cancel_torn_fields: BTreeSet<String>,
    first_await_hazard_line: Option<usize>,

    // Acquired local before `.await`, stored/inserted into `self` after `.await`
    acquired_before_await: BTreeSet<String>,
    async_unhanded_resources: BTreeSet<String>,
    seen_await: bool,

    // Receiver-based Future::poll error-branch vs unguarded `?` tracking
    error_handled_receivers: BTreeSet<String>,
    unguarded_receiver_tries: Vec<(String, usize, String)>,
}

impl<'a> MethodCfgAnalysis<'a> {
    fn new(
        known_fields: &'a BTreeMap<String, &'static str>,
        all_struct_fields: &'a BTreeMap<String, String>,
        type_name: &'a str,
        wrapper_targets: &'a WrapperTargetsMap,
        cf_fp_refinement: bool,
        file_models: &'a ActiveFileModels,
    ) -> Self {
        Self {
            known_fields,
            all_struct_fields,
            type_name,
            wrapper_targets,
            file_models,
            reads: BTreeSet::new(),
            guards: BTreeSet::new(),
            populates: BTreeSet::new(),
            clears: BTreeSet::new(),
            whole_clears: BTreeSet::new(),
            bulk_clears: BTreeSet::new(),
            self_calls: BTreeSet::new(),
            local_self_calls: BTreeSet::new(),
            local_self_vars: BTreeSet::new(),
            called_free_fns: BTreeSet::new(),
            await_points: 0,
            early_exits: 0,
            local_aliases: BTreeMap::new(),
            removed_col_vars: BTreeMap::new(),
            effectful_removed_fields: BTreeSet::new(),
            wrapper_guard_aliases: BTreeMap::new(),
            inner_local_aliases: BTreeMap::new(),
            inner_removed_col_vars: BTreeMap::new(),
            inner_reads: BTreeMap::new(),
            inner_guards: BTreeMap::new(),
            inner_populates: BTreeMap::new(),
            inner_clears: BTreeMap::new(),
            inner_whole_clears: BTreeMap::new(),
            inner_bulk_clears: BTreeMap::new(),
            inner_effectful_removed: BTreeMap::new(),
            wrapper_method_calls: BTreeMap::new(),
            has_atomic_cas: false,
            has_atomic_non_monotonic: false,
            has_bit_shift: false,
            non_monotonic_atomic_fields: BTreeSet::new(),
            mutated_non_std_fields: BTreeSet::new(),
            cf_fp_refinement,
            saved_field_snapshots: BTreeMap::new(),
            in_guard: false,
            in_lazy_option_guard: None,
            in_error_branch: false,
            lazy_init_option_fields: BTreeSet::new(),
            non_lazy_mutated_fields: BTreeSet::new(),
            error_cleared_fields: BTreeSet::new(),
            pending_tear_candidates: Vec::new(),
            currently_mutated: BTreeSet::new(),
            mutated_before_await: BTreeSet::new(),
            early_return_torn_fields: BTreeSet::new(),
            first_tear_line: None,
            await_cancel_torn_fields: BTreeSet::new(),
            first_await_hazard_line: None,
            acquired_before_await: BTreeSet::new(),
            async_unhanded_resources: BTreeSet::new(),
            seen_await: false,
            error_handled_receivers: BTreeSet::new(),
            unguarded_receiver_tries: Vec::new(),
        }
    }

    fn finalize_early_return_tears(&mut self) {
        for (field, line, inside_lazy) in &self.pending_tear_candidates {
            // Pure data-flow Lazy-Init Cache filter:
            // If an `Option` field was ONLY lazily initialized inside `is_none()` / `if let Some` `else` /
            // `get_or_insert*`, AND the method explicitly resets `self.<f> = None` on error branches,
            // downstream validation `?` after lazy-init succeeds is NOT state tear.
            let is_clean_lazy_cache = !*inside_lazy
                && self.lazy_init_option_fields.contains(field)
                && !self.non_lazy_mutated_fields.contains(field)
                && self.error_cleared_fields.contains(field);
            if !is_clean_lazy_cache {
                self.early_return_torn_fields.insert(field.clone());
                if self.first_tear_line.is_none() {
                    self.first_tear_line = Some(*line);
                }
            }
        }
    }

    fn analyze_block(&mut self, block: &Block) {
        for stmt in &block.stmts {
            self.analyze_stmt(stmt);
        }
    }

    fn analyze_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Local(local) => {
                if let Some(init) = &local.init {
                    if let Some(var_name) = extract_pat_ident(&local.pat) {
                        if let Some(field) = extract_self_field(&init.expr)
                            && !self.currently_mutated.contains(&field)
                        {
                            self.saved_field_snapshots
                                .insert(var_name.clone(), field.clone());
                        } else if let Some((wfield, _, ifield)) =
                            self.extract_wrapper_inner_field(&init.expr)
                        {
                            let q = format!("{wfield}.{ifield}");
                            if !self.currently_mutated.contains(&q) {
                                self.saved_field_snapshots.insert(var_name.clone(), q);
                            }
                        }
                        if let Some(field) = extract_self_field_or_load(&init.expr) {
                            self.local_aliases.insert(var_name.clone(), field);
                        }
                        if let Some(wfield) = self.extract_wrapper_base(&init.expr) {
                            self.wrapper_guard_aliases.insert(var_name.clone(), wfield);
                        } else if let Some((_, tkey, ifield)) =
                            self.extract_wrapper_inner_field_or_load(&init.expr)
                        {
                            self.inner_local_aliases
                                .insert(var_name.clone(), (tkey, ifield));
                        }
                        if expr_constructs_type(&init.expr, self.type_name) {
                            self.local_self_vars.insert(var_name.clone());
                        }
                        if let Some(col) = extract_self_col_remove_call(&init.expr)
                            && self.known_fields.get(&col) == Some(&"collection")
                        {
                            self.removed_col_vars.insert(var_name.clone(), col);
                        } else if let Some((tkey, col)) =
                            self.extract_wrapper_col_remove_call(&init.expr)
                        {
                            self.inner_removed_col_vars
                                .insert(var_name.clone(), (tkey, col));
                        }
                        if !self.seen_await && expr_calls_constructor_or_fn(&init.expr) {
                            self.acquired_before_await.insert(var_name);
                        }
                    } else if let Some(var_name) = extract_some_pat_ident(&local.pat) {
                        if let Some(col) = extract_self_col_remove_call(&init.expr)
                            && self.known_fields.get(&col) == Some(&"collection")
                        {
                            self.removed_col_vars.insert(var_name, col);
                        } else if let Some((tkey, col)) =
                            self.extract_wrapper_col_remove_call(&init.expr)
                        {
                            self.inner_removed_col_vars.insert(var_name, (tkey, col));
                        }
                    }
                    self.analyze_expr(&init.expr);
                    if let Some((_, diverge)) = &init.diverge {
                        self.analyze_expr(diverge);
                    }
                }
            }
            Stmt::Expr(expr, _) => {
                self.analyze_expr(expr);
            }
            _ => {}
        }
    }

    fn analyze_expr(&mut self, expr: &Expr) {
        let mut v = StmtOrderVisitor { cfg: self };
        v.visit_expr(expr);
    }

    fn record_populate(&mut self, field: &str) {
        if let Some(kind) = self.known_fields.get(field) {
            self.populates.insert(field.to_string());
            self.currently_mutated.insert(field.to_string());
            if *kind == "option" && self.in_lazy_option_guard.as_deref() == Some(field) {
                self.lazy_init_option_fields.insert(field.to_string());
            } else {
                self.non_lazy_mutated_fields.insert(field.to_string());
            }
        }
    }

    fn record_clear(
        &mut self,
        field: &str,
        line: usize,
        is_whole_release: bool,
        is_bulk_release: bool,
    ) {
        if self.known_fields.contains_key(field) {
            self.clears.insert(field.to_string());
            if is_whole_release {
                self.whole_clears.insert(field.to_string());
            }
            if is_bulk_release {
                self.bulk_clears.insert(field.to_string());
            }
            if self.in_error_branch {
                self.error_cleared_fields.insert(field.to_string());
            }
            self.currently_mutated.remove(field);
            if self.mutated_before_await.contains(field) {
                self.await_cancel_torn_fields.insert(field.to_string());
                if self.first_await_hazard_line.is_none() {
                    self.first_await_hazard_line = Some(line);
                }
            }
        }
    }

    fn record_read(&mut self, field: &str) {
        if self.known_fields.contains_key(field) {
            self.reads.insert(field.to_string());
            if self.in_guard {
                self.guards.insert(field.to_string());
            }
        }
    }

    fn extract_wrapper_base(&self, expr: &Expr) -> Option<String> {
        if self.wrapper_targets.is_empty() {
            return None;
        }
        match expr {
            Expr::Field(ef) => {
                if let syn::Member::Named(ident) = &ef.member
                    && is_self_expr(&ef.base)
                {
                    let name = ident.to_string();
                    if self.wrapper_targets.contains_key(&name) {
                        return Some(name);
                    }
                }
                None
            }
            Expr::Path(p) => {
                let id = p.path.get_ident()?.to_string();
                self.wrapper_guard_aliases.get(&id).cloned()
            }
            Expr::MethodCall(mc) => {
                let m = mc.method.to_string();
                if matches!(
                    m.as_str(),
                    "lock"
                        | "read"
                        | "write"
                        | "try_lock"
                        | "unwrap"
                        | "expect"
                        | "as_mut"
                        | "as_ref"
                        | "borrow"
                        | "borrow_mut"
                        | "deref"
                        | "deref_mut"
                        | "clone"
                ) {
                    self.extract_wrapper_base(&mc.receiver)
                } else {
                    None
                }
            }
            Expr::Await(aw) => self.extract_wrapper_base(&aw.base),
            Expr::Try(tr) => self.extract_wrapper_base(&tr.expr),
            Expr::Reference(r) => self.extract_wrapper_base(&r.expr),
            Expr::Unary(u) => self.extract_wrapper_base(&u.expr),
            Expr::Paren(p) => self.extract_wrapper_base(&p.expr),
            _ => None,
        }
    }

    fn extract_wrapper_inner_field(&self, expr: &Expr) -> Option<(String, StructKey, String)> {
        if self.wrapper_targets.is_empty() {
            return None;
        }
        let Expr::Field(ef) = expr else {
            return None;
        };
        let syn::Member::Named(ident) = &ef.member else {
            return None;
        };
        let wrapper_field = self.extract_wrapper_base(&ef.base)?;
        let (tkey, target_known) = self.wrapper_targets.get(&wrapper_field)?;
        let ifield = ident.to_string();
        if target_known.contains_key(&ifield) {
            Some((wrapper_field, tkey.clone(), ifield))
        } else {
            None
        }
    }

    fn extract_wrapper_inner_field_through_lock(
        &self,
        expr: &Expr,
    ) -> Option<(String, StructKey, String)> {
        if let Some(found) = self.extract_wrapper_inner_field(expr) {
            return Some(found);
        }
        match expr {
            Expr::MethodCall(mc)
                if matches!(
                    mc.method.to_string().as_str(),
                    "lock" | "read" | "write" | "unwrap" | "expect" | "as_mut" | "borrow_mut"
                ) =>
            {
                self.extract_wrapper_inner_field_through_lock(&mc.receiver)
            }
            Expr::Await(aw) => self.extract_wrapper_inner_field_through_lock(&aw.base),
            Expr::Try(tr) => self.extract_wrapper_inner_field_through_lock(&tr.expr),
            Expr::Paren(p) => self.extract_wrapper_inner_field_through_lock(&p.expr),
            _ => None,
        }
    }

    fn extract_wrapper_inner_field_or_load(
        &self,
        expr: &Expr,
    ) -> Option<(String, StructKey, String)> {
        if let Some(found) = self.extract_wrapper_inner_field(expr) {
            return Some(found);
        }
        if let Expr::MethodCall(mc) = expr
            && matches!(
                mc.method.to_string().as_str(),
                "load" | "is_some" | "is_none" | "is_empty" | "len" | "contains_key" | "contains"
            )
        {
            return self.extract_wrapper_inner_field_through_lock(&mc.receiver);
        }
        None
    }

    fn extract_wrapper_col_remove_call(&self, expr: &Expr) -> Option<(StructKey, String)> {
        match expr {
            Expr::MethodCall(mc)
                if matches!(mc.method.to_string().as_str(), "remove" | "remove_entry") =>
            {
                let (wfield, tkey, ifield) =
                    self.extract_wrapper_inner_field_through_lock(&mc.receiver)?;
                if self
                    .wrapper_targets
                    .get(&wfield)
                    .and_then(|(_, known)| known.get(&ifield))
                    == Some(&"collection")
                {
                    Some((tkey, ifield))
                } else {
                    None
                }
            }
            Expr::Paren(p) => self.extract_wrapper_col_remove_call(&p.expr),
            Expr::Try(tr) => self.extract_wrapper_col_remove_call(&tr.expr),
            _ => None,
        }
    }

    fn record_inner_populate(&mut self, wfield: &str, tkey: StructKey, ifield: &str) {
        let qualified = format!("{wfield}.{ifield}");
        self.inner_populates
            .entry(tkey)
            .or_default()
            .insert(ifield.to_string());
        self.currently_mutated.insert(qualified.clone());
        let is_opt = self
            .wrapper_targets
            .get(wfield)
            .and_then(|(_, known)| known.get(ifield))
            == Some(&"option");
        if is_opt && self.in_lazy_option_guard.as_deref() == Some(qualified.as_str()) {
            self.lazy_init_option_fields.insert(qualified);
        } else {
            self.non_lazy_mutated_fields.insert(qualified);
        }
    }

    fn record_inner_clear(
        &mut self,
        wfield: &str,
        tkey: StructKey,
        ifield: &str,
        line: usize,
        is_whole_release: bool,
        is_bulk_release: bool,
    ) {
        let qualified = format!("{wfield}.{ifield}");
        self.inner_clears
            .entry(tkey.clone())
            .or_default()
            .insert(ifield.to_string());
        if is_whole_release {
            self.inner_whole_clears
                .entry(tkey.clone())
                .or_default()
                .insert(ifield.to_string());
        }
        if is_bulk_release {
            self.inner_bulk_clears
                .entry(tkey)
                .or_default()
                .insert(ifield.to_string());
        }
        if self.in_error_branch {
            self.error_cleared_fields.insert(qualified.clone());
        }
        self.currently_mutated.remove(&qualified);
        if self.mutated_before_await.contains(&qualified) {
            self.await_cancel_torn_fields.insert(qualified);
            if self.first_await_hazard_line.is_none() {
                self.first_await_hazard_line = Some(line);
            }
        }
    }

    fn record_inner_read(&mut self, tkey: StructKey, ifield: &str) {
        self.inner_reads
            .entry(tkey.clone())
            .or_default()
            .insert(ifield.to_string());
        if self.in_guard {
            self.inner_guards
                .entry(tkey)
                .or_default()
                .insert(ifield.to_string());
        }
    }

    fn on_await_point(&mut self, line: usize) {
        self.await_points += 1;
        self.seen_await = true;
        if !self.currently_mutated.is_empty() {
            for f in &self.currently_mutated {
                self.mutated_before_await.insert(f.clone());
            }
            if self.first_await_hazard_line.is_none() {
                self.first_await_hazard_line = Some(line);
            }
        }
    }

    fn on_try_expr(&mut self, try_expr: &ExprTry) {
        self.early_exits += 1;
        let line = try_expr.question_token.span().start().line;
        let guarded_by_err_handler = expr_has_err_cleanup_chain(&try_expr.expr);

        if !guarded_by_err_handler && !self.currently_mutated.is_empty() {
            for f in &self.currently_mutated {
                let inside_lazy = self.in_lazy_option_guard.as_deref() == Some(f.as_str());
                self.pending_tear_candidates
                    .push((f.clone(), line, inside_lazy));
            }
        }

        if !guarded_by_err_handler
            && let Expr::MethodCall(mc) = &*try_expr.expr
            && let Some(recv) = extract_root_ident(&mc.receiver)
        {
            self.unguarded_receiver_tries
                .push((recv, line, mc.method.to_string()));
        }
    }
}

struct StmtOrderVisitor<'a, 'b> {
    cfg: &'a mut MethodCfgAnalysis<'b>,
}

impl<'ast> Visit<'ast> for StmtOrderVisitor<'_, '_> {
    fn visit_block(&mut self, node: &'ast Block) {
        self.cfg.analyze_block(node);
    }

    fn visit_expr_if(&mut self, node: &'ast ExprIf) {
        let before_cond = self.cfg.currently_mutated.clone();
        // Analyze condition in guard context
        let prev_guard = self.cfg.in_guard;
        self.cfg.in_guard = true;
        self.visit_expr(&node.cond);
        self.cfg.in_guard = prev_guard;

        // Track `if let Some(v) = self.<col>.remove(...)` or `guard.<col>.remove(...)` for effectful collection release
        let mut bound_removed_var: Option<String> = None;
        let mut bound_inner_removed_var: Option<String> = None;
        if let Expr::Let(el) = &*node.cond
            && let Some(var) = extract_some_pat_ident(&el.pat)
        {
            if let Some(col) = extract_self_col_remove_call(&el.expr)
                && self.cfg.known_fields.get(&col) == Some(&"collection")
            {
                self.cfg.removed_col_vars.insert(var.clone(), col);
                bound_removed_var = Some(var);
            } else if let Some((tkey, col)) = self.cfg.extract_wrapper_col_remove_call(&el.expr) {
                self.cfg.inner_removed_col_vars.insert(var.clone(), (tkey, col));
                bound_inner_removed_var = Some(var);
            }
        }

        // Detect lazy-init Option guards (`if self.f.is_none() { ... }` or `if let Some(_) = self.f... { } else { ... }`)
        let is_none_field = extract_is_none_self_field(&node.cond)
            .filter(|f| self.cfg.known_fields.get(f) == Some(&"option"));
        let if_let_some_field = extract_if_let_some_self_field(&node.cond)
            .filter(|f| self.cfg.known_fields.get(f) == Some(&"option"));
        let is_err_cond = cond_looks_like_err_check(&node.cond);

        // Track if an error-checking `if` branch handles a receiver and returns early
        if is_err_cond && block_definitely_diverges(&node.then_branch) {
            for recv in collect_mutated_receivers_in_block(&node.then_branch) {
                self.cfg.error_handled_receivers.insert(recv);
            }
        }

        // Path-sensitive CFG join across then / else branches
        let before = self.cfg.currently_mutated.clone();
        // Negated boolean-return mutation guard (`if !self.set.insert(x)`):
        // entering `then_branch` means `insert` returned `false` (did NOT insert).
        if let Some(failed_f) = extract_negated_bool_insert_self_field(&node.cond)
            && !before_cond.contains(&failed_f)
        {
            self.cfg.currently_mutated.remove(&failed_f);
        }
        let prev_lazy = self.cfg.in_lazy_option_guard.clone();
        let prev_err = self.cfg.in_error_branch;
        if let Some(f) = is_none_field {
            self.cfg.in_lazy_option_guard = Some(f);
        }
        if is_err_cond {
            self.cfg.in_error_branch = true;
        }
        self.cfg.analyze_block(&node.then_branch);
        self.cfg.in_lazy_option_guard = prev_lazy.clone();
        self.cfg.in_error_branch = prev_err;
        if let Some(var) = bound_removed_var {
            self.cfg.removed_col_vars.remove(&var);
        }
        if let Some(var) = bound_inner_removed_var {
            self.cfg.inner_removed_col_vars.remove(&var);
        }
        let then_after = self.cfg.currently_mutated.clone();
        let then_diverges = block_definitely_diverges(&node.then_branch);

        let (else_after, else_diverges) = if let Some((_, else_expr)) = &node.else_branch {
            self.cfg.currently_mutated = before.clone();
            if let Some(f) = if_let_some_field {
                self.cfg.in_lazy_option_guard = Some(f);
            }
            self.visit_expr(else_expr);
            self.cfg.in_lazy_option_guard = prev_lazy;
            (
                self.cfg.currently_mutated.clone(),
                expr_definitely_diverges(else_expr),
            )
        } else {
            (before, false)
        };

        self.cfg.currently_mutated = match (then_diverges, else_diverges) {
            (true, true) => BTreeSet::new(),
            (true, false) => else_after,
            (false, true) => then_after,
            (false, false) => then_after.union(&else_after).cloned().collect(),
        };
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        let prev_guard = self.cfg.in_guard;
        self.cfg.in_guard = true;
        self.visit_expr(&node.cond);
        self.cfg.in_guard = prev_guard;
        self.cfg.analyze_block(&node.body);
    }

    fn visit_expr_match(&mut self, node: &'ast ExprMatch) {
        let prev_guard = self.cfg.in_guard;
        self.cfg.in_guard = true;
        self.visit_expr(&node.expr);
        self.cfg.in_guard = prev_guard;

        let match_removed_col = extract_self_col_remove_call(&node.expr)
            .filter(|c| self.cfg.known_fields.get(c) == Some(&"collection"));

        let before = self.cfg.currently_mutated.clone();
        let mut joined: Option<BTreeSet<String>> = None;

        for arm in &node.arms {
            self.cfg.currently_mutated = before.clone();
            if let Some((_, guard)) = &arm.guard {
                let pg = self.cfg.in_guard;
                self.cfg.in_guard = true;
                self.visit_expr(guard);
                self.cfg.in_guard = pg;
            }
            let arm_is_err = pat_is_err(&arm.pat);
            if arm_is_err && expr_definitely_diverges(&arm.body) {
                for recv in collect_mutated_receivers_in_expr(&arm.body) {
                    self.cfg.error_handled_receivers.insert(recv);
                }
            }
            let mut bound_var: Option<String> = None;
            if let Some(col) = &match_removed_col
                && let Some(var) = extract_some_pat_ident(&arm.pat)
            {
                self.cfg.removed_col_vars.insert(var.clone(), col.clone());
                bound_var = Some(var);
            }
            let prev_err = self.cfg.in_error_branch;
            if arm_is_err {
                self.cfg.in_error_branch = true;
            }
            self.visit_expr(&arm.body);
            self.cfg.in_error_branch = prev_err;
            if let Some(var) = bound_var {
                self.cfg.removed_col_vars.remove(&var);
            }
            if !expr_definitely_diverges(&arm.body) {
                let arm_after = self.cfg.currently_mutated.clone();
                joined = Some(match joined {
                    None => arm_after,
                    Some(prev) => prev.union(&arm_after).cloned().collect(),
                });
            }
        }
        self.cfg.currently_mutated = joined.unwrap_or_default();
    }

    fn visit_expr_binary(&mut self, node: &'ast ExprBinary) {
        if matches!(node.op, BinOp::Shl(_) | BinOp::Shr(_)) {
            self.cfg.has_bit_shift = true;
        }
        let is_cmp_or_logic = matches!(
            node.op,
            BinOp::And(_)
                | BinOp::Or(_)
                | BinOp::Eq(_)
                | BinOp::Ne(_)
                | BinOp::Lt(_)
                | BinOp::Le(_)
                | BinOp::Gt(_)
                | BinOp::Ge(_)
        );
        let prev = self.cfg.in_guard;
        if is_cmp_or_logic {
            self.cfg.in_guard = true;
        }
        self.visit_expr(&node.left);
        self.visit_expr(&node.right);
        self.cfg.in_guard = prev;
    }

    fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
        let mut callee_name = String::new();
        let mut is_mem_path = false;
        if let Expr::Path(p) = &*node.func
            && let Some(seg) = p.path.segments.last()
        {
            callee_name = seg.ident.to_string();
            self.cfg.called_free_fns.insert(callee_name.clone());
            is_mem_path = p.path.segments.len() >= 2
                && p.path.segments[p.path.segments.len() - 2].ident == "mem";
        }
        // Standard Rust `std::mem::take(&mut self.f)` / `std::mem::replace(&mut self.f, val)`
        if is_mem_path && matches!(callee_name.as_str(), "take" | "replace") {
            let line = node.paren_token.span.open().start().line;
            if let Some(arg0) = node.args.first()
                && let Some(target_expr) = unwrap_mut_ref(arg0)
            {
                let is_clear = callee_name == "take"
                    || node.args.get(1).is_some_and(expr_is_clear_value);
                if let Some(field) = extract_self_field(target_expr) {
                    if is_clear {
                        self.cfg.record_clear(&field, line, true, true);
                    } else {
                        self.cfg.record_populate(&field);
                    }
                    for a in node.args.iter().skip(1) {
                        self.visit_expr(a);
                    }
                    return;
                } else if let Some((wfield, tkey, ifield)) =
                    self.cfg.extract_wrapper_inner_field(target_expr)
                {
                    if is_clear {
                        self.cfg
                            .record_inner_clear(&wfield, tkey, &ifield, line, true, true);
                    } else {
                        self.cfg.record_inner_populate(&wfield, tkey, &ifield);
                    }
                    for a in node.args.iter().skip(1) {
                        self.visit_expr(a);
                    }
                    return;
                }
            }
        }
        // Detect effectful calls consuming a removed collection element (e.g. `close_backing(v)` / `libc::close(fd)`).
        // Ignore tuple-struct / enum variant constructors (uppercase initial) and pure value conversions.
        let is_constructor_or_pure = callee_name
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase())
            || matches!(
                callee_name.as_str(),
                "new" | "from" | "into" | "try_from" | "try_into"
            );
        if !is_constructor_or_pure {
            for arg in &node.args {
                if let Some(col) = extract_self_col_remove_call(arg)
                    && self.cfg.known_fields.get(&col) == Some(&"collection")
                {
                    self.cfg.effectful_removed_fields.insert(col);
                } else if let Some((tkey, col)) = self.cfg.extract_wrapper_col_remove_call(arg) {
                    self.cfg
                        .inner_effectful_removed
                        .entry(tkey)
                        .or_default()
                        .insert(col);
                }
                for ident in collect_expr_idents(arg) {
                    if let Some(col) = self.cfg.removed_col_vars.get(&ident).cloned() {
                        self.cfg.effectful_removed_fields.insert(col);
                    }
                    if let Some((tkey, col)) = self.cfg.inner_removed_col_vars.get(&ident).cloned()
                    {
                        self.cfg
                            .inner_effectful_removed
                            .entry(tkey)
                            .or_default()
                            .insert(col);
                    }
                }
            }
        }
        visit::visit_expr_call(self, node);
    }

    fn visit_expr_assign(&mut self, node: &'ast ExprAssign) {
        self.visit_expr(&node.right);

        if let Expr::Path(p) = &*node.left
            && let Some(lhs_ident) = p.path.get_ident()
        {
            self.cfg.saved_field_snapshots.remove(&lhs_ident.to_string());
        }

        let rhs_snapshot_ident = if let Expr::Path(p) = &*node.right {
            p.path.get_ident().map(ToString::to_string)
        } else {
            None
        };

        if let Some(field) = extract_self_field(&node.left) {
            if !self.cfg.known_fields.contains_key(&field)
                && let Some(ty) = self.cfg.all_struct_fields.get(&field)
                && !is_primitive_or_std_non_enum(ty)
            {
                self.cfg.mutated_non_std_fields.insert(field.clone());
            }
            if self.cfg.seen_await {
                for ident in collect_expr_idents(&node.right) {
                    if self.cfg.acquired_before_await.contains(&ident)
                        && self.cfg.known_fields.get(&field).is_some_and(|k| {
                            matches!(*k, "option" | "handle" | "collection")
                        })
                    {
                        self.cfg.async_unhanded_resources.insert(ident);
                        if self.cfg.first_await_hazard_line.is_none() {
                            self.cfg.first_await_hazard_line =
                                Some(node.left.span().start().line);
                        }
                    }
                }
            }
            let is_snapshot_restore = self.cfg.cf_fp_refinement
                && rhs_snapshot_ident.as_deref().is_some_and(|id| {
                    self.cfg
                        .saved_field_snapshots
                        .get(id)
                        .is_some_and(|saved| saved == &field)
                });
            if is_snapshot_restore {
                self.cfg.currently_mutated.remove(&field);
            } else if expr_is_clear_value(&node.right) {
                self.cfg
                    .record_clear(&field, node.left.span().start().line, true, false);
            } else {
                self.cfg.record_populate(&field);
            }
        } else if let Some((wfield, tkey, ifield)) =
            self.cfg.extract_wrapper_inner_field(&node.left)
        {
            let qualified = format!("{wfield}.{ifield}");
            let is_snapshot_restore = self.cfg.cf_fp_refinement
                && rhs_snapshot_ident.as_deref().is_some_and(|id| {
                    self.cfg
                        .saved_field_snapshots
                        .get(id)
                        .is_some_and(|saved| saved == &qualified)
                });
            if is_snapshot_restore {
                self.cfg.currently_mutated.remove(&qualified);
            } else if expr_is_clear_value(&node.right) {
                self.cfg.record_inner_clear(
                    &wfield,
                    tkey,
                    &ifield,
                    node.left.span().start().line,
                    true,
                    false,
                );
            } else {
                self.cfg.record_inner_populate(&wfield, tkey, &ifield);
            }
        } else {
            self.visit_expr(&node.left);
        }
    }

    fn visit_expr_method_call(&mut self, node: &'ast ExprMethodCall) {
        let mname = node.method.to_string();
        let line = node.method.span().start().line;

        if is_self_expr(&node.receiver) {
            self.cfg.self_calls.insert(mname.clone());
        } else if let Some(recv_id) = extract_root_ident(&node.receiver) {
            if self.cfg.local_self_vars.contains(&recv_id) {
                self.cfg.local_self_calls.insert(mname.clone());
            }
            // Removed collection element receiving an effectful method call (`v.close()`, `v.abort()`, `v.kill()`, ...)
            if let Some(col) = self.cfg.removed_col_vars.get(&recv_id).cloned()
                && !is_non_release_method(&mname)
            {
                self.cfg.effectful_removed_fields.insert(col);
            }
            if let Some((tkey, col)) = self.cfg.inner_removed_col_vars.get(&recv_id).cloned()
                && !is_non_release_method(&mname)
            {
                self.cfg
                    .inner_effectful_removed
                    .entry(tkey)
                    .or_default()
                    .insert(col);
            }
        }
        // Track 1-hop wrapper method delegation (`self.inner.lock().clear_all()`, `guard.reset()`)
        if let Some(wfield) = self.cfg.extract_wrapper_base(&node.receiver)
            && !matches!(
                mname.as_str(),
                "lock"
                    | "read"
                    | "write"
                    | "try_lock"
                    | "unwrap"
                    | "expect"
                    | "as_mut"
                    | "as_ref"
                    | "borrow"
                    | "borrow_mut"
                    | "deref"
                    | "deref_mut"
                    | "clone"
            )
            && let Some((tkey, _)) = self.cfg.wrapper_targets.get(&wfield)
        {
            self.cfg
                .wrapper_method_calls
                .entry(tkey.clone())
                .or_default()
                .insert(mname.clone());
        }
        // Removed collection element passed as argument to a method call (`self.close_backing(v)`)
        if !matches!(
            mname.as_str(),
            "push"
                | "push_back"
                | "push_front"
                | "insert"
                | "extend"
                | "send"
                | "try_send"
                | "unbounded_send"
                | "start_send"
                | "from"
                | "into"
        ) {
            for arg in &node.args {
                for ident in collect_expr_idents(arg) {
                    if let Some(col) = self.cfg.removed_col_vars.get(&ident).cloned() {
                        self.cfg.effectful_removed_fields.insert(col);
                    }
                    if let Some((tkey, col)) =
                        self.cfg.inner_removed_col_vars.get(&ident).cloned()
                    {
                        self.cfg
                            .inner_effectful_removed
                            .entry(tkey)
                            .or_default()
                            .insert(col);
                    }
                }
            }
        }

        if matches!(
            mname.as_str(),
            "compare_exchange" | "compare_exchange_weak" | "fetch_update"
        ) {
            self.cfg.has_atomic_cas = true;
            if let Some(f) = extract_self_field_through_lock(&node.receiver) {
                self.cfg.non_monotonic_atomic_fields.insert(f);
            }
        }
        // Only non-monotonic operations (`fetch_sub`, `swap`, `compare_exchange`) qualify;
        // pure `fetch_add`-only unguarded telemetry counters are excluded by monotonicity!
        if matches!(mname.as_str(), "fetch_sub" | "swap") {
            self.cfg.has_atomic_non_monotonic = true;
            if let Some(f) = extract_self_field_through_lock(&node.receiver) {
                self.cfg.non_monotonic_atomic_fields.insert(f);
            }
        }

        // Pure structural check: local resource acquired before `.await` then inserted into a `self` collection/option after `.await`
        if self.cfg.seen_await
            && let Some(field) = extract_self_field_through_lock(&node.receiver)
            && matches!(
                mname.as_str(),
                "insert" | "replace" | "push" | "push_back" | "set"
            )
            && self.cfg.known_fields.get(&field).is_some_and(|k| {
                matches!(*k, "collection" | "option" | "handle")
            })
        {
            for arg in &node.args {
                for ident in collect_expr_idents(arg) {
                    if self.cfg.acquired_before_await.contains(&ident) {
                        self.cfg.async_unhanded_resources.insert(ident);
                        if self.cfg.first_await_hazard_line.is_none() {
                            self.cfg.first_await_hazard_line = Some(line);
                        }
                    }
                }
            }
        }

        if let Some(field) = extract_self_field_through_lock(&node.receiver) {
            match mname.as_str() {
                "clear" | "drain" | "abort" => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    self.cfg.record_clear(&field, line, true, true);
                    return;
                }
                "take" => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    self.cfg.record_clear(&field, line, true, false);
                    return;
                }
                "remove" => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    self.cfg.record_clear(&field, line, false, false);
                    return;
                }
                "get_or_insert" | "get_or_insert_with" => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    let prev_lazy = self.cfg.in_lazy_option_guard.clone();
                    if self.cfg.known_fields.get(&field) == Some(&"option") {
                        self.cfg.in_lazy_option_guard = Some(field.clone());
                    }
                    self.cfg.record_populate(&field);
                    self.cfg.in_lazy_option_guard = prev_lazy;
                    return;
                }
                "insert" | "replace" | "push" | "push_back" | "set" => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    self.cfg.record_populate(&field);
                    return;
                }
                "store" | "swap" => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    let is_false = node.args.first().is_some_and(expr_is_clear_value);
                    if is_false {
                        self.cfg.record_clear(&field, line, true, false);
                    } else {
                        self.cfg.record_populate(&field);
                    }
                    return;
                }
                m if self.cfg.file_models.is_release_method(m) => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    self.cfg.record_clear(&field, line, true, true);
                    return;
                }
                m if self.cfg.file_models.is_populate_method(m) => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    self.cfg.record_populate(&field);
                    return;
                }
                _ => {
                    self.cfg.record_read(&field);
                }
            }
        } else if let Some((wfield, tkey, ifield)) =
            self.cfg.extract_wrapper_inner_field_through_lock(&node.receiver)
        {
            match mname.as_str() {
                "clear" | "drain" | "abort" => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    self.cfg
                        .record_inner_clear(&wfield, tkey, &ifield, line, true, true);
                    return;
                }
                "take" => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    self.cfg
                        .record_inner_clear(&wfield, tkey, &ifield, line, true, false);
                    return;
                }
                "remove" => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    self.cfg
                        .record_inner_clear(&wfield, tkey, &ifield, line, false, false);
                    return;
                }
                "insert" | "replace" | "push" | "push_back" | "set" | "get_or_insert"
                | "get_or_insert_with" => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    self.cfg.record_inner_populate(&wfield, tkey, &ifield);
                    return;
                }
                "store" | "swap" => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    let is_false = node.args.first().is_some_and(expr_is_clear_value);
                    if is_false {
                        self.cfg
                            .record_inner_clear(&wfield, tkey, &ifield, line, true, false);
                    } else {
                        self.cfg.record_inner_populate(&wfield, tkey, &ifield);
                    }
                    return;
                }
                _ => {
                    self.cfg.record_inner_read(tkey, &ifield);
                }
            }
        }

        visit::visit_expr_method_call(self, node);
    }

    fn visit_expr_field(&mut self, node: &'ast syn::ExprField) {
        let field_expr = Expr::Field(node.clone());
        if let Some(field) = extract_self_field(&field_expr) {
            self.cfg.record_read(&field);
        } else if let Some((_, tkey, ifield)) = self.cfg.extract_wrapper_inner_field(&field_expr) {
            self.cfg.record_inner_read(tkey, &ifield);
        }
        visit::visit_expr_field(self, node);
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        if self.cfg.in_guard
            && let Some(id) = node.path.get_ident()
        {
            let name = id.to_string();
            if let Some(field) = self.cfg.local_aliases.get(&name).cloned() {
                self.cfg.record_read(&field);
            }
            if let Some((tkey, ifield)) = self.cfg.inner_local_aliases.get(&name).cloned() {
                self.cfg.record_inner_read(tkey, &ifield);
            }
        }
        visit::visit_expr_path(self, node);
    }

    fn visit_expr_await(&mut self, node: &'ast syn::ExprAwait) {
        self.visit_expr(&node.base);
        self.cfg
            .on_await_point(node.await_token.span().start().line);
    }

    fn visit_expr_try(&mut self, node: &'ast ExprTry) {
        self.visit_expr(&node.expr);
        self.cfg.on_try_expr(node);
    }

    fn visit_expr_return(&mut self, node: &'ast syn::ExprReturn) {
        self.cfg.early_exits += 1;
        visit::visit_expr_return(self, node);
    }

    fn visit_expr_closure(&mut self, _node: &'ast syn::ExprClosure) {
        // Do not attribute inner closure awaits/returns to the outer method CFG
    }
}

fn unwrap_mut_ref(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Reference(r) => Some(&r.expr),
        Expr::Paren(p) => unwrap_mut_ref(&p.expr),
        _ => None,
    }
}

fn extract_negated_bool_insert_self_field(cond: &Expr) -> Option<String> {
    if let Expr::Unary(u) = cond
        && matches!(u.op, syn::UnOp::Not(_))
        && let Expr::MethodCall(mc) = &*u.expr
        && mc.method == "insert"
        && let Some(f) = extract_self_field(&mc.receiver)
    {
        return Some(f);
    }
    None
}

fn is_primitive_or_std_non_enum(ty: &str) -> bool {
    let base = ty
        .rsplit("::")
        .next()
        .unwrap_or(ty)
        .split('<')
        .next()
        .unwrap_or("");
    matches!(
        base,
        "bool"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "f32"
            | "f64"
            | "String"
            | "str"
            | "Option"
            | "Result"
            | "Vec"
            | "Arc"
            | "Mutex"
            | "RwLock"
            | "Other"
    ) || ty.contains("Atomic")
        || is_collection_type(ty)
}

fn extract_self_field(expr: &Expr) -> Option<String> {
    let Expr::Field(ef) = expr else {
        return None;
    };
    let syn::Member::Named(ident) = &ef.member else {
        return None;
    };
    if is_self_expr(&ef.base) {
        Some(ident.to_string())
    } else {
        None
    }
}

fn extract_self_field_or_load(expr: &Expr) -> Option<String> {
    if let Some(f) = extract_self_field(expr) {
        return Some(f);
    }
    if let Expr::MethodCall(mc) = expr
        && matches!(
            mc.method.to_string().as_str(),
            "load" | "is_some" | "is_none" | "is_empty" | "len" | "contains_key" | "contains"
        )
    {
        return extract_self_field_through_lock(&mc.receiver);
    }
    None
}

fn extract_self_field_through_lock(expr: &Expr) -> Option<String> {
    if let Some(f) = extract_self_field(expr) {
        return Some(f);
    }
    if let Expr::MethodCall(mc) = expr {
        let m = mc.method.to_string();
        if matches!(m.as_str(), "lock" | "unwrap" | "expect" | "as_mut" | "borrow_mut") {
            return extract_self_field_through_lock(&mc.receiver);
        }
    }
    if let Expr::Await(aw) = expr {
        return extract_self_field_through_lock(&aw.base);
    }
    None
}

fn extract_root_ident(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Path(p) => p.path.get_ident().map(ToString::to_string),
        Expr::Reference(r) => extract_root_ident(&r.expr),
        Expr::Unary(u) => extract_root_ident(&u.expr),
        Expr::Paren(p) => extract_root_ident(&p.expr),
        _ => None,
    }
}

fn cond_looks_like_err_check(cond: &Expr) -> bool {
    match cond {
        Expr::Let(el) => pat_is_err(&el.pat) || expr_mentions_err(&el.expr),
        other => expr_mentions_err(other),
    }
}

fn pat_is_err(pat: &Pat) -> bool {
    match pat {
        Pat::TupleStruct(ts) => ts
            .path
            .segments
            .last()
            .is_some_and(|s| s.ident == "Err")
            || ts.elems.iter().any(pat_is_err),
        Pat::Ident(pi) => {
            let n = pi.ident.to_string().to_ascii_lowercase();
            n == "err" || n == "error" || n.ends_with("_err")
        }
        _ => false,
    }
}

fn expr_mentions_err(expr: &Expr) -> bool {
    match expr {
        Expr::MethodCall(mc) => {
            let m = mc.method.to_string();
            m == "is_err" || m.ends_with("_err") || m.ends_with("_error")
        }
        Expr::Field(ef) => {
            if let syn::Member::Named(id) = &ef.member {
                let n = id.to_string();
                n == "err" || n == "error"
            } else {
                false
            }
        }
        _ => false,
    }
}

fn collect_mutated_receivers_in_block(block: &Block) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    struct RecvFinder<'a>(&'a mut BTreeSet<String>);
    impl<'ast> Visit<'ast> for RecvFinder<'_> {
        fn visit_expr_method_call(&mut self, node: &'ast ExprMethodCall) {
            if let Some(r) = extract_root_ident(&node.receiver)
                && r != "self"
            {
                self.0.insert(r);
            }
            visit::visit_expr_method_call(self, node);
        }
    }
    RecvFinder(&mut out).visit_block(block);
    out
}

fn collect_mutated_receivers_in_expr(expr: &Expr) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    struct RecvFinder<'a>(&'a mut BTreeSet<String>);
    impl<'ast> Visit<'ast> for RecvFinder<'_> {
        fn visit_expr_method_call(&mut self, node: &'ast ExprMethodCall) {
            if let Some(r) = extract_root_ident(&node.receiver)
                && r != "self"
            {
                self.0.insert(r);
            }
            visit::visit_expr_method_call(self, node);
        }
    }
    RecvFinder(&mut out).visit_expr(expr);
    out
}

fn is_self_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Path(p) => p.path.is_ident("self"),
        Expr::Paren(p) => is_self_expr(&p.expr),
        _ => false,
    }
}

fn expr_is_clear_value(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(lit) => matches!(lit.lit, syn::Lit::Bool(ref b) if !b.value),
        Expr::Path(p) => p
            .path
            .segments
            .last()
            .is_some_and(|s| s.ident == "None"),
        Expr::Paren(p) => expr_is_clear_value(&p.expr),
        _ => false,
    }
}

fn expr_has_err_cleanup_chain(expr: &Expr) -> bool {
    match expr {
        Expr::MethodCall(mc) => {
            let m = mc.method.to_string();
            if matches!(m.as_str(), "inspect_err" | "map_err" | "or_else") {
                return true;
            }
            expr_has_err_cleanup_chain(&mc.receiver)
        }
        Expr::Await(aw) => expr_has_err_cleanup_chain(&aw.base),
        Expr::Paren(p) => expr_has_err_cleanup_chain(&p.expr),
        _ => false,
    }
}

fn extract_pat_ident(pat: &Pat) -> Option<String> {
    match pat {
        Pat::Ident(pi) => Some(pi.ident.to_string()),
        Pat::Type(pt) => extract_pat_ident(&pt.pat),
        _ => None,
    }
}

fn extract_some_pat_ident(pat: &Pat) -> Option<String> {
    if let Pat::TupleStruct(ts) = pat
        && ts
            .path
            .segments
            .last()
            .is_some_and(|s| s.ident == "Some" || s.ident == "Ok")
        && let Some(first) = ts.elems.first()
    {
        return extract_pat_ident(first);
    }
    None
}

fn expr_constructs_type(expr: &Expr, type_name: &str) -> bool {
    match expr {
        Expr::Struct(es) => es
            .path
            .segments
            .last()
            .is_some_and(|s| s.ident == "Self" || s.ident == type_name),
        Expr::Call(ec) => {
            if let Expr::Path(ep) = &*ec.func {
                ep.path
                    .segments
                    .iter()
                    .any(|s| s.ident == "Self" || s.ident == type_name)
            } else {
                false
            }
        }
        Expr::Try(et) => expr_constructs_type(&et.expr, type_name),
        Expr::Await(aw) => expr_constructs_type(&aw.base, type_name),
        _ => false,
    }
}

fn extract_is_none_self_field(cond: &Expr) -> Option<String> {
    if let Expr::MethodCall(mc) = cond
        && mc.method == "is_none"
    {
        return extract_self_field(&mc.receiver);
    }
    None
}

fn extract_if_let_some_self_field(cond: &Expr) -> Option<String> {
    if let Expr::Let(el) = cond
        && extract_some_pat_ident(&el.pat).is_some()
    {
        if let Some(f) = extract_self_field(&el.expr) {
            return Some(f);
        }
        if let Expr::MethodCall(mc) = &*el.expr
            && matches!(mc.method.to_string().as_str(), "as_mut" | "as_ref")
        {
            return extract_self_field(&mc.receiver);
        }
    }
    None
}

fn extract_self_col_remove_call(expr: &Expr) -> Option<String> {
    match expr {
        Expr::MethodCall(mc)
            if matches!(mc.method.to_string().as_str(), "remove" | "remove_entry") =>
        {
            extract_self_field_through_lock(&mc.receiver)
        }
        Expr::Paren(p) => extract_self_col_remove_call(&p.expr),
        Expr::Try(t) => extract_self_col_remove_call(&t.expr),
        _ => None,
    }
}

fn is_non_release_method(mname: &str) -> bool {
    matches!(
        mname,
        "clone"
            | "len"
            | "is_empty"
            | "as_ref"
            | "as_str"
            | "as_bytes"
            | "to_string"
            | "to_owned"
            | "deref"
            | "is_some"
            | "is_none"
            | "unwrap"
            | "expect"
            | "ok"
            | "map"
            | "into"
            | "from"
            | "try_into"
            | "fmt"
            | "eq"
            | "cmp"
            | "partial_cmp"
            | "hash"
            | "iter"
            | "into_iter"
            | "send"
            | "try_send"
            | "unbounded_send"
            | "start_send"
    )
}

// ---------------------------------------------------------------------------
// Pass 4A: Sibling `match` Arm Cleanup Asymmetry (zero-wordlist, α-invariant)
// ---------------------------------------------------------------------------

#[derive(Debug, Default)]
struct ArmEffectSignature {
    arm_idx: usize,
    line: usize,
    removed_cols: BTreeSet<String>,
    /// `(normalized_signal_anchor, optional_slot_var_ident)`
    sent_signals: BTreeMap<String, Option<String>>,
    /// `slot_var_ident -> set of 0-arg method names invoked on it`
    slot_zero_arg_calls: BTreeMap<String, BTreeSet<String>>,
}

fn check_rust_sibling_arm_cleanup_asymmetry(
    file: &str,
    owner_name: &str,
    fn_name: &str,
    block: &Block,
    report: &mut AstScanReport,
) {
    struct MatchFinder<'a> {
        file: &'a str,
        owner_name: &'a str,
        fn_name: &'a str,
        report: &'a mut AstScanReport,
        reported_lines: BTreeSet<usize>,
    }

    impl<'ast> Visit<'ast> for MatchFinder<'_> {
        fn visit_expr_match(&mut self, node: &'ast ExprMatch) {
            if node.arms.len() >= 2 {
                let mut sigs: Vec<ArmEffectSignature> = Vec::new();
                for (arm_idx, arm) in node.arms.iter().enumerate() {
                    collect_arm_effect_blocks(arm_idx, &arm.body, 0, &mut sigs);
                }
                // Filter to blocks that perform both a collection removal and a channel signal send
                let active: Vec<&ArmEffectSignature> = sigs
                    .iter()
                    .filter(|s| !s.removed_cols.is_empty() && !s.sent_signals.is_empty())
                    .collect();
                for cand in &active {
                    if self.reported_lines.contains(&cand.line) {
                        continue;
                    }
                    let mut missing_calls: BTreeSet<String> = BTreeSet::new();
                    for reference in &active {
                        if reference.arm_idx == cand.arm_idx {
                            continue;
                        }
                        let shared_rem = reference
                            .removed_cols
                            .intersection(&cand.removed_cols)
                            .next()
                            .is_some();
                        if !shared_rem {
                            continue;
                        }
                        for (sig_anchor, ref_slot_opt) in &reference.sent_signals {
                            let Some(cand_slot_opt) = cand.sent_signals.get(sig_anchor) else {
                                continue;
                            };
                            let (Some(ref_slot), Some(cand_slot)) = (ref_slot_opt, cand_slot_opt)
                            else {
                                continue;
                            };
                            let Some(ref_calls) = reference.slot_zero_arg_calls.get(ref_slot)
                            else {
                                continue;
                            };
                            let cand_calls = cand.slot_zero_arg_calls.get(cand_slot);
                            for m in ref_calls {
                                if !cand_calls.is_some_and(|s| s.contains(m)) {
                                    missing_calls.insert(m.clone());
                                }
                            }
                        }
                    }
                    if !missing_calls.is_empty() {
                        self.reported_lines.insert(cand.line);
                        let fields: Vec<String> = missing_calls.into_iter().collect();
                        self.report.findings.push(AstFinding {
                            severity: Severity::High,
                            kind: FindingKind::AsymmetricCleanup,
                            patterns: vec!["sibling_arm_asymmetry".to_string()],
                            language: Language::Rust,
                            file: self.file.to_string(),
                            line: cand.line,
                            type_name: self.owner_name.to_string(),
                            method_name: Some(self.fn_name.to_string()),
                            caller_scope: None,
                            fields: fields.clone(),
                            summary: format!(
                                "`{}` [sibling_arm_asymmetry]: match arm performs identical collection removal + channel signal as sibling arm but omits slot cleanup call(s) [{}]",
                                self.fn_name,
                                fields.join(", ")
                            ),
                            fix_hint: "Align teardown side-effects across sibling abort/reset arms (or extract a single shared close helper).".to_string(),
                        });
                    }
                }
            }
            visit::visit_expr_match(self, node);
        }
    }

    let mut finder = MatchFinder {
        file,
        owner_name,
        fn_name,
        report,
        reported_lines: BTreeSet::new(),
    };
    finder.visit_block(block);
}

fn collect_arm_effect_blocks(
    arm_idx: usize,
    expr: &Expr,
    depth: usize,
    out: &mut Vec<ArmEffectSignature>,
) {
    if depth > 3 {
        return;
    }
    match expr {
        Expr::Block(b) => {
            let mut sig = ArmEffectSignature {
                arm_idx,
                line: b.block.brace_token.span.open().start().line,
                ..Default::default()
            };
            extract_block_cleanup_signature(&b.block.stmts, &mut sig);
            if !sig.removed_cols.is_empty() && !sig.sent_signals.is_empty() {
                out.push(sig);
            }
            for stmt in &b.block.stmts {
                match stmt {
                    Stmt::Expr(e, _) => collect_arm_effect_blocks(arm_idx, e, depth + 1, out),
                    Stmt::Local(loc) => {
                        if let Some(init) = &loc.init {
                            collect_arm_effect_blocks(arm_idx, &init.expr, depth + 1, out);
                        }
                    }
                    _ => {}
                }
            }
        }
        Expr::If(ifs) => {
            // Recurse into then-block and else-block; also handle `if let Some(slot) = col.remove(k) { ... }`
            let mut then_sig = ArmEffectSignature {
                arm_idx,
                line: ifs.then_branch.brace_token.span.open().start().line,
                ..Default::default()
            };
            extract_expr_cleanup_signature(&ifs.cond, &mut then_sig);
            extract_block_cleanup_signature(&ifs.then_branch.stmts, &mut then_sig);
            if !then_sig.removed_cols.is_empty() && !then_sig.sent_signals.is_empty() {
                out.push(then_sig);
            }
            for stmt in &ifs.then_branch.stmts {
                if let Stmt::Expr(e, _) = stmt {
                    collect_arm_effect_blocks(arm_idx, e, depth + 1, out);
                }
            }
            if let Some((_, else_expr)) = &ifs.else_branch {
                collect_arm_effect_blocks(arm_idx, else_expr, depth + 1, out);
            }
        }
        _ => {}
    }
}

fn extract_block_cleanup_signature(stmts: &[Stmt], sig: &mut ArmEffectSignature) {
    for stmt in stmts {
        match stmt {
            Stmt::Local(loc) => {
                if let Some(init) = &loc.init {
                    extract_expr_cleanup_signature(&init.expr, sig);
                }
            }
            Stmt::Expr(e, _) => {
                // Only inspect direct statements of this block (and `if let Some(...)` guard wrapper),
                // not unrelated nested `if/else` sub-branches which are extracted separately.
                if let Expr::If(ifs) = e {
                    if matches!(&*ifs.cond, Expr::Let(_)) && ifs.else_branch.is_none() {
                        extract_expr_cleanup_signature(&ifs.cond, sig);
                        extract_block_cleanup_signature(&ifs.then_branch.stmts, sig);
                    }
                } else {
                    extract_expr_cleanup_signature(e, sig);
                }
            }
            _ => {}
        }
    }
}

fn extract_expr_cleanup_signature(expr: &Expr, sig: &mut ArmEffectSignature) {
    match expr {
        Expr::MethodCall(mc) => {
            let mname = mc.method.to_string();
            if mname == "remove" && mc.args.len() == 1 {
                if let Some(col_root) = root_receiver_ident(&mc.receiver) {
                    let arg_norm = compact_expr_key(&mc.args[0]);
                    sig.removed_cols.insert(format!("{col_root}::remove({arg_norm})"));
                }
            } else if matches!(mname.as_str(), "send" | "try_send" | "unbounded_send")
                && mc.args.len() == 1
                && let Some(variant) = extract_signal_variant_key(&mc.args[0])
            {
                let (slot_opt, field_tail) = extract_slot_channel_receiver(&mc.receiver);
                let anchor = if let Some(ft) = field_tail {
                    format!("$SLOT.{ft}::send({variant})")
                } else if let Some(ref s) = slot_opt {
                    format!("{s}::send({variant})")
                } else {
                    format!("_::send({variant})")
                };
                sig.sent_signals.insert(anchor, slot_opt);
            } else if mc.args.is_empty()
                && !is_non_release_method(&mname)
                && let Expr::Path(p) = &*mc.receiver
                && let Some(id) = p.path.get_ident()
            {
                sig.slot_zero_arg_calls
                    .entry(id.to_string())
                    .or_default()
                    .insert(mname);
            }
            extract_expr_cleanup_signature(&mc.receiver, sig);
            for a in &mc.args {
                extract_expr_cleanup_signature(a, sig);
            }
        }
        Expr::Let(el) => extract_expr_cleanup_signature(&el.expr, sig),
        Expr::Await(a) => extract_expr_cleanup_signature(&a.base, sig),
        Expr::Try(t) => extract_expr_cleanup_signature(&t.expr, sig),
        Expr::Paren(p) => extract_expr_cleanup_signature(&p.expr, sig),
        Expr::Reference(r) => extract_expr_cleanup_signature(&r.expr, sig),
        Expr::Assign(a) => extract_expr_cleanup_signature(&a.right, sig),
        _ => {}
    }
}

fn root_receiver_ident(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Path(p) => p.path.get_ident().map(|id| id.to_string()),
        Expr::Field(f) => {
            let base = root_receiver_ident(&f.base)?;
            if let syn::Member::Named(id) = &f.member {
                Some(format!("{base}.{id}"))
            } else {
                Some(base)
            }
        }
        Expr::MethodCall(mc)
            if matches!(
                mc.method.to_string().as_str(),
                "pin" | "lock" | "write" | "borrow_mut" | "unwrap" | "expect"
            ) =>
        {
            root_receiver_ident(&mc.receiver)
        }
        Expr::Reference(r) => root_receiver_ident(&r.expr),
        Expr::Paren(p) => root_receiver_ident(&p.expr),
        _ => None,
    }
}

fn extract_slot_channel_receiver(expr: &Expr) -> (Option<String>, Option<String>) {
    match expr {
        Expr::Field(f) => {
            if let syn::Member::Named(member) = &f.member
                && let Expr::Path(p) = &*f.base
                && let Some(slot) = p.path.get_ident()
            {
                return (Some(slot.to_string()), Some(member.to_string()));
            }
            (None, None)
        }
        Expr::Path(p) => (p.path.get_ident().map(|i| i.to_string()), None),
        Expr::Reference(r) => extract_slot_channel_receiver(&r.expr),
        Expr::Paren(p) => extract_slot_channel_receiver(&p.expr),
        _ => (None, None),
    }
}

fn extract_signal_variant_key(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Path(p) => {
            let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
            if segs.len() >= 2 {
                Some(segs.join("::"))
            } else {
                None
            }
        }
        Expr::Call(c) => {
            if let Expr::Path(p) = &*c.func {
                let segs: Vec<String> =
                    p.path.segments.iter().map(|s| s.ident.to_string()).collect();
                if segs.len() >= 2 {
                    return Some(segs.join("::"));
                }
            }
            None
        }
        Expr::Tuple(t) if t.elems.is_empty() => Some("()".to_string()),
        Expr::Paren(p) => extract_signal_variant_key(&p.expr),
        _ => None,
    }
}

fn compact_expr_key(expr: &Expr) -> String {
    match expr {
        Expr::Reference(r) => format!("&{}", compact_expr_key(&r.expr)),
        Expr::Path(p) => p
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect::<Vec<_>>()
            .join("::"),
        Expr::Field(f) => {
            let base = compact_expr_key(&f.base);
            match &f.member {
                syn::Member::Named(id) => format!("{base}.{id}"),
                syn::Member::Unnamed(idx) => format!("{base}.{}", idx.index),
            }
        }
        Expr::Paren(p) => compact_expr_key(&p.expr),
        _ => "_".to_string(),
    }
}

// ---------------------------------------------------------------------------
// Pass 4B: Phase-2 Unraced `.await` Holding Workspace-Verified `impl Drop` Guard
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn check_rust_phase2_unraced_await(
    file: &str,
    owner_name: &str,
    fn_name: &str,
    sig: &syn::Signature,
    block: &Block,
    file_idx: usize,
    files: &[(&str, &str)],
    structs_by_name: &BTreeMap<String, Vec<usize>>,
    has_drop_map: &BTreeMap<StructKey, bool>,
    report: &mut AstScanReport,
) {
    // Collect by-value parameters whose type is proven to implement `Drop` in the workspace (zero wordlists!)
    let mut live_drop_params: BTreeSet<String> = BTreeSet::new();
    for input in &sig.inputs {
        let FnArg::Typed(pt) = input else {
            continue;
        };
        if matches!(&*pt.ty, Type::Reference(_)) {
            continue;
        }
        let Pat::Ident(pi) = &*pt.pat else {
            continue;
        };
        let ty_str = compact_type(&pt.ty);
        if let Some(base_ty) = peel_rust_wrapper_inner_type(&ty_str)
            && let Some(skey) = resolve_rust_key(file_idx, &base_ty, files, structs_by_name)
            && has_drop_map.get(&skey).copied().unwrap_or(false)
        {
            live_drop_params.insert(pi.ident.to_string());
        }
    }
    if live_drop_params.is_empty() {
        return;
    }

    let mut seen_phase1_select = false;
    for stmt in &block.stmts {
        // Track explicit `drop(g)` or by-value move `foo(g)` of a RAII guard param
        remove_moved_or_dropped_params(stmt, &mut live_drop_params);
        if live_drop_params.is_empty() {
            return;
        }

        if stmt_contains_select_macro(stmt) {
            if stmt_select_has_diverging_arm(stmt) {
                seen_phase1_select = true;
            }
            continue;
        }

        if !seen_phase1_select {
            continue;
        }

        // Skip short early-exit control handshakes (`if tx.send(...).await.is_err() { return; }`)
        // and error-only arms of `let x = match res { Ok(v) => v, Err(e) => { ... return; } };`.
        if stmt_is_early_exit_handshake(stmt) {
            continue;
        }

        if let Some(await_line) = find_phase2_long_unraced_await(stmt) {
            let fields: Vec<String> = live_drop_params.iter().cloned().collect();
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::AsyncAwaitCancelUnsafe,
                patterns: vec!["phase2_unraced_await".to_string()],
                language: Language::Rust,
                file: file.to_string(),
                line: await_line,
                type_name: owner_name.to_string(),
                method_name: Some(fn_name.to_string()),
                caller_scope: None,
                fields: fields.clone(),
                summary: format!(
                    "async `{fn_name}()` [phase2_unraced_await]: Phase 1 raced a `select!` cancellation arm, but Phase 2 executes an unraced `.await` while still holding `impl Drop` guard(s) [{}]",
                    fields.join(", ")
                ),
                fix_hint: "Race the Phase-2 `.await` inside `select!` against the same cancellation signal (or release the `Drop` guard before awaiting) so stalled peers cannot leak resources or hang drain.".to_string(),
            });
            return;
        }
    }
}

fn stmt_contains_select_macro(stmt: &Stmt) -> bool {
    struct SelectFinder(bool);
    impl<'ast> Visit<'ast> for SelectFinder {
        fn visit_macro(&mut self, mac: &'ast syn::Macro) {
            if mac
                .path
                .segments
                .last()
                .is_some_and(|s| s.ident == "select")
            {
                self.0 = true;
            }
        }
    }
    let mut f = SelectFinder(false);
    f.visit_stmt(stmt);
    f.0
}

fn stmt_select_has_diverging_arm(stmt: &Stmt) -> bool {
    struct DivSelectFinder(bool);
    impl<'ast> Visit<'ast> for DivSelectFinder {
        fn visit_macro(&mut self, mac: &'ast syn::Macro) {
            if mac
                .path
                .segments
                .last()
                .is_some_and(|s| s.ident == "select")
            {
                let ts = mac.tokens.to_string();
                if ts.contains("return") || ts.contains("break") {
                    self.0 = true;
                }
            }
        }
    }
    let mut f = DivSelectFinder(false);
    f.visit_stmt(stmt);
    f.0
}

fn remove_moved_or_dropped_params(stmt: &Stmt, live: &mut BTreeSet<String>) {
    struct MoveFinder<'a>(&'a mut BTreeSet<String>);
    impl<'ast> Visit<'ast> for MoveFinder<'_> {
        fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
            for arg in &node.args {
                if let Expr::Path(p) = arg
                    && let Some(id) = p.path.get_ident()
                {
                    self.0.remove(&id.to_string());
                }
            }
            visit::visit_expr_call(self, node);
        }
        fn visit_expr_method_call(&mut self, node: &'ast ExprMethodCall) {
            for arg in &node.args {
                if let Expr::Path(p) = arg
                    && let Some(id) = p.path.get_ident()
                {
                    self.0.remove(&id.to_string());
                }
            }
            visit::visit_expr_method_call(self, node);
        }
    }
    MoveFinder(live).visit_stmt(stmt);
}

fn stmt_is_early_exit_handshake(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Expr(Expr::If(ifs), _) => {
            ifs.else_branch.is_none() && block_definitely_diverges(&ifs.then_branch)
        }
        Stmt::Local(loc) => {
            if let Some(init) = &loc.init
                && let Expr::Match(m) = &*init.expr
            {
                // `let x = match y { Ok(v) => v, Err(e) => { ... return; } };`
                // Only non-diverging arms are checked; if all `.await`s sit inside diverging arms, skip!
                return m
                    .arms
                    .iter()
                    .all(|a| expr_definitely_diverges(&a.body) || find_first_await_line(&a.body).is_none());
            }
            false
        }
        _ => false,
    }
}

fn find_phase2_long_unraced_await(stmt: &Stmt) -> Option<usize> {
    match stmt {
        // Match / Loop / While / For containing an unraced `.await`
        Stmt::Expr(Expr::Match(m), _) => {
            for arm in &m.arms {
                if !expr_definitely_diverges(&arm.body)
                    && let Some(line) = find_first_await_line(&arm.body)
                {
                    return Some(line);
                }
            }
            None
        }
        Stmt::Expr(Expr::Loop(l), _) => find_first_await_line_in_block(&l.body),
        Stmt::Expr(Expr::While(w), _) => find_first_await_line_in_block(&w.body),
        Stmt::Expr(Expr::ForLoop(f), _) => find_first_await_line_in_block(&f.body),
        // Standalone `.await` taking `&mut` I/O stream arguments (e.g. `copy_bidirectional(&mut a, &mut b).await`)
        Stmt::Expr(e, _) => find_mut_ref_await_line(e),
        Stmt::Local(loc) => loc
            .init
            .as_ref()
            .and_then(|init| find_mut_ref_await_line(&init.expr)),
        _ => None,
    }
}

fn find_first_await_line(expr: &Expr) -> Option<usize> {
    struct AwaitLine(Option<usize>);
    impl<'ast> Visit<'ast> for AwaitLine {
        fn visit_expr_await(&mut self, node: &'ast syn::ExprAwait) {
            if self.0.is_none() {
                self.0 = Some(node.await_token.span.start().line);
            }
        }
        fn visit_expr_closure(&mut self, _: &'ast syn::ExprClosure) {}
        fn visit_expr_async(&mut self, _: &'ast syn::ExprAsync) {}
    }
    let mut f = AwaitLine(None);
    f.visit_expr(expr);
    f.0
}

fn find_first_await_line_in_block(block: &Block) -> Option<usize> {
    for stmt in &block.stmts {
        if stmt_contains_select_macro(stmt) {
            continue;
        }
        if let Stmt::Expr(e, _) = stmt
            && let Some(l) = find_first_await_line(e)
        {
            return Some(l);
        }
        if let Stmt::Local(loc) = stmt
            && let Some(init) = &loc.init
            && let Some(l) = find_first_await_line(&init.expr)
        {
            return Some(l);
        }
    }
    None
}

fn find_mut_ref_await_line(expr: &Expr) -> Option<usize> {
    struct MutAwaitFinder(Option<usize>);
    impl<'ast> Visit<'ast> for MutAwaitFinder {
        fn visit_expr_await(&mut self, node: &'ast syn::ExprAwait) {
            if self.0.is_some() {
                return;
            }
            let has_mut_arg = match &*node.base {
                Expr::Call(c) => c.args.iter().any(|a| {
                    matches!(a, Expr::Reference(r) if r.mutability.is_some())
                }),
                Expr::MethodCall(mc) => mc.args.iter().any(|a| {
                    matches!(a, Expr::Reference(r) if r.mutability.is_some())
                }),
                _ => false,
            };
            if has_mut_arg {
                self.0 = Some(node.await_token.span.start().line);
            }
        }
        fn visit_expr_closure(&mut self, _: &'ast syn::ExprClosure) {}
        fn visit_expr_async(&mut self, _: &'ast syn::ExprAsync) {}
    }
    let mut f = MutAwaitFinder(None);
    f.visit_expr(expr);
    f.0
}

fn expr_calls_constructor_or_fn(expr: &Expr) -> bool {
    matches!(expr, Expr::Call(_) | Expr::MethodCall(_) | Expr::Try(_))
}

fn collect_expr_idents(expr: &Expr) -> Vec<String> {
    let mut out = Vec::new();
    struct IdentCollector<'a>(&'a mut Vec<String>);
    impl<'ast> Visit<'ast> for IdentCollector<'_> {
        fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
            if let Some(id) = node.path.get_ident() {
                self.0.push(id.to_string());
            }
        }
    }
    IdentCollector(&mut out).visit_expr(expr);
    out
}

// ---------------------------------------------------------------------------
// Pass 4C: Rust Synchronous Re-entrant State Tear Before Resource Arming
// (`sync_reentrant_arm_after_stop`) — 100% zero-wordlist & alpha-invariant
// ---------------------------------------------------------------------------

#[derive(Default)]
struct RustMethodReentrantInfo {
    direct_self_calls: BTreeSet<String>,
    conditional_self_calls: BTreeSet<String>,
    direct_resource_clears: BTreeSet<String>,
}

fn detect_rust_sync_reentrant_arm_after_stop(
    files: &[(&str, &str)],
    file_impls: &[(usize, &ItemImpl)],
    report: &mut AstScanReport,
) {
    let mut methods_by_owner: BTreeMap<(usize, String), Vec<&syn::ImplItemFn>> = BTreeMap::new();
    for &(file_idx, imp) in file_impls {
        let Some(owner) = extract_impl_type_name(&imp.self_ty) else {
            continue;
        };
        for item in &imp.items {
            if let ImplItem::Fn(m) = item
                && !has_cfg_test(&m.attrs)
            {
                methods_by_owner
                    .entry((file_idx, owner.clone()))
                    .or_default()
                    .push(m);
            }
        }
    }

    for ((file_idx, owner), methods) in methods_by_owner {
        let file = files[file_idx].0;
        let mut infos: BTreeMap<String, RustMethodReentrantInfo> = BTreeMap::new();
        for m in &methods {
            let mname = m.sig.ident.to_string();
            let mut info = RustMethodReentrantInfo::default();
            collect_rust_reentrant_info_stmts(&m.block.stmts, false, &mut info);
            infos.insert(mname, info);
        }

        let mut reentrant_method_clears: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (mname, start_info) in &infos {
            let mut reachable = BTreeSet::new();
            let mut visited: BTreeSet<(String, bool)> = BTreeSet::new();
            let mut queue: std::collections::VecDeque<(String, bool)> =
                std::collections::VecDeque::new();
            queue.push_back((mname.clone(), false));
            visited.insert((mname.clone(), false));

            while let Some((cur, crossed)) = queue.pop_front() {
                let Some(info) = infos.get(&cur) else {
                    continue;
                };
                if crossed {
                    for f in &info.direct_resource_clears {
                        if !start_info.direct_resource_clears.contains(f) {
                            reachable.insert(f.clone());
                        }
                    }
                    for callee in &info.direct_self_calls {
                        if visited.insert((callee.clone(), true)) {
                            queue.push_back((callee.clone(), true));
                        }
                    }
                }
                for callee in &info.conditional_self_calls {
                    if callee != &cur && visited.insert((callee.clone(), true)) {
                        queue.push_back((callee.clone(), true));
                    }
                }
            }
            if !reachable.is_empty() {
                reentrant_method_clears.insert(mname.clone(), reachable);
            }
        }

        if reentrant_method_clears.is_empty() {
            continue;
        }

        for m in &methods {
            let mname = m.sig.ident.to_string();
            let mut emitted: BTreeSet<(usize, String)> = BTreeSet::new();
            scan_rust_block_reentrant_arm(
                &m.block.stmts,
                file,
                &owner,
                &mname,
                &reentrant_method_clears,
                &mut emitted,
                report,
            );
        }
    }
}

fn collect_rust_reentrant_info_stmts(
    stmts: &[syn::Stmt],
    in_cond: bool,
    info: &mut RustMethodReentrantInfo,
) {
    for stmt in stmts {
        match stmt {
            syn::Stmt::Expr(expr, _) => collect_rust_reentrant_info_expr(expr, in_cond, info),
            syn::Stmt::Local(loc) => {
                if let Some(init) = &loc.init {
                    collect_rust_reentrant_info_expr(&init.expr, in_cond, info);
                    if let Some((_, div)) = &init.diverge {
                        collect_rust_reentrant_info_expr(div, true, info);
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_rust_reentrant_info_expr(
    expr: &Expr,
    in_cond: bool,
    info: &mut RustMethodReentrantInfo,
) {
    match expr {
        Expr::Block(b) => collect_rust_reentrant_info_stmts(&b.block.stmts, in_cond, info),
        Expr::If(ifs) => {
            collect_rust_reentrant_info_stmts(&ifs.then_branch.stmts, true, info);
            if let Some((_, eb)) = &ifs.else_branch {
                collect_rust_reentrant_info_expr(eb, true, info);
            }
        }
        Expr::Match(m) => {
            for arm in &m.arms {
                collect_rust_reentrant_info_expr(&arm.body, true, info);
            }
        }
        Expr::Assign(a) => {
            if let Some(field) = extract_self_field_expr(&a.left)
                && matches!(&*a.right, Expr::Path(p) if p.path.is_ident("None"))
            {
                info.direct_resource_clears.insert(field);
            }
            collect_rust_reentrant_info_expr(&a.right, in_cond, info);
        }
        Expr::MethodCall(mc) => {
            let mname = mc.method.to_string();
            if is_self_expr(&mc.receiver) {
                if in_cond {
                    info.conditional_self_calls.insert(mname);
                } else {
                    info.direct_self_calls.insert(mname);
                }
            } else if let Some(field) = extract_self_field_expr(&mc.receiver)
                && matches!(
                    mname.as_str(),
                    "take" | "clear" | "drain" | "abort" | "cancel" | "close" | "shutdown"
                )
            {
                info.direct_resource_clears.insert(field);
            }
            for arg in &mc.args {
                collect_rust_reentrant_info_expr(arg, in_cond, info);
            }
        }
        Expr::Await(aw) => collect_rust_reentrant_info_expr(&aw.base, in_cond, info),
        Expr::Try(t) => collect_rust_reentrant_info_expr(&t.expr, in_cond, info),
        Expr::Paren(p) => collect_rust_reentrant_info_expr(&p.expr, in_cond, info),
        Expr::Let(l) => collect_rust_reentrant_info_expr(&l.expr, in_cond, info),
        _ => {}
    }
}

fn extract_self_field_expr(expr: &Expr) -> Option<String> {
    if let Expr::Field(ef) = expr
        && is_self_expr(&ef.base)
        && let syn::Member::Named(id) = &ef.member
    {
        return Some(id.to_string());
    }
    None
}

fn is_rust_some_arm_expr(expr: &Expr) -> bool {
    if let Expr::Call(call) = expr
        && let Expr::Path(p) = &*call.func
        && p.path
            .segments
            .last()
            .is_some_and(|seg| seg.ident == "Some")
    {
        return true;
    }
    false
}

fn scan_rust_block_reentrant_arm(
    stmts: &[syn::Stmt],
    file: &str,
    owner: &str,
    method_name: &str,
    reentrant_method_clears: &BTreeMap<String, BTreeSet<String>>,
    emitted: &mut BTreeSet<(usize, String)>,
    report: &mut AstScanReport,
) {
    let mut pending_clears: BTreeMap<String, String> = BTreeMap::new();
    for stmt in stmts {
        let syn::Stmt::Expr(expr, _) = stmt else {
            continue;
        };
        match expr {
            Expr::If(ifs) => {
                pending_clears.clear();
                scan_rust_block_reentrant_arm(
                    &ifs.then_branch.stmts,
                    file,
                    owner,
                    method_name,
                    reentrant_method_clears,
                    emitted,
                    report,
                );
                if let Some((_, eb)) = &ifs.else_branch
                    && let Expr::Block(b) = &**eb
                {
                    scan_rust_block_reentrant_arm(
                        &b.block.stmts,
                        file,
                        owner,
                        method_name,
                        reentrant_method_clears,
                        emitted,
                        report,
                    );
                }
                continue;
            }
            Expr::Match(_) => {
                pending_clears.clear();
                continue;
            }
            Expr::Block(b) => {
                scan_rust_block_reentrant_arm(
                    &b.block.stmts,
                    file,
                    owner,
                    method_name,
                    reentrant_method_clears,
                    emitted,
                    report,
                );
                continue;
            }
            Expr::Assign(a) => {
                if let Some(armed_field) = extract_self_field_expr(&a.left)
                    && is_rust_some_arm_expr(&a.right)
                    && let Some(trigger) = pending_clears.remove(&armed_field)
                {
                    let line = a.left.span().start().line;
                    if emitted.insert((line, armed_field.clone())) {
                        report.findings.push(AstFinding {
                            severity: Severity::High,
                            kind: FindingKind::AsymmetricCleanup,
                            patterns: vec!["sync_reentrant_arm_after_stop".to_string()],
                            language: Language::Rust,
                            file: file.to_string(),
                            line,
                            type_name: owner.to_string(),
                            method_name: Some(method_name.to_string()),
                            caller_scope: None,
                            fields: vec![armed_field.clone()],
                            summary: format!(
                                "`{owner}::{method_name}()` invokes `{trigger}` (which can synchronously trigger teardown of `{armed_field}`) and then unconditionally arms `{armed_field}` without re-checking state — leaked handle/timer if teardown ran synchronously"
                            ),
                            fix_hint: "Arm the handle/timer before invoking the re-entrant helper, or re-check the active lifecycle state guard immediately before assigning it.".to_string(),
                        });
                    }
                }
                continue;
            }
            _ => {}
        }

        let inner = match expr {
            Expr::Await(aw) => &*aw.base,
            Expr::Try(t) => &*t.expr,
            other => other,
        };
        if let Expr::MethodCall(mc) = inner
            && is_self_expr(&mc.receiver)
        {
            let callee = mc.method.to_string();
            if let Some(clears) = reentrant_method_clears.get(&callee) {
                for f in clears {
                    pending_clears
                        .entry(f.clone())
                        .or_insert_with(|| format!("self.{callee}()"));
                }
            }
        }
    }
}
