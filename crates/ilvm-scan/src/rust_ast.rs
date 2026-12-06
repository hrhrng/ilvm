use std::collections::{BTreeMap, BTreeSet};

use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{
    Attribute, BinOp, Block, Expr, ExprAssign, ExprBinary, ExprMethodCall, ExprTry, Fields,
    ImplItem, Item, ItemFn, ItemImpl, Stmt, Type,
};

use crate::model::{
    AstFinding, AstScanReport, AstStateField, FindingKind, Language, MethodFieldSummary,
    OuterEnumSummary, ScanOptions, Severity, TypeStateMatrix, is_constructor_name,
    is_dto_or_config_name, is_teardown_method_name, is_telemetry_or_cache_field,
};

struct RustStructInfo {
    line: usize,
    suppressed_clippy_bools: bool,
    is_serde_dto: bool,
    has_explicit_fsm_field: bool,
    /// State-bearing fields: `field_name -> (compact_ty, kind)`
    fields: BTreeMap<String, (String, &'static str)>,
    /// All fields (including `Notify`, `Condvar`, `Thread`, `AtomicU8`, etc.)
    all_fields: BTreeMap<String, String>,
}

struct RustEnumInfo {
    line: usize,
    variant_count: usize,
    is_serde_dto: bool,
}

/// Pure, zero-I/O Rust AST + intra-procedural CFG analyzer powered by `syn`.
pub fn scan_rust_file(file: &str, src: &str, options: ScanOptions, report: &mut AstScanReport) {
    report.files_scanned += 1;
    report.rust_files += 1;

    let parsed = match syn::parse_file(src) {
        Ok(f) => f,
        Err(err) => {
            report
                .parse_errors
                .push(format!("{file}: rust parse error: {err}"));
            return;
        }
    };

    let mut structs: BTreeMap<String, RustStructInfo> = BTreeMap::new();
    let mut enums: BTreeMap<String, RustEnumInfo> = BTreeMap::new();
    let mut impls: Vec<&ItemImpl> = Vec::new();
    let mut free_fns: Vec<&ItemFn> = Vec::new();
    let mut state_consts: BTreeSet<String> = BTreeSet::new();

    collect_prod_items(
        &parsed.items,
        &mut structs,
        &mut enums,
        &mut impls,
        &mut free_fns,
        &mut state_consts,
    );

    // Per-struct analysis state
    let mut field_tracks: BTreeMap<String, BTreeMap<String, AstStateField>> = BTreeMap::new();
    let mut method_tracks: BTreeMap<String, Vec<MethodFieldSummary>> = BTreeMap::new();
    let mut has_drop_map: BTreeMap<String, bool> = BTreeMap::new();
    let mut is_future_driver: BTreeMap<String, bool> = BTreeMap::new();
    let mut struct_has_bit_packed_cas: BTreeMap<String, bool> = BTreeMap::new();
    let mut struct_has_atomic_cas_or_sub: BTreeMap<String, bool> = BTreeMap::new();
    let mut enum_methods_or_fns: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut enum_delegated_to_core: BTreeSet<String> = BTreeSet::new();

    for (sname, sinfo) in &structs {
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
                },
            );
        }
        field_tracks.insert(sname.clone(), fmap);
        method_tracks.insert(sname.clone(), Vec::new());
    }

    // Track file-level bit-pack/unpack shift helpers (e.g. `pack_bucket` / `unpack_bucket`)
    // and free functions taking or matching on outer state enums (e.g. `validate_migration_catalog`)
    let mut file_has_pack_shift = false;
    for func in &free_fns {
        let fname = func.sig.ident.to_string();
        let lower_fn = fname.to_ascii_lowercase();
        if (lower_fn.contains("pack")
            || lower_fn.contains("encode")
            || lower_fn.contains("decode")
            || lower_fn.contains("bits")
            || lower_fn.contains("mask"))
            && block_has_bit_shift(&func.block)
        {
            file_has_pack_shift = true;
        }
        if options.audit_outer_enums && is_transition_fn_name(&fname) {
            let mut referenced = collect_referenced_type_prefixes(&func.block);
            for input in &func.sig.inputs {
                if let syn::FnArg::Typed(pt) = input {
                    collect_type_idents(&pt.ty, &mut referenced);
                }
            }
            for ename in enums.keys() {
                if referenced.contains(ename) {
                    enum_methods_or_fns
                        .entry(ename.clone())
                        .or_default()
                        .insert(fname.clone());
                }
            }
        }
    }

    // Walk every impl block and bind exact method -> struct/enum field reads/writes/CFG hazards
    for item_impl in &impls {
        let Some(type_name) = extract_impl_type_name(&item_impl.self_ty) else {
            continue;
        };
        let trait_name = item_impl
            .trait_
            .as_ref()
            .and_then(|(_, path, _)| path.segments.last().map(|s| s.ident.to_string()));
        let is_drop_impl = trait_name.as_deref() == Some("Drop");
        let is_future_impl = trait_name.as_deref() == Some("Future");

        // Track inherent transition methods on outer state enums (only when --core audit is active)
        if options.audit_outer_enums && enums.contains_key(&type_name) && trait_name.is_none() {
            for impl_item in &item_impl.items {
                if let ImplItem::Fn(m) = impl_item
                    && !has_cfg_test(&m.attrs)
                {
                    let mname = m.sig.ident.to_string();
                    if mname.starts_with("as_fsm")
                        || mname.starts_with("to_fsm")
                        || mname.starts_with("into_fsm")
                    {
                        enum_delegated_to_core.insert(type_name.clone());
                    } else if is_enum_transition_method(&mname) {
                        enum_methods_or_fns
                            .entry(type_name.clone())
                            .or_default()
                            .insert(mname);
                    }
                }
            }
        }

        if is_drop_impl {
            has_drop_map.insert(type_name.clone(), true);
        }
        if is_future_impl {
            is_future_driver.insert(type_name.clone(), true);
        }

        let known_fields: BTreeMap<String, &'static str> = structs
            .get(&type_name)
            .map(|s| {
                s.fields
                    .iter()
                    .map(|(k, (_, kind))| (k.clone(), *kind))
                    .collect()
            })
            .unwrap_or_default();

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
            let is_ctor = is_constructor_name(&mname);
            let is_teardown = is_drop_impl || is_teardown_method_name(&mname);

            let mut cfg = MethodCfgAnalysis::new(&known_fields);
            cfg.analyze_block(&method.block);

            if cfg.has_atomic_cas && (cfg.has_bit_shift || file_has_pack_shift) {
                struct_has_bit_packed_cas.insert(type_name.clone(), true);
            }
            if cfg.has_atomic_cas || cfg.has_atomic_arithmetic {
                struct_has_atomic_cas_or_sub.insert(type_name.clone(), true);
            }

            // Update struct-level matrices if this struct was indexed
            if let Some(fmap) = field_tracks.get_mut(&type_name) {
                for f in &cfg.populates {
                    if let Some(sf) = fmap.get_mut(f)
                        && !is_ctor
                    {
                        sf.populated_in.insert(mname.clone());
                    }
                }
                for f in &cfg.clears {
                    if let Some(sf) = fmap.get_mut(f) {
                        sf.cleared_in.insert(mname.clone());
                    }
                }
                for f in &cfg.reads {
                    if let Some(sf) = fmap.get_mut(f) {
                        sf.read_in.insert(mname.clone());
                    }
                }
                if let Some(mlist) = method_tracks.get_mut(&type_name) {
                    mlist.push(MethodFieldSummary {
                        method_name: mname.clone(),
                        line: mline,
                        is_async,
                        is_constructor: is_ctor,
                        is_teardown,
                        reads: cfg.reads.clone(),
                        populates: cfg.populates.clone(),
                        clears: cfg.clears.clone(),
                        await_points: cfg.await_points,
                        early_exits: cfg.early_exits,
                    });
                }
            }

            // Emit Pass C: Early-return `?` state tear findings
            if !cfg.early_return_torn_fields.is_empty() && !is_ctor {
                let fields: Vec<String> = cfg.early_return_torn_fields.iter().cloned().collect();
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::EarlyReturnStateTear,
                    patterns: Vec::new(),
                    language: Language::Rust,
                    file: file.to_string(),
                    line: cfg.first_tear_line.unwrap_or(mline),
                    type_name: type_name.clone(),
                    method_name: Some(mname.clone()),
                    fields: fields.clone(),
                    summary: format!(
                        "`{}::{}` mutates [{}] before an unguarded `?` early return without rollback/cleanup",
                        type_name,
                        mname,
                        fields.join(", ")
                    ),
                    fix_hint: "Use an RAII guard, `.inspect_err(...)` cleanup, or defer state mutation until after fallible `?` calls succeed.".to_string(),
                });
            }

            // Pass C2: Future::poll unguarded `?` while sibling branches perform close/terminate
            if is_future_impl
                && mname == "poll"
                && cfg.has_close_or_terminate_call
                && let Some((try_line, call_name)) = cfg.unguarded_driver_try.clone()
            {
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::EarlyReturnStateTear,
                    patterns: Vec::new(),
                    language: Language::Rust,
                    file: file.to_string(),
                    line: try_line,
                    type_name: type_name.clone(),
                    method_name: Some(mname.clone()),
                    fields: vec![call_name.clone()],
                    summary: format!(
                        "`Future::poll` on `{type_name}` returns early via `{call_name}(...)?` without closing/cleaning connection state on error"
                    ),
                    fix_hint: "Attach `.inspect_err(|_| { ...close/cleanup... })?` before propagating the error out of `poll`.".to_string(),
                });
            }

            // Emit Pass D: Intra-procedural async `.await` cancel-safety CFG findings
            if is_async && !cfg.await_cancel_torn_fields.is_empty() {
                let fields: Vec<String> = cfg.await_cancel_torn_fields.iter().cloned().collect();
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::AsyncAwaitCancelUnsafe,
                    patterns: Vec::new(),
                    language: Language::Rust,
                    file: file.to_string(),
                    line: cfg.first_await_hazard_line.unwrap_or(mline),
                    type_name: type_name.clone(),
                    method_name: Some(mname.clone()),
                    fields: fields.clone(),
                    summary: format!(
                        "async `{}::{}` mutates [{}] before `.await` and clears/finalizes after `.await` — dropping the Future at `.await` leaves torn/leaked state",
                        type_name,
                        mname,
                        fields.join(", ")
                    ),
                    fix_hint: "Guard the pre-`.await` mutation with a `Drop` guard (RAII) or split into explicit persisted checkpoints (Begin -> Effect -> Commit).".to_string(),
                });
            }

            // Pass D2: Async spawn/acquire before `.await`, published/registered only after `.await`
            if is_async && !cfg.async_unhanded_resources.is_empty() {
                let vars: Vec<String> = cfg.async_unhanded_resources.iter().cloned().collect();
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::AsyncAwaitCancelUnsafe,
                    patterns: Vec::new(),
                    language: Language::Rust,
                    file: file.to_string(),
                    line: cfg.first_await_hazard_line.unwrap_or(mline),
                    type_name: type_name.clone(),
                    method_name: Some(mname.clone()),
                    fields: vars.clone(),
                    summary: format!(
                        "async `{}::{}` spawns/acquires [{}] before `.await` and registers/publishes after `.await` — cancelling at `.await` can orphan the live resource",
                        type_name,
                        mname,
                        vars.join(", ")
                    ),
                    fix_hint: "Encode explicit startup handoff state (e.g., `StartupHandoff::Abandoned` on `Drop`) or register an abort guard before `.await`.".to_string(),
                });
            }
        }
    }

    // Emit Rule 4: Outer Stateful Enum triage (gated behind `--core` / `audit_outer_enums`,
    // and skipping enums already delegated to `--core` via `as_fsm_*`/`to_fsm_*` adapters)
    if options.audit_outer_enums {
        for (ename, einfo) in &enums {
            let delegated = enum_delegated_to_core.contains(ename);
            let fns: Vec<String> = enum_methods_or_fns
                .get(ename)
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

    // Build per-struct matrices & emit unified IMPLICIT_FSM (at most 1 per struct across
    // multi_flag / atomic_encoded / coupled_collections / barrier_drain) + ASYMMETRIC_CLEANUP
    for (sname, sinfo) in &structs {
        let Some(fmap) = field_tracks.get(sname) else {
            continue;
        };
        let methods = method_tracks.get(sname).cloned().unwrap_or_default();
        let has_drop = *has_drop_map.get(sname).unwrap_or(&false);
        let has_teardown = has_drop || methods.iter().any(|m| m.is_teardown);

        // FP Filter 3: Pure Serialize/Deserialize DTO with zero own mutating methods
        let has_own_mutating_method = methods
            .iter()
            .any(|m| !m.is_constructor && (!m.populates.is_empty() || !m.clears.is_empty()));
        if sinfo.is_serde_dto && !has_own_mutating_method && !sinfo.suppressed_clippy_bools {
            continue;
        }

        let relevant_fields: Vec<AstStateField> = fmap
            .values()
            .filter(|sf| {
                if matches!(sf.kind.as_str(), "option" | "collection" | "handle") {
                    sf.is_mutated()
                        || (sf.kind == "handle" && *is_future_driver.get(sname).unwrap_or(&false))
                } else {
                    sf.is_mutated() || is_lifecycle_bool_name(&sf.name)
                }
            })
            .cloned()
            .collect();

        let mutated_fields: Vec<&AstStateField> =
            relevant_fields.iter().filter(|f| f.is_mutated()).collect();

        // FP Filter 1: Struct already governed by an explicit enum/struct FSM field
        let governed_and_clean = sinfo.has_explicit_fsm_field
            && mutated_fields
                .iter()
                .filter(|f| f.kind == "bool" || f.kind == "atomic_bool")
                .count()
                < 2;

        // FP Filter 2: Pure RAII worker/server handle (`{stop/shutdown/tx, Option<JoinHandle>}` mutated only on teardown)
        let pure_raii_handle = is_pure_raii_worker_handle(&relevant_fields, &methods);

        let mut fsm_patterns: Vec<String> = Vec::new();
        let mut fsm_fields: BTreeMap<String, String> = BTreeMap::new();
        let mut fsm_notes: Vec<String> = Vec::new();
        let mut combo_states_opt: Option<u64> = None;

        // Pattern 1: multi_flag (coupled mutated bool/Option/collection/handle fields)
        if !governed_and_clean
            && !pure_raii_handle
            && (mutated_fields.len() >= 2
                || (sinfo.suppressed_clippy_bools
                    && !mutated_fields.is_empty()
                    && relevant_fields.len() >= 2))
        {
            let bits = mutated_fields.len().max(relevant_fields.len()).min(30) as u32;
            let combo_states = 1u64 << bits;
            combo_states_opt = Some(combo_states);
            fsm_patterns.push("multi_flag".to_string());
            for f in &relevant_fields {
                fsm_fields.insert(f.name.clone(), f.kind.clone());
            }
            fsm_notes.push(format!(
                "~{combo_states} implicit states across {} mutated fields{}",
                mutated_fields.len(),
                if sinfo.suppressed_clippy_bools {
                    " (with #[allow(clippy::struct_excessive_bools)])"
                } else {
                    ""
                }
            ));
        }

        // Pattern 2: atomic_encoded (AtomicU8/AtomicU16 + waiter/consts/CAS, bit-packed AtomicU64,
        // or flow-control credit/window counters)
        if !sinfo.has_explicit_fsm_field {
            let small_atomics: Vec<(String, String)> = sinfo
                .all_fields
                .iter()
                .filter(|(_, ty)| ty.contains("AtomicU8") || ty.contains("AtomicU16"))
                .map(|(n, ty)| (n.clone(), ty.clone()))
                .collect();
            let u64_atomics: Vec<(String, String)> = sinfo
                .all_fields
                .iter()
                .filter(|(n, ty)| {
                    (ty.contains("AtomicU64") || ty.contains("AtomicUsize"))
                        && !is_telemetry_or_cache_field(n)
                        && !is_pure_counter_name(n)
                })
                .map(|(n, ty)| (n.clone(), ty.clone()))
                .collect();
            let window_atomics: Vec<(String, String)> = sinfo
                .all_fields
                .iter()
                .filter(|(n, ty)| {
                    (ty.contains("AtomicU32") || ty.contains("AtomicU64") || ty.contains("AtomicU8"))
                        && is_window_or_credit_name(n)
                })
                .map(|(n, ty)| (n.clone(), ty.clone()))
                .collect();
            let has_waiter = has_sync_waiter_field(&sinfo.all_fields);
            let has_bool_atomic = sinfo.all_fields.values().any(|ty| ty.contains("AtomicBool"));
            let bit_packed = *struct_has_bit_packed_cas.get(sname).unwrap_or(&false);
            let has_cas_or_arith = *struct_has_atomic_cas_or_sub.get(sname).unwrap_or(&false);

            if !small_atomics.is_empty()
                && (has_waiter || !state_consts.is_empty() || has_cas_or_arith)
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
                fsm_notes.push("bit-packed AtomicU64 with shift + compare_exchange".to_string());
            } else if window_atomics.len() >= 2 && (has_bool_atomic || has_waiter) {
                fsm_patterns.push("atomic_encoded".to_string());
                for (n, ty) in window_atomics {
                    fsm_fields.insert(n, ty);
                }
                fsm_notes.push("atomic flow-control credit/window counters + close/waiter".to_string());
            }
        }

        // Pattern 3: coupled_collections (multiple non-telemetry collections with explicit lifecycle phase)
        if !sinfo.has_explicit_fsm_field {
            let collection_fields: Vec<(String, String)> = sinfo
                .all_fields
                .iter()
                .filter(|(n, ty)| !is_telemetry_or_cache_field(n) && is_collection_type(ty))
                .map(|(n, ty)| (n.clone(), ty.clone()))
                .collect();
            let has_phase_collection = collection_fields
                .iter()
                .any(|(n, _)| is_phase_collection_name(n));
            if collection_fields.len() >= 2 && has_phase_collection {
                fsm_patterns.push("coupled_collections".to_string());
                for (n, ty) in &collection_fields {
                    fsm_fields.insert(n.clone(), ty.clone());
                }
                fsm_notes.push(format!(
                    "{} coupled lifecycle collections",
                    collection_fields.len()
                ));
            }
        }

        // Pattern 4: barrier_drain (single atomic flag/counter + Notify/Condvar/Semaphore waiter)
        if !sinfo.has_explicit_fsm_field && !pure_raii_handle {
            let sync_waiters: Vec<(String, String)> = sinfo
                .all_fields
                .iter()
                .filter(|(_, ty)| is_sync_waiter_type(ty))
                .map(|(n, ty)| (n.clone(), ty.clone()))
                .collect();
            let barrier_atomics: Vec<(String, String)> = sinfo
                .all_fields
                .iter()
                .filter(|(n, ty)| {
                    (ty.contains("AtomicBool")
                        || ty.contains("AtomicU64")
                        || ty.contains("AtomicUsize")
                        || ty.contains("AtomicU32"))
                        && is_barrier_or_drain_flag_name(n)
                })
                .map(|(n, ty)| (n.clone(), ty.clone()))
                .collect();
            if !sync_waiters.is_empty() && !barrier_atomics.is_empty() {
                fsm_patterns.push("barrier_drain".to_string());
                for (n, ty) in barrier_atomics {
                    fsm_fields.insert(n, ty);
                }
                for (n, ty) in sync_waiters {
                    fsm_fields.insert(n, ty);
                }
                fsm_notes.push("atomic barrier / graceful-drain with waiter notification".to_string());
            }
        }

        if !fsm_patterns.is_empty() {
            let field_list: Vec<String> = fsm_fields
                .into_iter()
                .map(|(n, ty)| format!("{n}:{ty}"))
                .collect();
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::ImplicitFsm,
                patterns: fsm_patterns.clone(),
                language: Language::Rust,
                file: file.to_string(),
                line: sinfo.line,
                type_name: sname.clone(),
                method_name: None,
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

            if let Some(combo_states) = combo_states_opt.or_else(|| {
                if relevant_fields.len() >= 2 {
                    Some(1u64 << (relevant_fields.len().min(30) as u32))
                } else {
                    None
                }
            }) {
                report.matrices.push(TypeStateMatrix {
                    file: file.to_string(),
                    line: sinfo.line,
                    language: Language::Rust,
                    type_name: sname.clone(),
                    suppressed_clippy_bools: sinfo.suppressed_clippy_bools,
                    has_teardown_method: has_teardown,
                    state_fields: relevant_fields.clone(),
                    methods: methods.clone(),
                    combo_states,
                });
            }
        }

        // Pass B: Asymmetric Init/Teardown Cleanup
        let teardown_methods: Vec<&MethodFieldSummary> =
            methods.iter().filter(|m| m.is_teardown).collect();
        if !teardown_methods.is_empty() && !pure_raii_handle {
            let mut cleared_in_teardown: BTreeSet<String> = BTreeSet::new();
            for tm in &teardown_methods {
                cleared_in_teardown.extend(tm.clears.iter().cloned());
            }
            let populated_resources: Vec<String> = relevant_fields
                .iter()
                .filter(|f| {
                    matches!(f.kind.as_str(), "option" | "collection" | "handle")
                        && !f.populated_in.is_empty()
                })
                .map(|f| f.name.clone())
                .collect();

            if !populated_resources.is_empty() && !cleared_in_teardown.is_empty() {
                let uncleaned: Vec<String> = populated_resources
                    .into_iter()
                    .filter(|name| !cleared_in_teardown.contains(name))
                    .collect();
                if !uncleaned.is_empty() {
                    let td_names: Vec<&str> = teardown_methods
                        .iter()
                        .map(|m| m.method_name.as_str())
                        .collect();
                    report.findings.push(AstFinding {
                        severity: Severity::High,
                        kind: FindingKind::AsymmetricCleanup,
                        patterns: Vec::new(),
                        language: Language::Rust,
                        file: file.to_string(),
                        line: sinfo.line,
                        type_name: sname.clone(),
                        method_name: Some(td_names.join(",")),
                        fields: uncleaned.clone(),
                        summary: format!(
                            "struct `{sname}` teardown [{}] clears some fields but never releases populated resource(s) [{}]",
                            td_names.join(", "),
                            uncleaned.join(", ")
                        ),
                        fix_hint: "Clear/take/drain every populated handle or tracking map in Drop/cleanup paths to prevent resource leaks.".to_string(),
                    });
                }
            }
        }
    }
}

fn collect_prod_items<'a>(
    items: &'a [Item],
    structs: &mut BTreeMap<String, RustStructInfo>,
    enums: &mut BTreeMap<String, RustEnumInfo>,
    impls: &mut Vec<&'a ItemImpl>,
    free_fns: &mut Vec<&'a ItemFn>,
    state_consts: &mut BTreeSet<String>,
) {
    for item in items {
        match item {
            Item::Mod(m) => {
                if has_cfg_test(&m.attrs) {
                    continue;
                }
                if let Some((_, sub_items)) = &m.content {
                    collect_prod_items(sub_items, structs, enums, impls, free_fns, state_consts);
                }
            }
            Item::Const(c) => {
                if has_cfg_test(&c.attrs) {
                    continue;
                }
                let cname = c.ident.to_string();
                if is_state_const_name(&cname) {
                    state_consts.insert(cname);
                }
            }
            Item::Enum(e) => {
                if has_cfg_test(&e.attrs) {
                    continue;
                }
                let ename = e.ident.to_string();
                if is_state_enum_name(&ename) {
                    enums.insert(
                        ename,
                        RustEnumInfo {
                            line: e.ident.span().start().line,
                            variant_count: e.variants.len(),
                            is_serde_dto: has_serde_derive(&e.attrs),
                        },
                    );
                }
            }
            Item::Struct(s) => {
                if has_cfg_test(&s.attrs) {
                    continue;
                }
                let name = s.ident.to_string();
                if is_dto_or_config_name(&name) {
                    continue;
                }
                if let Fields::Named(named) = &s.fields {
                    let mut fields = BTreeMap::new();
                    let mut all_fields = BTreeMap::new();
                    let mut has_explicit_fsm_field = false;
                    for f in &named.named {
                        if let Some(ident) = &f.ident {
                            let fname = ident.to_string();
                            let fty = compact_type(&f.ty);
                            if is_explicit_fsm_field(&fname, &fty) {
                                has_explicit_fsm_field = true;
                            }
                            if let Some(kind) = classify_rust_field(&fname, &fty) {
                                fields.insert(fname.clone(), (fty.clone(), kind));
                            }
                            all_fields.insert(fname, fty);
                        }
                    }
                    if !all_fields.is_empty() {
                        structs.insert(
                            name,
                            RustStructInfo {
                                line: s.ident.span().start().line,
                                suppressed_clippy_bools: has_clippy_excessive_bools(&s.attrs),
                                is_serde_dto: has_serde_derive(&s.attrs),
                                has_explicit_fsm_field,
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

fn is_pure_raii_worker_handle(
    fields: &[AstStateField],
    methods: &[MethodFieldSummary],
) -> bool {
    if fields.is_empty() {
        return false;
    }
    let has_join = fields.iter().any(|f| {
        f.ty.contains("JoinHandle")
            || f.name.contains("worker")
            || f.name.contains("thread")
            || f.name.contains("join")
    });
    if !has_join {
        return false;
    }
    let all_raii_shape = fields.iter().all(|f| {
        f.ty.contains("JoinHandle")
            || f.ty.contains("Sender")
            || f.ty.contains("PathBuf")
            || f.name.contains("stop")
            || f.name.contains("shutdown")
            || f.name.contains("tx")
            || f.name.contains("join")
            || f.name.contains("worker")
            || f.name.contains("thread")
            || f.name.contains("socket")
    });
    if !all_raii_shape {
        return false;
    }
    // Mutated ONLY in constructor or teardown methods (never toggled back-and-forth during active life)
    methods.iter().all(|m| {
        m.is_constructor || m.is_teardown || (m.populates.is_empty() && m.clears.is_empty())
    })
}

fn is_explicit_fsm_field(name: &str, ty: &str) -> bool {
    let base = ty.rsplit("::").next().unwrap_or(ty);
    let base = base.split('<').next().unwrap_or(base);
    if (base.ends_with("Phase")
        || base.ends_with("Fsm")
        || base.ends_with("FsmState")
        || base.ends_with("StateMachine")
        || base.ends_with("LifecycleState"))
        && base.len() > 5
    {
        return true;
    }
    // Language-generic check: field named `phase`/`lifecycle`/`fsm`/`state` whose type is an
    // explicit domain enum/struct (not a bool, Atomic*, Option, primitive int, or collection).
    let lower = name.to_ascii_lowercase();
    let is_state_slot_name = matches!(lower.as_str(), "phase" | "lifecycle" | "fsm" | "state")
        || lower.ends_with("_phase")
        || lower.ends_with("_fsm");
    is_state_slot_name
        && !ty.contains("Atomic")
        && !ty.starts_with("Option<")
        && !is_collection_type(ty)
        && !matches!(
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
                | "String"
                | "Arc"
                | "Mutex"
                | "RwLock"
                | "Other"
        )
}

fn is_enum_transition_method(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(lower.as_str(), "next" | "step" | "advance" | "transition")
        || lower.starts_with("can_transition")
        || lower.starts_with("transition")
        || lower.starts_with("apply_")
        || lower.starts_with("validate_")
        || lower.starts_with("verify_")
        || lower.starts_with("evaluate_")
        || lower.starts_with("step_")
        || lower.starts_with("advance_")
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

fn is_state_enum_name(name: &str) -> bool {
    const SUFFIXES: &[&str] = &["State", "Phase", "Status", "Stage", "Lifecycle"];
    SUFFIXES
        .iter()
        .any(|suf| name.ends_with(suf) && name.len() > suf.len())
}

fn is_state_const_name(name: &str) -> bool {
    const SUFFIXES: &[&str] = &[
        "_PENDING", "_OK", "_ERR", "_ERROR", "_DONE", "_CLOSED", "_OPEN", "_RUNNING", "_STOPPED",
        "_STATE",
    ];
    SUFFIXES.iter().any(|s| name.ends_with(s))
}

fn is_transition_fn_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.starts_with("validate_")
        || lower.starts_with("verify_")
        || lower.starts_with("transition")
        || lower.starts_with("can_")
        || lower.starts_with("next_")
        || lower.starts_with("advance_")
        || lower.starts_with("apply_")
        || lower.starts_with("evaluate_")
        || lower.starts_with("step_")
}

fn is_pure_counter_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.ends_with("_hits")
        || lower.ends_with("_misses")
        || lower.ends_with("_bytes")
        || lower.ends_with("_fetched")
        || lower.ends_with("_fetches")
        || lower.ends_with("_loaded")
        || lower.ends_with("_count")
        || lower.ends_with("_total")
}

fn is_window_or_credit_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.contains("window")
        || lower.contains("credit")
        || lower.contains("budget")
        || lower.contains("permit")
        || lower.contains("halves")
        || lower.contains("inflight")
        || lower.contains("in_flight")
        || lower.contains("active_")
}

fn is_collection_type(ty: &str) -> bool {
    ty.contains("HashMap")
        || ty.contains("FxHashMap")
        || ty.contains("BTreeMap")
        || ty.contains("DashMap")
        || ty.contains("ConcurrentHashMap")
        || ty.contains("HashSet")
        || ty.contains("BTreeSet")
        || ty.contains("VecDeque")
}

fn is_phase_collection_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    const HINTS: &[&str] = &[
        "draining",
        "in_flight",
        "inflight",
        "pending",
        "cooldown",
        "active",
        "evicted",
        "queued",
        "waiting",
        "parked",
        "closing",
        "blocked",
        "stopped",
    ];
    HINTS.iter().any(|h| lower.contains(h))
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

fn is_barrier_or_drain_flag_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    const HINTS: &[&str] = &[
        "draining",
        "done",
        "closed",
        "shutdown",
        "in_flight",
        "inflight",
        "active_",
        "pending",
        "ready",
        "completed",
        "finished",
        "signaled",
    ];
    HINTS.iter().any(|h| lower.contains(h))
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

fn classify_rust_field(name: &str, ty: &str) -> Option<&'static str> {
    if is_telemetry_or_cache_field(name) {
        return None;
    }
    const STATIC_ATTRS: &[&str] = &[
        "is_dir",
        "is_file",
        "is_symlink",
        "is_read_only",
        "is_readonly",
        "is_root_device",
        "is_ephemeral",
        "is_executable",
        "is_hidden",
        "is_chunked",
        "is_websocket_upgrade",
    ];
    if STATIC_ATTRS.contains(&name) {
        return None;
    }
    if ty == "bool" {
        return Some("bool");
    }
    if ty.contains("AtomicBool") {
        return Some("atomic_bool");
    }
    if ty.contains("OnceLock") || ty.contains("OnceCell") {
        return Some("once_lock");
    }
    if is_collection_type(ty) {
        return Some("collection");
    }
    if ty.starts_with("Option<") && ty.ends_with('>') {
        let inner = &ty["Option<".len()..ty.len() - 1];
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

fn is_lifecycle_bool_name(name: &str) -> bool {
    const HINTS: &[&str] = &[
        "is_",
        "has_",
        "in_flight",
        "pending",
        "active",
        "draining",
        "drained",
        "closed",
        "closing",
        "stopped",
        "stopping",
        "started",
        "starting",
        "migrating",
        "fenced",
        "paused",
        "dirty",
        "flushed",
        "ready",
        "sealed",
        "attached",
        "detached",
        "committed",
        "aborted",
        "cancelled",
        "canceled",
        "shutdown",
        "terminating",
        "alive",
        "initialized",
        "mounted",
        "evicted",
        "failed",
        "finalized",
    ];
    HINTS.iter().any(|h| name.contains(h))
}

fn collect_referenced_type_prefixes(block: &Block) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    struct PrefixCollector<'a>(&'a mut BTreeSet<String>);
    impl<'ast> Visit<'ast> for PrefixCollector<'_> {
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
    PrefixCollector(&mut out).visit_block(block);
    out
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

struct MethodCfgAnalysis<'a> {
    known_fields: &'a BTreeMap<String, &'static str>,
    reads: BTreeSet<String>,
    populates: BTreeSet<String>,
    clears: BTreeSet<String>,
    await_points: usize,
    early_exits: usize,

    // Atomic encoding / bit-packing signals
    has_atomic_cas: bool,
    has_atomic_arithmetic: bool,
    has_bit_shift: bool,

    // Intra-procedural CFG tracking
    currently_mutated: BTreeSet<String>,
    mutated_before_await: BTreeSet<String>,
    early_return_torn_fields: BTreeSet<String>,
    first_tear_line: Option<usize>,
    await_cancel_torn_fields: BTreeSet<String>,
    first_await_hazard_line: Option<usize>,

    // Spawn/acquire -> await -> publish/register tracking
    spawned_before_await: BTreeSet<String>,
    async_unhanded_resources: BTreeSet<String>,
    seen_await: bool,

    // Future::poll driver `?` tracking
    has_close_or_terminate_call: bool,
    unguarded_driver_try: Option<(usize, String)>,
}

impl<'a> MethodCfgAnalysis<'a> {
    fn new(known_fields: &'a BTreeMap<String, &'static str>) -> Self {
        Self {
            known_fields,
            reads: BTreeSet::new(),
            populates: BTreeSet::new(),
            clears: BTreeSet::new(),
            await_points: 0,
            early_exits: 0,
            has_atomic_cas: false,
            has_atomic_arithmetic: false,
            has_bit_shift: false,
            currently_mutated: BTreeSet::new(),
            mutated_before_await: BTreeSet::new(),
            early_return_torn_fields: BTreeSet::new(),
            first_tear_line: None,
            await_cancel_torn_fields: BTreeSet::new(),
            first_await_hazard_line: None,
            spawned_before_await: BTreeSet::new(),
            async_unhanded_resources: BTreeSet::new(),
            seen_await: false,
            has_close_or_terminate_call: false,
            unguarded_driver_try: None,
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
                    if let Some(var_name) = extract_pat_ident(&local.pat)
                        && expr_looks_like_resource_spawn(&init.expr)
                    {
                        self.spawned_before_await.insert(var_name);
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
        if self.known_fields.contains_key(field) {
            self.populates.insert(field.to_string());
            self.currently_mutated.insert(field.to_string());
        }
    }

    fn record_clear(&mut self, field: &str, line: usize) {
        if self.known_fields.contains_key(field) {
            self.clears.insert(field.to_string());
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
                self.early_return_torn_fields.insert(f.clone());
            }
            if self.first_tear_line.is_none() {
                self.first_tear_line = Some(line);
            }
        }

        if !guarded_by_err_handler
            && self.unguarded_driver_try.is_none()
            && let Some(call_name) = extract_driver_call_name(&try_expr.expr)
        {
            self.unguarded_driver_try = Some((line, call_name));
        }
    }
}

struct StmtOrderVisitor<'a, 'b> {
    cfg: &'a mut MethodCfgAnalysis<'b>,
}

impl<'ast> Visit<'ast> for StmtOrderVisitor<'_, '_> {
    fn visit_expr_binary(&mut self, node: &'ast ExprBinary) {
        if matches!(node.op, BinOp::Shl(_) | BinOp::Shr(_)) {
            self.cfg.has_bit_shift = true;
        }
        visit::visit_expr_binary(self, node);
    }

    fn visit_expr_assign(&mut self, node: &'ast ExprAssign) {
        self.visit_expr(&node.right);

        if let Some(field) = extract_self_field(&node.left) {
            if expr_is_clear_value(&node.right) {
                self.cfg
                    .record_clear(&field, node.left.span().start().line);
            } else {
                self.cfg.record_populate(&field);
            }
        } else {
            self.visit_expr(&node.left);
        }
    }

    fn visit_expr_method_call(&mut self, node: &'ast ExprMethodCall) {
        let mname = node.method.to_string();
        let line = node.method.span().start().line;

        if matches!(
            mname.as_str(),
            "compare_exchange" | "compare_exchange_weak" | "fetch_update"
        ) {
            self.cfg.has_atomic_cas = true;
        }
        if matches!(mname.as_str(), "fetch_sub" | "fetch_add" | "swap") {
            self.cfg.has_atomic_arithmetic = true;
        }

        if matches!(
            mname.as_str(),
            "terminate" | "close" | "implicit_close" | "abort" | "shutdown" | "abandon_start"
        ) {
            self.cfg.has_close_or_terminate_call = true;
        }

        if self.cfg.seen_await
            && (mname.starts_with("publish")
                || mname.starts_with("register")
                || mname == "insert"
                || mname == "set"
                || mname == "mark_managed")
        {
            for arg in &node.args {
                for ident in collect_expr_idents(arg) {
                    if self.cfg.spawned_before_await.contains(&ident) {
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
                "take" | "remove" | "clear" | "drain" => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    self.cfg.record_clear(&field, line);
                    return;
                }
                "insert" | "replace" | "get_or_insert" | "get_or_insert_with" | "push"
                | "push_back" | "set" => {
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
                        self.cfg.record_clear(&field, line);
                    } else {
                        self.cfg.record_populate(&field);
                    }
                    return;
                }
                _ => {
                    self.cfg.record_read(&field);
                }
            }
        }

        visit::visit_expr_method_call(self, node);
    }

    fn visit_expr_field(&mut self, node: &'ast syn::ExprField) {
        if let Some(field) = extract_self_field(&Expr::Field(node.clone())) {
            self.cfg.record_read(&field);
        }
        visit::visit_expr_field(self, node);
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

fn extract_driver_call_name(expr: &Expr) -> Option<String> {
    if let Expr::MethodCall(mc) = expr {
        let m = mc.method.to_string();
        if m.starts_with("drive_") || m.starts_with("poll_") || m.starts_with("flush_") {
            return Some(m);
        }
    }
    None
}

fn extract_pat_ident(pat: &syn::Pat) -> Option<String> {
    match pat {
        syn::Pat::Ident(pi) => Some(pi.ident.to_string()),
        syn::Pat::Type(pt) => extract_pat_ident(&pt.pat),
        _ => None,
    }
}

fn expr_looks_like_resource_spawn(expr: &Expr) -> bool {
    let mut found = false;
    struct SpawnFinder<'a>(&'a mut bool);
    impl<'ast> Visit<'ast> for SpawnFinder<'_> {
        fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
            if let Expr::Path(p) = &*node.func
                && let Some(seg) = p.path.segments.last()
            {
                let name = seg.ident.to_string();
                if name.contains("spawn")
                    || name.contains("start_process")
                    || name.contains("open_session")
                {
                    *self.0 = true;
                }
            }
            visit::visit_expr_call(self, node);
        }
        fn visit_expr_method_call(&mut self, node: &'ast ExprMethodCall) {
            let name = node.method.to_string();
            if name == "spawn"
                || name.starts_with("spawn_")
                || name.starts_with("open_session")
                || name.starts_with("start_process")
            {
                *self.0 = true;
            }
            visit::visit_expr_method_call(self, node);
        }
    }
    SpawnFinder(&mut found).visit_expr(expr);
    found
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
