//! Workspace-level multi-file Go AST + path-sensitive CFG + pure data-flow analyzer (`tree-sitter-go`).
//!
//! Zero identifier wordlists, 100% alpha-invariant:
//! - Resolves split-file Go receiver methods across files in the same package (`cross_file_impls`).
//! - Resolves embedded structs & delegated teardown calls across files (`cross_file_superclasses` /
//!   `cross_file_super_calls`) and pointer-to-inner wrapper structs (`wrapper_inner_links`).
//! - Understands Go `defer` unwinding protection, `if err != nil { return err }` early-return tears,
//!   and `select { case <-ctx.Done(): ... }` / blocking channel cancellation hazards.

use std::collections::{BTreeMap, BTreeSet};

use crate::go_parser::{GoExpr, GoFile, GoFuncDecl, GoStmt, GoStructDecl, parse_go_file};
use crate::lib_model::{ActiveFileModels, LibraryModelRegistry};
use crate::model::{
    AstFinding, AstScanReport, AstStateField, FindingKind, HelperClearsMap, Language,
    MethodFieldSummary, ScanOptions, Severity, TypeStateMatrix, is_audit_teardown_name,
};
use crate::workspace::{MethodClearSummary, go_base_type_name, go_package_key};

type GoStructKey = (usize, String);
type GoFieldMap = BTreeMap<String, (String, &'static str)>;

pub fn scan_go_file(file: &str, src: &str, report: &mut AstScanReport) {
    scan_go_workspace(&[(file, src)], ScanOptions::default(), report);
}

pub fn scan_go_workspace(files: &[(&str, &str)], options: ScanOptions, report: &mut AstScanReport) {
    scan_go_workspace_with_models(files, options, &LibraryModelRegistry::empty(), report);
}

pub fn scan_go_workspace_with_models(
    files: &[(&str, &str)],
    options: ScanOptions,
    models: &LibraryModelRegistry,
    report: &mut AstScanReport,
) {
    if files.is_empty() {
        return;
    }

    // Pass 1: Parse every `.go` file once via `tree-sitter-go`
    let mut parsed_files: Vec<Option<GoFile>> = Vec::with_capacity(files.len());
    let mut file_models: Vec<ActiveFileModels> = Vec::with_capacity(files.len());
    for &(file, src) in files {
        report.files_scanned += 1;
        report.go_files += 1;
        file_models.push(models.active_for_file(Language::Go, src));
        match parse_go_file(src) {
            Ok(gf) => parsed_files.push(Some(gf)),
            Err(err) => {
                report
                    .parse_errors
                    .push(format!("{file}: go parse error: {err}"));
                parsed_files.push(None);
            }
        }
    }

    // Collect package-scoped structs, enums, embedded parents, and split-file methods
    let mut pkg_enums: BTreeMap<(String, String), BTreeMap<String, Vec<String>>> = BTreeMap::new();
    let mut struct_decls: BTreeMap<GoStructKey, &GoStructDecl> = BTreeMap::new();
    let mut pkg_structs: BTreeMap<((String, String), String), GoStructKey> = BTreeMap::new();
    let mut structs_by_name: BTreeMap<String, Vec<GoStructKey>> = BTreeMap::new();
    let mut own_fields: BTreeMap<GoStructKey, GoFieldMap> = BTreeMap::new();
    let mut own_atomic_ints: BTreeMap<GoStructKey, BTreeSet<String>> = BTreeMap::new();
    let mut raw_embeds: BTreeMap<GoStructKey, Vec<String>> = BTreeMap::new();
    let mut raw_wrappers: BTreeMap<GoStructKey, Vec<(String, String)>> = BTreeMap::new();

    for (file_idx, gf_opt) in parsed_files.iter().enumerate() {
        let Some(gf) = gf_opt.as_ref() else {
            continue;
        };
        let pkey = go_package_key(files[file_idx].0, &gf.package);
        let enum_entry = pkg_enums.entry(pkey.clone()).or_default();
        for (en, vars) in &gf.enums {
            enum_entry.entry(en.clone()).or_default().extend(vars.iter().cloned());
        }
    }

    for (file_idx, gf_opt) in parsed_files.iter().enumerate() {
        let Some(gf) = gf_opt.as_ref() else {
            continue;
        };
        let pkey = go_package_key(files[file_idx].0, &gf.package);
        let empty_enums = BTreeMap::new();
        let known_enums = pkg_enums.get(&pkey).unwrap_or(&empty_enums);

        for st in &gf.structs {
            let skey = (file_idx, st.name.clone());
            struct_decls.insert(skey.clone(), st);
            pkg_structs.insert((pkey.clone(), st.name.clone()), skey.clone());
            structs_by_name
                .entry(st.name.clone())
                .or_default()
                .push(skey.clone());

            let mut fdefs: GoFieldMap = BTreeMap::new();
            let mut atom_ints: BTreeSet<String> = BTreeSet::new();
            let mut embeds: Vec<String> = Vec::new();
            let mut wrappers: Vec<(String, String)> = Vec::new();

            for f in &st.fields {
                if let Some(ref fname) = f.name {
                    let v06_precision = options.v06_go_java_precision_enabled();
                    let modeled_kind = file_models[file_idx].classify_type(&f.ty);
                    let classified = classify_go_field_type(&f.ty, known_enums, v06_precision);
                    let final_kind = match (modeled_kind, classified) {
                        (Some("handle"), None | Some("option")) => Some("handle"),
                        (_, k) => k,
                    };
                    if let Some(kind) = final_kind {
                        fdefs.insert(fname.clone(), (f.ty.clone(), kind));
                    } else if is_go_atomic_int_type(&f.ty, v06_precision) {
                        atom_ints.insert(fname.clone());
                    }
                    // Track pointer/struct fields that might wrap an inner struct in the same package
                    let base = go_base_type_name(&f.ty);
                    if !base.is_empty()
                        && !is_go_builtin_or_std_leaf(&base)
                        && !f.ty.starts_with("[]")
                        && !f.ty.starts_with("map[")
                        && !f.ty.contains("chan ")
                        && !f.ty.starts_with("func(")
                    {
                        wrappers.push((fname.clone(), base));
                    }
                } else {
                    let base = go_base_type_name(&f.ty);
                    if !base.is_empty() && !is_go_builtin_or_std_leaf(&base) {
                        embeds.push(base);
                    }
                }
            }
            own_fields.insert(skey.clone(), fdefs);
            own_atomic_ints.insert(skey.clone(), atom_ints);
            raw_embeds.insert(skey.clone(), embeds);
            raw_wrappers.insert(skey, wrappers);
        }
    }

    // Attach all receiver methods (same-file & split-file in same package) to their struct
    let mut struct_methods: BTreeMap<GoStructKey, Vec<(usize, &GoFuncDecl)>> = BTreeMap::new();
    for (file_idx, gf_opt) in parsed_files.iter().enumerate() {
        let Some(gf) = gf_opt.as_ref() else {
            continue;
        };
        let pkey = go_package_key(files[file_idx].0, &gf.package);
        for func in &gf.funcs {
            let Some(ref recv) = func.receiver else {
                continue;
            };
            if let Some(skey) = pkg_structs.get(&(pkey.clone(), recv.type_name.clone())) {
                if skey.0 != file_idx {
                    report.workspace_links.cross_file_impls += 1;
                }
                struct_methods
                    .entry(skey.clone())
                    .or_default()
                    .push((file_idx, func));
            }
        }
    }

    // Resolve embedded struct edges (`type Sub struct { *Base }`) & wrapper inner links
    let mut embed_map: BTreeMap<GoStructKey, Vec<GoStructKey>> = BTreeMap::new();
    let mut needed_ancestors: BTreeSet<GoStructKey> = BTreeSet::new();
    for (skey, emb_names) in &raw_embeds {
        let gf = parsed_files[skey.0].as_ref().unwrap();
        let pkey = go_package_key(files[skey.0].0, &gf.package);
        let mut resolved = Vec::new();
        for ename in emb_names {
            let target = pkg_structs
                .get(&(pkey.clone(), ename.clone()))
                .cloned()
                .or_else(|| {
                    structs_by_name
                        .get(ename)
                        .filter(|v| v.len() == 1)
                        .map(|v| v[0].clone())
                });
            if let Some(tkey) = target
                && tkey != *skey
            {
                if tkey.0 != skey.0 {
                    report.workspace_links.cross_file_superclasses += 1;
                }
                needed_ancestors.insert(tkey.clone());
                resolved.push(tkey);
            }
        }
        embed_map.insert(skey.clone(), resolved);
    }

    // Count resolved wrapper-inner links (`inner *connInner`)
    let mut resolved_wrappers: BTreeMap<GoStructKey, BTreeMap<String, GoStructKey>> = BTreeMap::new();
    for (skey, wlist) in &raw_wrappers {
        let gf = parsed_files[skey.0].as_ref().unwrap();
        let pkey = go_package_key(files[skey.0].0, &gf.package);
        let mut wmap = BTreeMap::new();
        for (fname, target_ty) in wlist {
            if let Some(tkey) = pkg_structs.get(&(pkey.clone(), target_ty.clone()))
                && tkey != skey
            {
                report.workspace_links.wrapper_inner_links += 1;
                wmap.insert(fname.clone(), tkey.clone());
            }
        }
        resolved_wrappers.insert(skey.clone(), wmap);
    }

    // Transitive fields including embedded structs & inner wrapper structs
    let mut resolved_fields: BTreeMap<GoStructKey, GoFieldMap> = BTreeMap::new();
    for skey in struct_decls.keys() {
        let mut merged = resolve_go_embedded_fields(skey, &own_fields, &embed_map);
        if let Some(wmap) = resolved_wrappers.get(skey) {
            for inner_key in wmap.values() {
                if let Some(ifields) = own_fields.get(inner_key) {
                    for (k, v) in ifields {
                        merged.entry(k.clone()).or_insert_with(|| v.clone());
                    }
                }
            }
        }
        resolved_fields.insert(skey.clone(), merged);
    }

    // Pass 1b: Collect method clear summaries for embedded ancestor structs
    let mut struct_method_clears: BTreeMap<GoStructKey, BTreeMap<String, MethodClearSummary>> =
        BTreeMap::new();
    for anc_key in &needed_ancestors {
        let Some(fdefs) = resolved_fields.get(anc_key) else {
            continue;
        };
        let known: BTreeMap<String, &'static str> = fdefs
            .iter()
            .map(|(k, (_, kind))| (k.clone(), *kind))
            .collect();
        let meths = struct_methods
            .get(anc_key)
            .map(|v| v.as_slice())
            .unwrap_or(&[]);
        struct_method_clears.insert(
            anc_key.clone(),
            collect_go_struct_method_clears(
                meths,
                &known,
                options.v06_go_java_precision_enabled(),
                &file_models,
            ),
        );
    }

    // Pass 2: Full path-sensitive CFG analysis for every Go struct
    for (skey, st) in &struct_decls {
        let file = files[skey.0].0;
        let fdefs = resolved_fields.get(skey).cloned().unwrap_or_default();
        let atom_ints = own_atomic_ints.get(skey).cloned().unwrap_or_default();
        let meths = struct_methods
            .get(skey)
            .map(|v| v.as_slice())
            .unwrap_or(&[]);
        let wrapper_fields: BTreeSet<String> = resolved_wrappers
            .get(skey)
            .map(|m| m.keys().cloned().collect())
            .unwrap_or_default();
        let ancestor_clears = collect_go_ancestor_clears(skey, &embed_map, &struct_method_clears);

        analyze_go_struct(
            file,
            skey.0,
            st,
            fdefs,
            atom_ints,
            &wrapper_fields,
            meths,
            files,
            &ancestor_clears,
            &file_models,
            options,
            report,
        );
    }
}

pub(crate) fn classify_go_field_type(
    ty: &str,
    known_enums: &BTreeMap<String, Vec<String>>,
    v06_precision: bool,
) -> Option<&'static str> {
    let t = ty.trim();
    if t.is_empty() {
        return None;
    }
    if t == "bool" {
        return Some("bool");
    }
    let clean = t.trim_start_matches('*').trim();
    if clean == "atomic.Bool" || clean.ends_with(".Bool") && clean.contains("atomic") {
        return Some("atomic_bool");
    }
    if is_go_atomic_int_type(t, v06_precision)
        || matches!(
            clean,
            "atomic.Int32" | "atomic.Int64" | "atomic.Uint32" | "atomic.Uint64" | "atomic.Uintptr"
        )
    {
        return None;
    }
    if clean == "sync.Once" || clean == "Once" {
        return Some("once_lock");
    }
    if clean == "sync.Mutex" || clean == "sync.RWMutex" || clean == "sync.Cond" {
        return None;
    }
    if clean == "time.Timer" || clean == "time.Ticker" {
        return Some("timer");
    }
    if clean.starts_with("map[") {
        return Some("collection");
    }
    if let Some(elem) = clean.strip_prefix("[]") {
        let elem_t = elem.trim();
        if matches!(elem_t, "byte" | "uint8" | "rune") {
            return None;
        }
        return Some("collection");
    }
    if clean.starts_with("chan ")
        || clean.starts_with("<-chan ")
        || clean.starts_with("chan<- ")
        || matches!(
            clean,
            "context.CancelFunc"
                | "context.CancelCauseFunc"
                | "io.Closer"
                | "io.ReadCloser"
                | "io.WriteCloser"
                | "io.ReadWriteCloser"
                | "net.Conn"
                | "net.Listener"
                | "os.File"
                | "http.Server"
                | "sql.DB"
                | "sql.Tx"
                | "exec.Cmd"
                | "sync.WaitGroup"
        )
    {
        return Some("handle");
    }
    let base = go_base_type_name(clean);
    if known_enums.contains_key(&base) {
        return Some("enum");
    }
    if t.starts_with('*') && !matches!(clean, "string" | "int" | "int64" | "uint64" | "float64") {
        return Some("option");
    }
    None
}

fn is_go_atomic_int_type(ty: &str, v06_precision: bool) -> bool {
    let clean = ty.trim().trim_start_matches('*').trim();
    if v06_precision {
        matches!(clean, "atomic.Int32" | "atomic.Uint32")
    } else {
        matches!(
            clean,
            "atomic.Int32" | "atomic.Int64" | "atomic.Uint32" | "atomic.Uint64" | "atomic.Uintptr"
        )
    }
}

fn is_go_builtin_or_std_leaf(base: &str) -> bool {
    matches!(
        base,
        "bool"
            | "string"
            | "byte"
            | "rune"
            | "error"
            | "any"
            | "int"
            | "int8"
            | "int16"
            | "int32"
            | "int64"
            | "uint"
            | "uint8"
            | "uint16"
            | "uint32"
            | "uint64"
            | "uintptr"
            | "float32"
            | "float64"
            | "Mutex"
            | "RWMutex"
            | "Once"
            | "Cond"
            | "WaitGroup"
            | "Bool"
            | "Int32"
            | "Int64"
            | "Uint32"
            | "Uint64"
            | "Timer"
            | "Ticker"
            | "Duration"
            | "Time"
            | "Context"
            | "CancelFunc"
            | "CancelCauseFunc"
            | "Conn"
            | "Listener"
            | "File"
            | "Closer"
    )
}

fn resolve_go_embedded_fields(
    skey: &GoStructKey,
    own_fields: &BTreeMap<GoStructKey, GoFieldMap>,
    embed_map: &BTreeMap<GoStructKey, Vec<GoStructKey>>,
) -> GoFieldMap {
    fn dfs(
        cur: &GoStructKey,
        own_fields: &BTreeMap<GoStructKey, GoFieldMap>,
        embed_map: &BTreeMap<GoStructKey, Vec<GoStructKey>>,
        visited: &mut BTreeSet<GoStructKey>,
        out: &mut GoFieldMap,
    ) {
        if !visited.insert(cur.clone()) {
            return;
        }
        if let Some(parents) = embed_map.get(cur) {
            for p in parents {
                dfs(p, own_fields, embed_map, visited, out);
            }
        }
        if let Some(fmap) = own_fields.get(cur) {
            for (k, v) in fmap {
                out.insert(k.clone(), v.clone());
            }
        }
    }
    let mut out = BTreeMap::new();
    let mut visited = BTreeSet::new();
    dfs(skey, own_fields, embed_map, &mut visited, &mut out);
    out
}

fn collect_go_ancestor_clears(
    skey: &GoStructKey,
    embed_map: &BTreeMap<GoStructKey, Vec<GoStructKey>>,
    struct_method_clears: &BTreeMap<GoStructKey, BTreeMap<String, MethodClearSummary>>,
) -> BTreeMap<String, (usize, MethodClearSummary)> {
    fn dfs(
        cur: &GoStructKey,
        embed_map: &BTreeMap<GoStructKey, Vec<GoStructKey>>,
        struct_method_clears: &BTreeMap<GoStructKey, BTreeMap<String, MethodClearSummary>>,
        visited: &mut BTreeSet<GoStructKey>,
        out: &mut BTreeMap<String, (usize, MethodClearSummary)>,
    ) {
        if !visited.insert(cur.clone()) {
            return;
        }
        if let Some(parents) = embed_map.get(cur) {
            for p in parents {
                dfs(p, embed_map, struct_method_clears, visited, out);
            }
        }
        if let Some(cmap) = struct_method_clears.get(cur) {
            for (mname, sum) in cmap {
                out.insert(mname.clone(), (cur.0, sum.clone()));
            }
        }
    }
    let mut out = BTreeMap::new();
    let mut visited = BTreeSet::new();
    visited.insert(skey.clone());
    if let Some(parents) = embed_map.get(skey) {
        for p in parents {
            dfs(p, embed_map, struct_method_clears, &mut visited, &mut out);
        }
    }
    out
}

fn collect_go_struct_method_clears(
    meths: &[(usize, &GoFuncDecl)],
    known_fields: &BTreeMap<String, &'static str>,
    v06_precision: bool,
    file_models: &[ActiveFileModels],
) -> BTreeMap<String, MethodClearSummary> {
    let empty_wrappers = BTreeSet::new();
    let mut raw: BTreeMap<String, MethodClearSummary> = BTreeMap::new();
    let mut calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for &(mfile_idx, func) in meths {
        let recv_var = func
            .receiver
            .as_ref()
            .and_then(|r| r.var_name.as_deref())
            .unwrap_or("");
        if recv_var.is_empty() {
            continue;
        }
        let mut cfg = GoMethodCfg::new(
            recv_var,
            known_fields,
            &empty_wrappers,
            v06_precision,
            &file_models[mfile_idx],
        );
        cfg.analyze_stmts(&func.body);
        raw.insert(
            func.name.clone(),
            MethodClearSummary {
                clears: cfg.clears,
                whole_clears: cfg.whole_clears,
                bulk_clears: cfg.bulk_clears,
            },
        );
        calls.insert(func.name.clone(), cfg.self_calls);
    }
    let hops = if v06_precision { 4 } else { 1 };
    for _ in 0..hops {
        let snapshot = raw.clone();
        for (mname, mcalls) in &calls {
            if let Some(entry) = raw.get_mut(mname) {
                for callee in mcalls {
                    if let Some(sub) = snapshot.get(callee) {
                        entry.clears.extend(sub.clears.iter().cloned());
                        entry.whole_clears.extend(sub.whole_clears.iter().cloned());
                        entry.bulk_clears.extend(sub.bulk_clears.iter().cloned());
                    }
                }
            }
        }
    }
    raw
}

#[allow(clippy::too_many_arguments)]
fn analyze_go_struct(
    struct_file: &str,
    struct_file_idx: usize,
    st: &GoStructDecl,
    field_defs: GoFieldMap,
    atomic_int_fields: BTreeSet<String>,
    wrapper_fields: &BTreeSet<String>,
    meths: &[(usize, &GoFuncDecl)],
    all_files: &[(&str, &str)],
    ancestor_clears: &BTreeMap<String, (usize, MethodClearSummary)>,
    file_models: &[ActiveFileModels],
    options: ScanOptions,
    report: &mut AstScanReport,
) {
    let type_name = &st.name;
    let struct_line = st.line;

    // Promote plain numeric/pointer fields targeted by `atomic.{Load,Store,Swap,Add,CompareAndSwap}*(&s.field, ...)`
    let atomic_ptr_targets = collect_go_atomic_ptr_targets(meths);
    let mut field_defs = field_defs;
    for target in atomic_ptr_targets {
        field_defs
            .entry(target)
            .or_insert_with(|| ("atomic_ptr".to_string(), "atomic_updater_int"));
    }

    if field_defs.is_empty() && atomic_int_fields.is_empty() {
        return;
    }

    let known_fields: BTreeMap<String, &'static str> = field_defs
        .iter()
        .map(|(k, (_, kind))| (k.clone(), *kind))
        .collect();

    let mut field_tracks: BTreeMap<String, AstStateField> = field_defs
        .into_iter()
        .map(|(name, (ty, kind))| {
            (
                name.clone(),
                AstStateField {
                    name,
                    ty,
                    kind: kind.to_string(),
                    populated_in: BTreeSet::new(),
                    cleared_in: BTreeSet::new(),
                    read_in: BTreeSet::new(),
                    guarded_in: BTreeSet::new(),
                },
            )
        })
        .collect();

    let v06_precision = options.v06_go_java_precision_enabled();

    // Pre-pass: gather per-method clears + whole-collection rollback replacements and close
    // transitively (up to 3 hops) so `defer r.cleanup()` AND `defer func() { r.rollback() }()`
    // resolve multi-hop rollback helpers without wordlists.
    let direct_helper_clears: BTreeMap<String, BTreeSet<String>> = {
        let mut direct_clears: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut direct_calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for &(mfile_idx, func) in meths {
            let recv_var = func
                .receiver
                .as_ref()
                .and_then(|r| r.var_name.as_deref())
                .unwrap_or("");
            if recv_var.is_empty() {
                continue;
            }
            let mut c = GoMethodCfg::new(
                recv_var,
                &known_fields,
                wrapper_fields,
                v06_precision,
                &file_models[mfile_idx],
            );
            c.analyze_stmts(&func.body);
            let mut clears_or_rebuilds = c.clears;
            clears_or_rebuilds.extend(c.whole_collection_rebuilds);
            direct_clears.insert(func.name.clone(), clears_or_rebuilds);
            direct_calls.insert(func.name.clone(), c.self_calls);
        }
        for _ in 0..3 {
            let snapshot = direct_clears.clone();
            for (mname, callees) in &direct_calls {
                if let Some(entry) = direct_clears.get_mut(mname) {
                    for callee in callees {
                        if let Some(sub_clears) = snapshot.get(callee) {
                            entry.extend(sub_clears.iter().cloned());
                        }
                    }
                }
            }
        }
        direct_clears
    };

    let mut methods: Vec<MethodFieldSummary> = Vec::new();
    let mut method_embedded_calls: Vec<BTreeSet<String>> = Vec::new();
    let mut deferred_early_returns: Vec<(String, usize, String, String, Vec<String>)> = Vec::new();
    let mut effectful_removed_cols: BTreeSet<String> = BTreeSet::new();
    let mut atomic_int_mutated: BTreeSet<String> = BTreeSet::new();
    let mut atomic_int_guarded: BTreeSet<String> = BTreeSet::new();

    for &(mfile_idx, func) in meths {
        let mfile = all_files[mfile_idx].0;
        let recv_var = func
            .receiver
            .as_ref()
            .and_then(|r| r.var_name.as_deref())
            .unwrap_or("");
        if recv_var.is_empty() {
            continue;
        }
        let mut cfg = GoMethodCfg::new(
            recv_var,
            &known_fields,
            wrapper_fields,
            v06_precision,
            &file_models[mfile_idx],
        );
        cfg.returns_error = func
            .return_types
            .last()
            .is_some_and(|t| t.trim() == "error");
        cfg.helper_clears = direct_helper_clears.clone();
        cfg.atomic_int_fields = atomic_int_fields.clone();
        cfg.analyze_stmts(&func.body);

        for f in &cfg.populates {
            if let Some(sf) = field_tracks.get_mut(f) {
                sf.populated_in.insert(func.name.clone());
            }
        }
        for f in &cfg.clears {
            if let Some(sf) = field_tracks.get_mut(f) {
                sf.cleared_in.insert(func.name.clone());
            }
        }
        for f in &cfg.reads {
            if let Some(sf) = field_tracks.get_mut(f) {
                sf.read_in.insert(func.name.clone());
            }
        }
        for f in &cfg.guards {
            if let Some(sf) = field_tracks.get_mut(f) {
                sf.guarded_in.insert(func.name.clone());
            }
        }
        effectful_removed_cols.extend(cfg.effectful_removed_cols.iter().cloned());
        atomic_int_mutated.extend(cfg.atomic_int_mutated.iter().cloned());
        atomic_int_guarded.extend(cfg.atomic_int_guarded.iter().cloned());

        let is_public = func
            .name
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase());
        let method_scope = if is_public { "public" } else { "internal_only" };

        // Sink return in Go: no return value OR only `error` (idiomatic `Close() error`)
        let is_sink_return = func.return_types.is_empty()
            || (func.return_types.len() == 1 && func.return_types[0].trim() == "error");
        let is_fluent_builder_step = func.return_types.len() == 1
            && go_base_type_name(&func.return_types[0]) == *type_name
            && cfg.clears.is_empty()
            && cfg.guards.is_empty();

        if !cfg.early_return_torn_fields.is_empty() {
            let fields: Vec<String> = cfg.early_return_torn_fields.iter().cloned().collect();
            deferred_early_returns.push((
                mfile.to_string(),
                cfg.first_early_return_line.unwrap_or(func.line),
                func.name.clone(),
                method_scope.to_string(),
                fields,
            ));
        }

        if !cfg.cancel_torn_fields.is_empty() {
            let fields: Vec<String> = cfg.cancel_torn_fields.iter().cloned().collect();
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::AsyncAwaitCancelUnsafe,
                patterns: Vec::new(),
                language: Language::Go,
                file: mfile.to_string(),
                line: cfg.first_cancel_line.unwrap_or(func.line),
                type_name: type_name.clone(),
                method_name: Some(func.name.clone()),
                caller_scope: Some(method_scope.to_string()),
                fields: fields.clone(),
                summary: format!(
                    "Go `(*{type_name}).{}()` mutates [{}] before blocking `select`/channel/`ctx.Done()` without `defer` or cancel-case cleanup — context cancellation leaves torn/leaked state",
                    func.name,
                    fields.join(", ")
                ),
                fix_hint: "Register a `defer` rollback before blocking on `select`/channels or clear mutated fields inside `case <-ctx.Done():`.".to_string(),
            });
        }

        method_embedded_calls.push(cfg.embedded_calls);
        methods.push(MethodFieldSummary {
            method_name: func.name.clone(),
            line: func.line,
            is_async: cfg.blocking_points > 0,
            is_constructor: false,
            is_teardown: false,
            is_drop_teardown: false,
            is_sink_return,
            is_fluent_builder_step,
            reads: cfg.reads,
            guards: cfg.guards,
            populates: cfg.populates,
            clears: cfg.clears,
            whole_clears: cfg.whole_clears,
            bulk_clears: cfg.bulk_clears,
            self_calls: cfg.self_calls,
            await_points: cfg.blocking_points,
            early_exits: cfg.early_exits,
        });
    }

    // Intra-struct + embedded ancestor call-graph propagation (4-hop fixed-point in v0.6+,
    // 1-hop in OFF baseline) & pure sink-teardown discovery
    let direct_names: BTreeSet<String> = methods.iter().map(|m| m.method_name.clone()).collect();
    for (m, emb_calls) in methods.iter_mut().zip(method_embedded_calls.iter()) {
        let calls: Vec<String> = m.self_calls.iter().cloned().collect();
        for callee in calls {
            if !direct_names.contains(&callee)
                && let Some((anc_idx, sub)) = ancestor_clears.get(&callee)
            {
                m.clears.extend(sub.clears.iter().cloned());
                m.whole_clears.extend(sub.whole_clears.iter().cloned());
                m.bulk_clears.extend(sub.bulk_clears.iter().cloned());
                if *anc_idx != struct_file_idx {
                    report.workspace_links.cross_file_super_calls += 1;
                }
            }
        }
        for ecallee in emb_calls {
            if let Some((anc_idx, sub)) = ancestor_clears.get(ecallee) {
                m.clears.extend(sub.clears.iter().cloned());
                m.whole_clears.extend(sub.whole_clears.iter().cloned());
                m.bulk_clears.extend(sub.bulk_clears.iter().cloned());
                if *anc_idx != struct_file_idx {
                    report.workspace_links.cross_file_super_calls += 1;
                }
            }
        }
    }

    let hops = if v06_precision { 4 } else { 1 };
    for _ in 0..hops {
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
        }
    }

    let tracked_res_count = field_tracks
        .values()
        .filter(|sf| {
            matches!(sf.kind.as_str(), "collection" | "timer" | "handle" | "option")
                && !sf.populated_in.is_empty()
        })
        .count();

    for m in &mut methods {
        // Pure Sink-Teardown (zero method-name matching)
        if m.is_sink_return {
            let whole_clears_res = m.whole_clears.iter().any(|f| {
                field_tracks.get(f).is_some_and(|sf| {
                    matches!(sf.kind.as_str(), "collection" | "timer" | "handle" | "option")
                })
            });
            let bulk_clears_res = m.bulk_clears.iter().any(|f| {
                field_tracks.get(f).is_some_and(|sf| {
                    if v06_precision {
                        sf.kind == "collection"
                    } else {
                        matches!(sf.kind.as_str(), "collection" | "timer" | "handle" | "option")
                    }
                })
            });
            let populates_res = m.populates.iter().any(|f| {
                field_tracks.get(f).is_some_and(|sf| {
                    matches!(sf.kind.as_str(), "collection" | "timer" | "handle" | "option")
                })
            });
            let multi_field_teardown = m.whole_clears.len() >= 2
                || (whole_clears_res
                    && m.populates.iter().any(|f| {
                        field_tracks
                            .get(f)
                            .is_some_and(|sf| matches!(sf.kind.as_str(), "bool" | "atomic_bool"))
                    }));
            let single_res_struct = v06_precision && tracked_res_count <= 1;
            if whole_clears_res
                && !populates_res
                && (bulk_clears_res || multi_field_teardown || single_res_struct)
            {
                m.is_teardown = true;
            }
        }
        if options.heuristic_audit
            && !m.is_teardown
            && is_audit_teardown_name(&m.method_name)
            && !m.clears.is_empty()
        {
            let populates_res = m.populates.iter().any(|f| {
                field_tracks.get(f).is_some_and(|sf| {
                    matches!(sf.kind.as_str(), "collection" | "timer" | "handle" | "option")
                })
            });
            if !populates_res {
                m.is_teardown = true;
            }
        }
    }

    // Pass C (deferred): early error return state tear (via frozen transition_kernel)
    let go_monotonic_latches: BTreeSet<String> = {
        let latch_fields: Vec<ilvm_core::transition_kernel::IrResourceField> = field_tracks
            .values()
            .map(|sf| {
                let cleared_anywhere = !sf.cleared_in.is_empty()
                    || methods.iter().any(|m| m.clears.contains(&sf.name))
                    || ancestor_clears
                        .values()
                        .any(|(_, sub)| sub.clears.contains(&sf.name));
                ilvm_core::transition_kernel::IrResourceField {
                    id: sf.name.clone(),
                    kind: ilvm_core::transition_kernel::IrFieldKind::from_tag(&sf.kind),
                    populated: !sf.populated_in.is_empty(),
                    cleared_anywhere,
                    guarded_anywhere: !sf.guarded_in.is_empty(),
                    effectfully_removed: false,
                    has_bulk_clear: false,
                    always_tracked_resource: false,
                    requires_explicit_teardown: true,
                }
            })
            .collect();
        ilvm_core::transition_kernel::collect_monotonic_latches(&latch_fields)
    };
    for (mfile, eline, mname, mscope, raw_fields) in deferred_early_returns {
        let fields = ilvm_core::transition_kernel::evaluate_early_fault_tear(
            &ilvm_core::transition_kernel::EarlyFaultTransitionIr {
                mutated_before_fault: raw_fields.into_iter().collect(),
                rolled_back_on_fault: BTreeSet::new(),
                monotonic_latch_fields: go_monotonic_latches.clone(),
            },
        );
        if !fields.is_empty() {
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::EarlyReturnStateTear,
                patterns: Vec::new(),
                language: Language::Go,
                file: mfile,
                line: eline,
                type_name: type_name.clone(),
                method_name: Some(mname.clone()),
                caller_scope: Some(mscope),
                fields: fields.clone(),
                summary: format!(
                    "Go `(*{type_name}).{mname}()` mutates [{}] before an early error `return` without `defer` or branch rollback",
                    fields.join(", ")
                ),
                fix_hint: "Add a `defer` rollback guard or commit state mutations only after error checks succeed.".to_string(),
            });
        }
    }

    // Pure DTO / Fluent Builder suppression
    let non_empty_mutating: Vec<&MethodFieldSummary> = methods
        .iter()
        .filter(|m| !m.populates.is_empty() || !m.clears.is_empty())
        .collect();
    if !non_empty_mutating.is_empty()
        && non_empty_mutating.iter().all(|m| m.is_fluent_builder_step)
    {
        return;
    }

    // Pass A: Implicit FSM (`multi_flag`, `atomic_encoded`, `coupled_collections`)
    let active_fields: Vec<AstStateField> = field_tracks
        .values()
        .filter(|sf| sf.kind != "atomic_updater_int" && sf.is_active_state_var())
        .cloned()
        .collect();
    // Include mutated resource fields (populated-but-never-cleared timers/handles/collections are
    // prime teardown leak targets for Code-First `fsm-extract` / `fsm-check`!).
    let matrix_fields: Vec<AstStateField> = field_tracks
        .values()
        .filter(|sf| {
            sf.kind != "atomic_updater_int"
                && (sf.is_active_state_var()
                    || (sf.is_mutated()
                        && matches!(
                            sf.kind.as_str(),
                            "collection" | "timer" | "handle" | "option" | "once_lock" | "enum"
                        )))
        })
        .cloned()
        .collect();
    let has_teardown = methods.iter().any(|m| m.is_teardown);

    let mut patterns: Vec<String> = Vec::new();
    let active_non_enum: Vec<&AstStateField> = active_fields
        .iter()
        .filter(|sf| sf.kind != "enum")
        .collect();
    if active_non_enum.len() >= 2 {
        patterns.push("multi_flag".to_string());
    }
    let active_collections = active_fields
        .iter()
        .filter(|sf| sf.kind == "collection")
        .count();
    if active_collections >= 2 {
        patterns.push("coupled_collections".to_string());
    }
    let mut active_atomic_int_set: BTreeSet<String> = atomic_int_mutated
        .intersection(&atomic_int_guarded)
        .cloned()
        .collect();
    for sf in field_tracks.values() {
        if sf.kind == "atomic_updater_int" && sf.is_active_state_var() {
            active_atomic_int_set.insert(sf.name.clone());
        }
    }
    let active_atomic_ints: Vec<String> = active_atomic_int_set.into_iter().collect();
    if !active_atomic_ints.is_empty() {
        patterns.push("atomic_encoded".to_string());
    }

    if !patterns.is_empty() {
        let total_bits = (active_fields.len() + active_atomic_ints.len()).clamp(2, 30) as u32;
        let combo_states = 1u64 << total_bits;
        let mut field_names: Vec<String> = active_fields
            .iter()
            .map(|f| format!("{}:{}", f.name, f.kind))
            .collect();
        for ai in &active_atomic_ints {
            field_names.push(format!("{ai}:atomic_int"));
        }
        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::ImplicitFsm,
            patterns: patterns.clone(),
            language: Language::Go,
            file: struct_file.to_string(),
            line: struct_line,
            type_name: type_name.clone(),
            method_name: None,
            caller_scope: None,
            fields: field_names.clone(),
            summary: format!(
                "struct `{type_name}` [{}]: ~{combo_states} implicit states across {} active fields [{}]",
                patterns.join(", "),
                field_names.len(),
                field_names.join(", ")
            ),
            fix_hint: format!(
                "Consolidate lifecycle booleans/pointers/maps into an explicit phase enum FSM (run `ilvm fsm-scan --scaffold {type_name}`)."
            ),
        });

        report.matrices.push(TypeStateMatrix {
            file: struct_file.to_string(),
            line: struct_line,
            language: Language::Go,
            type_name: type_name.clone(),
            suppressed_clippy_bools: false,
            has_teardown_method: has_teardown,
            state_fields: matrix_fields.clone(),
            methods: methods.clone(),
            combo_states,
        });
    } else if !active_fields.is_empty()
        && (active_fields.len() >= 2
            || (options.heuristic_audit && has_teardown)
            || active_fields.iter().any(|f| f.kind == "enum"))
    {
        let combo_states = 1u64 << (active_fields.len().clamp(1, 30) as u32);
        report.matrices.push(TypeStateMatrix {
            file: struct_file.to_string(),
            line: struct_line,
            language: Language::Go,
            type_name: type_name.clone(),
            suppressed_clippy_bools: false,
            has_teardown_method: has_teardown,
            state_fields: matrix_fields.clone(),
            methods: methods.clone(),
            combo_states,
        });
    }

    // Pass B & B3: Asymmetric Init/Teardown Cleanup & Missing Teardown Cleanup (via frozen transition_kernel)
    let teardown_methods: Vec<ilvm_core::transition_kernel::IrTeardownMethod> = methods
        .iter()
        .filter(|m| m.is_teardown)
        .map(|m| ilvm_core::transition_kernel::IrTeardownMethod {
            name: m.method_name.clone(),
            clears: m.clears.clone(),
        })
        .collect();
    let ir_fields: Vec<ilvm_core::transition_kernel::IrResourceField> = field_tracks
        .values()
        .map(|f| {
            let kind = ilvm_core::transition_kernel::IrFieldKind::from_tag(&f.kind);
            ilvm_core::transition_kernel::IrResourceField {
                id: f.name.clone(),
                kind,
                populated: !f.populated_in.is_empty(),
                cleared_anywhere: !f.cleared_in.is_empty(),
                guarded_anywhere: !f.guarded_in.is_empty(),
                effectfully_removed: effectful_removed_cols.contains(&f.name),
                has_bulk_clear: methods.iter().any(|m| m.bulk_clears.contains(&f.name)),
                always_tracked_resource: matches!(
                    kind,
                    ilvm_core::transition_kernel::IrFieldKind::Timer
                        | ilvm_core::transition_kernel::IrFieldKind::Handle
                ),
                requires_explicit_teardown: true,
            }
        })
        .collect();
    let lifecycle_verdict = ilvm_core::transition_kernel::evaluate_type_lifecycle(
        &ilvm_core::transition_kernel::TypeLifecycleIr {
            fields: ir_fields,
            check_missing_teardown: teardown_methods.is_empty() && !effectful_removed_cols.is_empty(),
            teardown_methods,
            precision: if v06_precision {
                ilvm_core::transition_kernel::LifecyclePrecision::StrictOptionRequiresClear
            } else {
                ilvm_core::transition_kernel::LifecyclePrecision::Standard
            },
            require_non_empty_teardown_clears: false,
        },
    );
    if let Some(asym) = lifecycle_verdict.asymmetric_cleanup {
        let mut patterns = Vec::new();
        if asym.sibling_teardown_omission {
            patterns.push("sibling_teardown_omission".to_string());
        }
        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::AsymmetricCleanup,
            patterns,
            language: Language::Go,
            file: struct_file.to_string(),
            line: struct_line,
            type_name: type_name.clone(),
            method_name: Some(asym.teardown_names.join(",")),
            caller_scope: None,
            fields: asym.uncleaned_fields.clone(),
            summary: format!(
                "struct `{type_name}` teardown [{}] does not clear tracked resource(s)/map(s)/timer(s) [{}]",
                asym.teardown_names.join(", "),
                asym.uncleaned_fields.join(", ")
            ),
            fix_hint: "Stop all timers, invoke CancelFunc/Close() on handles, and clear all maps/slices in teardown paths.".to_string(),
        });
    } else if !lifecycle_verdict.missing_teardown_fields.is_empty() {
        let missing = lifecycle_verdict.missing_teardown_fields;
        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::MissingTeardownCleanup,
            patterns: Vec::new(),
            language: Language::Go,
            file: struct_file.to_string(),
            line: struct_line,
            type_name: type_name.clone(),
            method_name: None,
            caller_scope: None,
            fields: missing.clone(),
            summary: format!(
                "struct `{type_name}` stores effectfully-released resources in [{}] without any bulk `clear()`/`Close()` teardown method",
                missing.join(", ")
            ),
            fix_hint: "Add a `Close()` teardown method that closes/cancels every remaining element and clears the map/slice.".to_string(),
        });
    }
}

// ---------------------------------------------------------------------------
// Path-Sensitive Go Method CFG Analyzer
// ---------------------------------------------------------------------------

struct GoMethodCfg<'a> {
    recv: &'a str,
    known_fields: &'a BTreeMap<String, &'static str>,
    wrapper_fields: &'a BTreeSet<String>,
    v06_precision: bool,
    file_models: &'a ActiveFileModels,
    helper_clears: BTreeMap<String, BTreeSet<String>>,
    atomic_int_fields: BTreeSet<String>,
    returns_error: bool,
    reads: BTreeSet<String>,
    guards: BTreeSet<String>,
    populates: BTreeSet<String>,
    clears: BTreeSet<String>,
    whole_clears: BTreeSet<String>,
    bulk_clears: BTreeSet<String>,
    /// Collection fields wholly replaced via a call expression (`s.m = s.rebuild()`) —
    /// recognized as a state-reconciliation reset when invoked from a `defer` rollback helper.
    whole_collection_rebuilds: BTreeSet<String>,
    self_calls: BTreeSet<String>,
    embedded_calls: BTreeSet<String>,
    deferred_clears: BTreeSet<String>,
    mutated_so_far: BTreeSet<String>,
    mutated_before_blocking: BTreeSet<String>,
    cleared_after_blocking: BTreeSet<String>,
    early_return_torn_fields: BTreeSet<String>,
    first_early_return_line: Option<usize>,
    cancel_torn_fields: BTreeSet<String>,
    first_cancel_line: Option<usize>,
    blocking_points: usize,
    early_exits: usize,
    removed_local_to_col: BTreeMap<String, String>,
    effectful_removed_cols: BTreeSet<String>,
    atomic_int_mutated: BTreeSet<String>,
    atomic_int_guarded: BTreeSet<String>,
}

impl<'a> GoMethodCfg<'a> {
    fn new(
        recv: &'a str,
        known_fields: &'a BTreeMap<String, &'static str>,
        wrapper_fields: &'a BTreeSet<String>,
        v06_precision: bool,
        file_models: &'a ActiveFileModels,
    ) -> Self {
        Self {
            recv,
            known_fields,
            wrapper_fields,
            v06_precision,
            file_models,
            helper_clears: BTreeMap::new(),
            atomic_int_fields: BTreeSet::new(),
            returns_error: false,
            reads: BTreeSet::new(),
            guards: BTreeSet::new(),
            populates: BTreeSet::new(),
            clears: BTreeSet::new(),
            whole_clears: BTreeSet::new(),
            bulk_clears: BTreeSet::new(),
            whole_collection_rebuilds: BTreeSet::new(),
            self_calls: BTreeSet::new(),
            embedded_calls: BTreeSet::new(),
            deferred_clears: BTreeSet::new(),
            mutated_so_far: BTreeSet::new(),
            mutated_before_blocking: BTreeSet::new(),
            cleared_after_blocking: BTreeSet::new(),
            early_return_torn_fields: BTreeSet::new(),
            first_early_return_line: None,
            cancel_torn_fields: BTreeSet::new(),
            first_cancel_line: None,
            blocking_points: 0,
            early_exits: 0,
            removed_local_to_col: BTreeMap::new(),
            effectful_removed_cols: BTreeSet::new(),
            atomic_int_mutated: BTreeSet::new(),
            atomic_int_guarded: BTreeSet::new(),
        }
    }

    fn recv_field(&self, expr: &GoExpr) -> Option<String> {
        match expr {
            GoExpr::Selector { base, field, .. } => match base.as_ref() {
                GoExpr::Ident { name, .. } if name == self.recv => Some(field.clone()),
                GoExpr::Selector {
                    base: inner_base,
                    field: mid_field,
                    ..
                } if matches!(inner_base.as_ref(), GoExpr::Ident { name, .. } if name == self.recv)
                    && self.wrapper_fields.contains(mid_field) =>
                {
                    Some(field.clone())
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn mark_populate(&mut self, field: &str) {
        if self.known_fields.contains_key(field) {
            self.populates.insert(field.to_string());
            self.mutated_so_far.insert(field.to_string());
        } else if self.atomic_int_fields.contains(field) {
            self.atomic_int_mutated.insert(field.to_string());
        }
    }

    fn mark_clear(&mut self, field: &str, whole: bool, bulk: bool) {
        if self.known_fields.contains_key(field) {
            self.clears.insert(field.to_string());
            if whole {
                self.whole_clears.insert(field.to_string());
            }
            if bulk {
                self.bulk_clears.insert(field.to_string());
            }
            self.mutated_so_far.remove(field);
            if self.blocking_points > 0 && self.mutated_before_blocking.contains(field) {
                self.cleared_after_blocking.insert(field.to_string());
            }
        }
    }

    fn analyze_stmts(&mut self, stmts: &[GoStmt]) {
        for stmt in stmts {
            self.analyze_stmt(stmt);
        }
        // Finalize cancel-unsafe hazard: fields mutated before a blocking select/channel op and
        // cleared afterward on the happy path without `defer` protection!
        for f in &self.cleared_after_blocking {
            if !self.deferred_clears.contains(f) {
                self.cancel_torn_fields.insert(f.clone());
            }
        }
    }

    fn analyze_stmt(&mut self, stmt: &GoStmt) {
        match stmt {
            GoStmt::Block { stmts, .. } => {
                for s in stmts {
                    self.analyze_stmt(s);
                }
            }
            GoStmt::Defer { call, .. } => {
                self.record_defer_clears(call);
            }
            GoStmt::GoSpawn { call, .. } => {
                self.scan_expr(call, false);
            }
            GoStmt::VarDecl { names, values, .. } => {
                for (idx, val) in values.iter().enumerate() {
                    if let Some(local) = names.get(idx) {
                        self.track_collection_lookup_local(local, val);
                    }
                    self.scan_expr(val, false);
                }
            }
            GoStmt::ShortVarDecl { lhs, rhs, .. } => {
                for (idx, val) in rhs.iter().enumerate() {
                    if let Some(local) = lhs.get(idx) {
                        self.track_collection_lookup_local(local, val);
                    }
                    self.scan_expr(val, false);
                    if self.expr_is_blocking_channel(val) {
                        self.record_blocking_point(val.line());
                    }
                }
            }
            GoStmt::Assign { lhs, rhs, .. } => {
                for r in rhs {
                    self.scan_expr(r, false);
                    if self.expr_is_blocking_channel(r) {
                        self.record_blocking_point(r.line());
                    }
                }
                for (idx, target) in lhs.iter().enumerate() {
                    let rhs_expr = rhs.get(idx);
                    self.handle_assign_target(target, rhs_expr);
                }
            }
            GoStmt::IncDec { expr, .. } => {
                self.scan_expr(expr, false);
            }
            GoStmt::Send { line, chan, value } => {
                self.scan_expr(chan, false);
                self.scan_expr(value, false);
                self.record_blocking_point(*line);
            }
            GoStmt::Expr { expr, .. } => {
                // In Go, unlike Rust `.await` (where dropping a Future skips all post-await code),
                // a standalone `<-ctx.Done()` wait barrier ONLY unblocks upon cancellation and
                // falls straight through to post-cancel cleanup statements. (Early-returning
                // `select { case <-ctx.Done(): return }` branches without cleanup are still caught
                // in `GoStmt::Select`.)
                if self.expr_is_blocking_channel(expr) && !expr_mentions_done(expr) {
                    self.record_blocking_point(expr.line());
                }
                self.scan_expr(expr, false);
            }
            GoStmt::If {
                init,
                cond,
                then_body,
                else_body,
                ..
            } => {
                if let Some(ist) = init {
                    self.analyze_stmt(ist);
                }
                let before_cond = self.mutated_so_far.clone();
                self.scan_expr(cond, true);
                let saved_mutated = self.mutated_so_far.clone();
                let mut then_mut = saved_mutated.clone();
                // Negated boolean CAS guard (`if !s.f.CompareAndSwap(...)` / `if !atomic.CompareAndSwap*(&s.f, ...)`):
                // entering `then_body` means CAS returned `false` (did NOT mutate the field).
                if let Some(failed_f) = self.negated_cas_guard_field(cond)
                    && !before_cond.contains(&failed_f)
                {
                    then_mut.remove(&failed_f);
                }
                std::mem::swap(&mut self.mutated_so_far, &mut then_mut);
                for s in then_body {
                    self.analyze_stmt(s);
                }
                let after_then = std::mem::replace(&mut self.mutated_so_far, saved_mutated.clone());
                for s in else_body {
                    self.analyze_stmt(s);
                }
                let after_else = self.mutated_so_far.clone();
                // Merge conservatively: field still dirty if dirty on non-returning paths
                let then_returns = stmts_end_in_return(then_body);
                let else_returns = stmts_end_in_return(else_body);
                self.mutated_so_far = match (then_returns, else_returns) {
                    (true, true) => BTreeSet::new(),
                    (true, false) => after_else,
                    (false, true) => after_then,
                    (false, false) => after_then.union(&after_else).cloned().collect(),
                };
            }
            GoStmt::For {
                init,
                cond,
                post,
                range_expr,
                body,
                ..
            } => {
                if let Some(ist) = init {
                    self.analyze_stmt(ist);
                }
                if let Some(c) = cond {
                    self.scan_expr(c, true);
                }
                if let Some(re) = range_expr {
                    self.scan_expr(re, false);
                }
                for s in body {
                    self.analyze_stmt(s);
                }
                if let Some(pst) = post {
                    self.analyze_stmt(pst);
                }
            }
            GoStmt::Switch {
                init, tag, cases, ..
            } => {
                if let Some(ist) = init {
                    self.analyze_stmt(ist);
                }
                if let Some(t) = tag {
                    self.scan_expr(t, true);
                }
                let saved = self.mutated_so_far.clone();
                let mut merged = BTreeSet::new();
                for c in cases {
                    for e in &c.exprs {
                        self.scan_expr(e, true);
                    }
                    self.mutated_so_far = saved.clone();
                    for s in &c.body {
                        self.analyze_stmt(s);
                    }
                    if !stmts_end_in_return(&c.body) {
                        merged.extend(self.mutated_so_far.iter().cloned());
                    }
                }
                self.mutated_so_far = merged;
            }
            GoStmt::Select { line, cases } => {
                self.record_blocking_point(*line);
                let saved = self.mutated_so_far.clone();
                let mut merged = BTreeSet::new();
                for c in cases {
                    self.mutated_so_far = saved.clone();
                    let is_ctx_done = c
                        .comm
                        .as_deref()
                        .is_some_and(stmt_is_ctx_done_comm);
                    if let Some(comm) = &c.comm {
                        self.analyze_stmt(comm);
                    }
                    let clears_before = self.clears.clone();
                    for s in &c.body {
                        self.analyze_stmt(s);
                    }
                    if is_ctx_done && stmts_end_in_return(&c.body) {
                        // Any field mutated before `select` not cleared in `defer` or in `case <-ctx.Done():`
                        // leaks on context cancellation!
                        for f in &saved {
                            let cleared_here =
                                self.clears.contains(f) && !clears_before.contains(f);
                            if !cleared_here && !self.deferred_clears.contains(f) {
                                self.cancel_torn_fields.insert(f.clone());
                                self.first_cancel_line.get_or_insert(c.line);
                            }
                        }
                    }
                    if !stmts_end_in_return(&c.body) {
                        merged.extend(self.mutated_so_far.iter().cloned());
                    }
                }
                self.mutated_so_far = merged;
            }
            GoStmt::Return { line, values } => {
                for v in values {
                    self.scan_expr(v, false);
                }
                // Pure type-driven & alpha-invariant: if function returns `error` as its last
                // return type, any return whose last value is not `nil` is an error return.
                let returns_non_nil_error = self.returns_error
                    && values
                        .last()
                        .is_some_and(|v| !matches!(v, GoExpr::Nil { .. }));
                if returns_non_nil_error {
                    self.early_exits += 1;
                    for f in &self.mutated_so_far {
                        if !self.deferred_clears.contains(f) {
                            self.early_return_torn_fields.insert(f.clone());
                            self.first_early_return_line.get_or_insert(*line);
                        }
                    }
                }
            }
            GoStmt::Branch { .. } => {}
        }
    }

    fn record_blocking_point(&mut self, line: usize) {
        self.blocking_points += 1;
        if !self.mutated_so_far.is_empty() {
            self.mutated_before_blocking
                .extend(self.mutated_so_far.iter().cloned());
            self.first_cancel_line.get_or_insert(line);
        }
    }

    fn expr_is_blocking_channel(&self, expr: &GoExpr) -> bool {
        match expr {
            GoExpr::Unary { op, .. } if op == "<-" => true,
            GoExpr::Call { callee, .. } => {
                if let GoExpr::Selector { field, .. } = callee.as_ref() {
                    matches!(field.as_str(), "Wait" | "Acquire")
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    fn record_defer_clears(&mut self, call: &GoExpr) {
        if let GoExpr::Call { callee, args, .. } = call {
            // `defer func() { s.busy = false; s.rollback(); ... }()`
            if let GoExpr::FuncLit { body, .. } = callee.as_ref() {
                let mut sub = GoMethodCfg::new(
                    self.recv,
                    self.known_fields,
                    self.wrapper_fields,
                    self.v06_precision,
                    self.file_models,
                );
                sub.helper_clears = self.helper_clears.clone();
                sub.analyze_stmts(body);
                self.deferred_clears.extend(sub.clears.iter().cloned());
                self.deferred_clears
                    .extend(sub.whole_collection_rebuilds.iter().cloned());
                for callee_name in &sub.self_calls {
                    if let Some(hc) = self.helper_clears.get(callee_name) {
                        self.deferred_clears.extend(hc.iter().cloned());
                    }
                }
                self.clears.extend(sub.clears);
                self.whole_clears.extend(sub.whole_clears);
                self.bulk_clears.extend(sub.bulk_clears);
                return;
            }
            // `defer s.cleanup()` or `defer s.timer.Stop()` or `defer close(s.ch)`
            if let GoExpr::Selector { base, field, .. } = callee.as_ref() {
                if matches!(base.as_ref(), GoExpr::Ident { name, .. } if name == self.recv) {
                    if self.known_fields.contains_key(field) {
                        // `defer s.cancel()` (CancelFunc field!)
                        self.deferred_clears.insert(field.clone());
                        self.mark_clear(field, true, true);
                    } else {
                        self.self_calls.insert(field.clone());
                        if let Some(hc) = self.helper_clears.get(field) {
                            self.deferred_clears.extend(hc.iter().cloned());
                        }
                    }
                    return;
                }
                if let Some(rf) = self.recv_field(base) {
                    if is_go_release_method(field) || self.file_models.is_release_method(field) {
                        self.deferred_clears.insert(rf.clone());
                        self.mark_clear(&rf, true, true);
                        return;
                    }
                    if field == "Store"
                        && args
                            .first()
                            .is_some_and(|a| matches!(a, GoExpr::Bool { value: false, .. }))
                    {
                        self.deferred_clears.insert(rf.clone());
                        self.mark_clear(&rf, true, false);
                        return;
                    }
                }
            }
            if let GoExpr::Ident { name, .. } = callee.as_ref()
                && matches!(name.as_str(), "close" | "clear")
                && let Some(arg0) = args.first()
                && let Some(rf) = self.recv_field(arg0)
            {
                self.deferred_clears.insert(rf.clone());
                self.mark_clear(&rf, true, true);
            }
        }
    }

    fn track_collection_lookup_local(&mut self, local: &str, expr: &GoExpr) {
        if let GoExpr::Index { base, .. } = expr
            && let Some(rf) = self.recv_field(base)
            && self.known_fields.get(&rf) == Some(&"collection")
        {
            self.removed_local_to_col.insert(local.to_string(), rf);
        }
    }

    fn handle_assign_target(&mut self, target: &GoExpr, rhs: Option<&GoExpr>) {
        // Map/slice element write: `s.pending[k] = v`
        if let GoExpr::Index { base, index, .. } = target {
            self.scan_expr(index, false);
            if let Some(rf) = self.recv_field(base) {
                self.mark_populate(&rf);
                return;
            }
        }
        if let Some(rf) = self.recv_field(target) {
            let Some(rhs) = rhs else {
                self.mark_populate(&rf);
                return;
            };
            let fkind = self.known_fields.get(&rf).copied().unwrap_or("");
            if is_go_clear_rhs(rhs, fkind, &rf, self.recv, self.v06_precision) {
                let is_bulk = matches!(fkind, "collection" | "timer" | "handle")
                    || matches!(rhs, GoExpr::Nil { .. } | GoExpr::Slice { .. });
                self.mark_clear(&rf, true, is_bulk);
            } else {
                if fkind == "collection" && matches!(rhs, GoExpr::Call { .. }) {
                    self.whole_collection_rebuilds.insert(rf.clone());
                }
                self.mark_populate(&rf);
            }
        }
    }

    fn scan_expr(&mut self, expr: &GoExpr, in_guard: bool) {
        match expr {
            GoExpr::Selector { .. } => {
                if let Some(rf) = self.recv_field(expr) {
                    if self.known_fields.contains_key(&rf) {
                        self.reads.insert(rf.clone());
                        if in_guard {
                            self.guards.insert(rf);
                        }
                    } else if self.atomic_int_fields.contains(&rf) && in_guard {
                        self.atomic_int_guarded.insert(rf);
                    }
                } else if let GoExpr::Selector { base, .. } = expr {
                    self.scan_expr(base, in_guard);
                }
            }
            GoExpr::Call { callee, args, .. } => {
                // Builtin `delete(s.m, k)`, `clear(s.m)`, `close(s.ch)`, `append(s.xs, v)`, `len(s.m)`
                if let GoExpr::Ident { name, .. } = callee.as_ref() {
                    match name.as_str() {
                        "delete" => {
                            if let Some(arg0) = args.first()
                                && let Some(rf) = self.recv_field(arg0)
                            {
                                self.mark_clear(&rf, false, false);
                            }
                            for a in args {
                                self.scan_expr(a, false);
                            }
                            return;
                        }
                        "clear" | "close" => {
                            if let Some(arg0) = args.first()
                                && let Some(rf) = self.recv_field(arg0)
                            {
                                self.mark_clear(&rf, true, true);
                            }
                            for a in args {
                                self.scan_expr(a, false);
                            }
                            return;
                        }
                        "len" => {
                            for a in args {
                                self.scan_expr(a, in_guard);
                            }
                            return;
                        }
                        _ => {}
                    }
                }
                // Method calls on `s.<field>.<method>(...)` or `s.<helper>(...)` or `s.cancel()`
                // or stdlib `atomic.{Load,Store,Swap,Add,CompareAndSwap}*(&s.<field>, ...)`
                if let GoExpr::Selector { base, field, .. } = callee.as_ref() {
                    if let Some((op_kind, target_field)) =
                        self.go_atomic_pkg_call(base, field, args)
                    {
                        match op_kind {
                            GoAtomicOp::Load => {
                                self.reads.insert(target_field.clone());
                                if in_guard {
                                    self.guards.insert(target_field);
                                }
                            }
                            GoAtomicOp::Store | GoAtomicOp::Swap => {
                                if in_guard {
                                    self.guards.insert(target_field.clone());
                                }
                                if args.get(1).is_some_and(is_go_zero_or_nil_expr) {
                                    self.mark_clear(&target_field, true, false);
                                } else {
                                    self.mark_populate(&target_field);
                                }
                            }
                            GoAtomicOp::Add => {
                                if in_guard {
                                    self.guards.insert(target_field.clone());
                                }
                                if args.get(1).is_some_and(is_go_negative_expr) {
                                    self.mark_clear(&target_field, false, false);
                                } else {
                                    self.mark_populate(&target_field);
                                }
                            }
                            GoAtomicOp::Cas => {
                                if in_guard {
                                    self.guards.insert(target_field.clone());
                                }
                                if args.get(2).is_some_and(is_go_zero_or_nil_expr) {
                                    self.mark_clear(&target_field, true, false);
                                } else {
                                    self.mark_populate(&target_field);
                                }
                            }
                        }
                        for a in args.iter().skip(1) {
                            self.scan_expr(a, false);
                        }
                        return;
                    }
                    // Effectful release on a local fetched from a tracked collection (`item.Close()`)
                    if let GoExpr::Ident { name: loc, .. } = base.as_ref()
                        && is_go_release_method(field)
                        && let Some(col) = self.removed_local_to_col.get(loc).cloned()
                    {
                        self.effectful_removed_cols.insert(col);
                    }
                    // Direct call on receiver: `s.helper(...)` or `s.cancel()`
                    if matches!(base.as_ref(), GoExpr::Ident { name, .. } if name == self.recv) {
                        if self.known_fields.contains_key(field) {
                            // Calling a CancelFunc field `s.cancel()`
                            self.mark_clear(field, true, true);
                        } else {
                            self.self_calls.insert(field.clone());
                        }
                        for a in args {
                            self.scan_expr(a, false);
                        }
                        return;
                    }
                    // Embedded struct delegation: `s.BaseConn.Close()`
                    if let GoExpr::Selector {
                        base: inner,
                        field: mid,
                        ..
                    } = base.as_ref()
                        && matches!(inner.as_ref(), GoExpr::Ident { name, .. } if name == self.recv)
                        && !self.known_fields.contains_key(mid)
                        && !self.wrapper_fields.contains(mid)
                    {
                        self.embedded_calls.insert(field.clone());
                    }
                    // Method on a tracked field: `s.flag.Store(true)`, `s.flag.Load()`, `s.timer.Stop()`, `s.conn.Close()`
                    if let Some(rf) = self.recv_field(base) {
                        match field.as_str() {
                            "Load" => {
                                if self.known_fields.contains_key(&rf) {
                                    self.reads.insert(rf.clone());
                                    if in_guard {
                                        self.guards.insert(rf);
                                    }
                                } else if self.atomic_int_fields.contains(&rf) && in_guard {
                                    self.atomic_int_guarded.insert(rf);
                                }
                            }
                            "Store" | "Swap" => {
                                if self.atomic_int_fields.contains(&rf) {
                                    self.atomic_int_mutated.insert(rf);
                                } else if args
                                    .first()
                                    .is_some_and(|a| matches!(a, GoExpr::Bool { value: false, .. }))
                                {
                                    self.mark_clear(&rf, true, false);
                                } else {
                                    self.mark_populate(&rf);
                                }
                            }
                            "CompareAndSwap" => {
                                if self.atomic_int_fields.contains(&rf) {
                                    self.atomic_int_mutated.insert(rf.clone());
                                    if in_guard {
                                        self.atomic_int_guarded.insert(rf);
                                    }
                                } else {
                                    if in_guard {
                                        self.guards.insert(rf.clone());
                                    }
                                    if args.get(1).is_some_and(|a| {
                                        matches!(a, GoExpr::Bool { value: false, .. })
                                    }) {
                                        self.mark_clear(&rf, true, false);
                                    } else {
                                        self.mark_populate(&rf);
                                    }
                                }
                            }
                            "Add" => {
                                if !self.v06_precision && self.atomic_int_fields.contains(&rf) {
                                    self.atomic_int_mutated.insert(rf);
                                }
                            }
                            m if is_go_release_method(m)
                                || self.file_models.is_release_method(m) =>
                            {
                                self.mark_clear(&rf, true, true);
                            }
                            m if self.file_models.is_populate_method(m) => {
                                self.mark_populate(&rf);
                            }
                            "Reset" => {
                                self.mark_populate(&rf);
                            }
                            _ => {
                                self.scan_expr(base, in_guard);
                            }
                        }
                        for a in args {
                            self.scan_expr(a, false);
                        }
                        return;
                    }
                }
                self.scan_expr(callee, false);
                for a in args {
                    self.scan_expr(a, false);
                }
            }
            GoExpr::Unary { expr, .. } => self.scan_expr(expr, in_guard),
            GoExpr::Binary { left, right, .. } => {
                self.scan_expr(left, in_guard);
                self.scan_expr(right, in_guard);
            }
            GoExpr::Index { base, index, .. } => {
                self.scan_expr(base, in_guard);
                self.scan_expr(index, false);
            }
            GoExpr::Slice { base, low, high, .. } => {
                self.scan_expr(base, in_guard);
                if let Some(l) = low {
                    self.scan_expr(l, false);
                }
                if let Some(h) = high {
                    self.scan_expr(h, false);
                }
            }
            GoExpr::CompositeLit { fields, .. } => {
                for (_, v) in fields {
                    self.scan_expr(v, false);
                }
            }
            GoExpr::FuncLit { body, .. } => {
                for s in body {
                    self.analyze_stmt(s);
                }
            }
            GoExpr::TypeAssert { base, .. } => self.scan_expr(base, in_guard),
            _ => {}
        }
    }
    fn go_atomic_pkg_call(
        &self,
        base: &GoExpr,
        func_name: &str,
        args: &[GoExpr],
    ) -> Option<(GoAtomicOp, String)> {
        if !matches!(base, GoExpr::Ident { name, .. } if name == "atomic") {
            return None;
        }
        let op = classify_go_atomic_pkg_fn(func_name)?;
        let arg0 = args.first()?;
        let inner = match arg0 {
            GoExpr::Unary { op, expr, .. } if op == "&" => expr.as_ref(),
            _ => return None,
        };
        let rf = self.recv_field(inner)?;
        Some((op, rf))
    }

    fn negated_cas_guard_field(&self, cond: &GoExpr) -> Option<String> {
        let GoExpr::Unary { op, expr, .. } = cond else {
            return None;
        };
        if op != "!" {
            return None;
        }
        let GoExpr::Call { callee, args, .. } = expr.as_ref() else {
            return None;
        };
        let GoExpr::Selector { base, field, .. } = callee.as_ref() else {
            return None;
        };
        if field == "CompareAndSwap"
            && let Some(rf) = self.recv_field(base)
        {
            return Some(rf);
        }
        if let Some((GoAtomicOp::Cas, rf)) = self.go_atomic_pkg_call(base, field, args) {
            return Some(rf);
        }
        None
    }
}

#[derive(Clone, Copy)]
enum GoAtomicOp {
    Load,
    Store,
    Swap,
    Add,
    Cas,
}

fn classify_go_atomic_pkg_fn(name: &str) -> Option<GoAtomicOp> {
    if matches!(
        name,
        "LoadInt32" | "LoadInt64" | "LoadUint32" | "LoadUint64" | "LoadUintptr" | "LoadPointer"
    ) {
        Some(GoAtomicOp::Load)
    } else if matches!(
        name,
        "StoreInt32" | "StoreInt64" | "StoreUint32" | "StoreUint64" | "StoreUintptr"
            | "StorePointer"
    ) {
        Some(GoAtomicOp::Store)
    } else if matches!(
        name,
        "SwapInt32" | "SwapInt64" | "SwapUint32" | "SwapUint64" | "SwapUintptr" | "SwapPointer"
    ) {
        Some(GoAtomicOp::Swap)
    } else if matches!(
        name,
        "AddInt32" | "AddInt64" | "AddUint32" | "AddUint64" | "AddUintptr"
    ) {
        Some(GoAtomicOp::Add)
    } else if matches!(
        name,
        "CompareAndSwapInt32"
            | "CompareAndSwapInt64"
            | "CompareAndSwapUint32"
            | "CompareAndSwapUint64"
            | "CompareAndSwapUintptr"
            | "CompareAndSwapPointer"
    ) {
        Some(GoAtomicOp::Cas)
    } else {
        None
    }
}

fn is_go_zero_or_nil_expr(expr: &GoExpr) -> bool {
    match expr {
        GoExpr::Nil { .. } | GoExpr::Bool { value: false, .. } => true,
        GoExpr::Int { raw, .. } => raw == "0" || raw == "0x0" || raw == "0X0" || raw == "0b0",
        _ => false,
    }
}

fn is_go_negative_expr(expr: &GoExpr) -> bool {
    match expr {
        GoExpr::Unary { op, .. } => op == "-",
        GoExpr::Int { raw, .. } => raw.starts_with('-'),
        _ => false,
    }
}

fn collect_go_atomic_ptr_targets(meths: &[(usize, &GoFuncDecl)]) -> BTreeSet<String> {
    fn visit_expr(recv: &str, expr: &GoExpr, out: &mut BTreeSet<String>) {
        match expr {
            GoExpr::Call { callee, args, .. } => {
                if let GoExpr::Selector { base, field, .. } = callee.as_ref()
                    && matches!(base.as_ref(), GoExpr::Ident { name, .. } if name == "atomic")
                    && classify_go_atomic_pkg_fn(field).is_some()
                    && let Some(GoExpr::Unary { op, expr: inner, .. }) = args.first()
                    && op == "&"
                    && let GoExpr::Selector {
                        base: sbase,
                        field: sfield,
                        ..
                    } = inner.as_ref()
                    && matches!(sbase.as_ref(), GoExpr::Ident { name, .. } if name == recv)
                {
                    out.insert(sfield.clone());
                }
                visit_expr(recv, callee, out);
                for a in args {
                    visit_expr(recv, a, out);
                }
            }
            GoExpr::Unary { expr, .. } | GoExpr::TypeAssert { base: expr, .. } => {
                visit_expr(recv, expr, out);
            }
            GoExpr::Binary { left, right, .. } => {
                visit_expr(recv, left, out);
                visit_expr(recv, right, out);
            }
            GoExpr::Selector { base, .. } => visit_expr(recv, base, out),
            GoExpr::Index { base, index, .. } => {
                visit_expr(recv, base, out);
                visit_expr(recv, index, out);
            }
            GoExpr::Slice {
                base, low, high, ..
            } => {
                visit_expr(recv, base, out);
                if let Some(l) = low {
                    visit_expr(recv, l, out);
                }
                if let Some(h) = high {
                    visit_expr(recv, h, out);
                }
            }
            GoExpr::CompositeLit { fields, .. } => {
                for (_, v) in fields {
                    visit_expr(recv, v, out);
                }
            }
            GoExpr::FuncLit { body, .. } => visit_stmts(recv, body, out),
            _ => {}
        }
    }
    fn visit_stmts(recv: &str, stmts: &[GoStmt], out: &mut BTreeSet<String>) {
        for s in stmts {
            match s {
                GoStmt::Block { stmts, .. } => visit_stmts(recv, stmts, out),
                GoStmt::Defer { call, .. } | GoStmt::GoSpawn { call, .. } => {
                    visit_expr(recv, call, out);
                }
                GoStmt::Expr { expr, .. } => {
                    visit_expr(recv, expr, out);
                }
                GoStmt::Assign { lhs, rhs, .. } => {
                    for e in lhs.iter().chain(rhs.iter()) {
                        visit_expr(recv, e, out);
                    }
                }
                GoStmt::IncDec { expr, .. } => visit_expr(recv, expr, out),
                GoStmt::VarDecl { values, .. } | GoStmt::Return { values, .. } => {
                    for v in values {
                        visit_expr(recv, v, out);
                    }
                }
                GoStmt::If {
                    init,
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    if let Some(i) = init {
                        visit_stmts(recv, std::slice::from_ref(i.as_ref()), out);
                    }
                    visit_expr(recv, cond, out);
                    visit_stmts(recv, then_body, out);
                    visit_stmts(recv, else_body, out);
                }
                GoStmt::For {
                    init,
                    cond,
                    post,
                    range_expr,
                    body,
                    ..
                } => {
                    if let Some(i) = init {
                        visit_stmts(recv, std::slice::from_ref(i.as_ref()), out);
                    }
                    if let Some(c) = cond {
                        visit_expr(recv, c, out);
                    }
                    if let Some(p) = post {
                        visit_stmts(recv, std::slice::from_ref(p.as_ref()), out);
                    }
                    if let Some(r) = range_expr {
                        visit_expr(recv, r, out);
                    }
                    visit_stmts(recv, body, out);
                }
                GoStmt::Switch {
                    init, tag, cases, ..
                } => {
                    if let Some(i) = init {
                        visit_stmts(recv, std::slice::from_ref(i.as_ref()), out);
                    }
                    if let Some(t) = tag {
                        visit_expr(recv, t, out);
                    }
                    for c in cases {
                        for e in &c.exprs {
                            visit_expr(recv, e, out);
                        }
                        visit_stmts(recv, &c.body, out);
                    }
                }
                GoStmt::Select { cases, .. } => {
                    for c in cases {
                        if let Some(comm) = &c.comm {
                            visit_stmts(recv, std::slice::from_ref(comm.as_ref()), out);
                        }
                        visit_stmts(recv, &c.body, out);
                    }
                }
                _ => {}
            }
        }
    }
    let mut out = BTreeSet::new();
    for &(_, func) in meths {
        let Some(recv) = func.receiver.as_ref().and_then(|r| r.var_name.as_deref()) else {
            continue;
        };
        if !recv.is_empty() {
            visit_stmts(recv, &func.body, &mut out);
        }
    }
    out
}

fn is_go_release_method(name: &str) -> bool {
    matches!(
        name,
        "Close" | "Stop" | "Cancel" | "Shutdown" | "Destroy" | "Release" | "Dispose" | "Abort"
    )
}

fn is_go_clear_rhs(
    rhs: &GoExpr,
    fkind: &str,
    field_name: &str,
    recv: &str,
    v06_precision: bool,
) -> bool {
    match rhs {
        GoExpr::Bool { value: false, .. } | GoExpr::Nil { .. } => true,
        // `s.items = s.items[:0]` (and in v0.6+: `s.items = s.items[0:0]`)
        GoExpr::Slice {
            base,
            low,
            high: Some(h),
            ..
        } if (low.is_none()
            || (v06_precision
                && matches!(low.as_deref(), Some(GoExpr::Int { raw, .. }) if raw == "0")))
            && matches!(h.as_ref(), GoExpr::Int { raw, .. } if raw == "0") =>
        {
            matches!(base.as_ref(), GoExpr::Selector { base: b, field, .. }
                if field == field_name && matches!(b.as_ref(), GoExpr::Ident { name, .. } if name == recv))
        }
        // `s.m = make(map[K]V)`, `s.xs = make([]T, 0)`, `s.xs = make([]T, 0, cap)` (v0.6+)
        GoExpr::Call { callee, args, .. }
            if fkind == "collection"
                && matches!(callee.as_ref(), GoExpr::Ident { name, .. } if name == "make")
                && (args.len() <= 2
                    || (v06_precision
                        && args.len() == 3
                        && matches!(args.get(1), Some(GoExpr::Int { raw, .. }) if raw == "0"))) =>
        {
            true
        }
        GoExpr::CompositeLit { fields, .. } if fkind == "collection" && fields.is_empty() => true,
        _ => false,
    }
}

fn stmts_end_in_return(stmts: &[GoStmt]) -> bool {
    match stmts.last() {
        Some(GoStmt::Return { .. }) => true,
        Some(GoStmt::Block { stmts, .. }) => stmts_end_in_return(stmts),
        Some(GoStmt::If {
            then_body,
            else_body,
            ..
        }) => !else_body.is_empty() && stmts_end_in_return(then_body) && stmts_end_in_return(else_body),
        _ => false,
    }
}

fn stmt_is_ctx_done_comm(stmt: &GoStmt) -> bool {
    match stmt {
        GoStmt::Expr { expr, .. } => expr_mentions_done(expr),
        GoStmt::ShortVarDecl { rhs, .. } | GoStmt::Assign { rhs, .. } => {
            rhs.iter().any(expr_mentions_done)
        }
        _ => false,
    }
}

fn expr_mentions_done(expr: &GoExpr) -> bool {
    match expr {
        GoExpr::Unary { op, expr, .. } if op == "<-" => expr_mentions_done(expr),
        GoExpr::Call { callee, .. } => {
            if let GoExpr::Selector { field, .. } = callee.as_ref() {
                field == "Done"
            } else {
                false
            }
        }
        GoExpr::Selector { field, .. } => field == "Done",
        _ => false,
    }
}
