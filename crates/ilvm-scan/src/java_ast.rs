//! Workspace-level multi-file Java AST + path-sensitive CFG + pure data-flow analyzer (`tree-sitter-java`).
//!
//! Zero identifier wordlists, 100% alpha-invariant:
//! - Resolves cross-file `extends Base` superclass DAG across packages & imports (`cross_file_superclasses`).
//! - Propagates `super.<method>()` & inherited helper cleanups across files (`cross_file_super_calls`).
//! - Tracks both `this.<field>` and unqualified `<field>` (properly respecting local/param shadowing).
//! - Understands Java `try`/`catch`/`finally` protection, early `throw` state tears, and blocking
//!   `InterruptedException` / `CancellationException` (`CompletableFuture.get()`, `Thread.sleep()`,
//!   `BlockingQueue.take()`, `Condition.await()`) cancellation hazards.

use std::collections::{BTreeMap, BTreeSet};

use crate::java_parser::{
    JavaClassDecl, JavaExpr, JavaFile, JavaMethodDecl, JavaStmt, parse_java_file,
};
use crate::lib_model::{ActiveFileModels, LibraryModelRegistry};
use crate::model::{
    AstFinding, AstScanReport, AstStateField, FindingKind, HelperClearsMap, Language,
    MethodFieldSummary, ScanOptions, Severity, TypeStateMatrix, is_audit_teardown_name,
};
use crate::workspace::{MethodClearSummary, java_simple_type_name};

type JavaClassKey = (usize, String);
type JavaFieldMap = BTreeMap<String, (String, &'static str)>;

pub fn scan_java_file(file: &str, src: &str, report: &mut AstScanReport) {
    scan_java_workspace(&[(file, src)], ScanOptions::default(), report);
}

pub fn scan_java_workspace(
    files: &[(&str, &str)],
    options: ScanOptions,
    report: &mut AstScanReport,
) {
    scan_java_workspace_with_models(files, options, &LibraryModelRegistry::empty(), report);
}

pub fn scan_java_workspace_with_models(
    files: &[(&str, &str)],
    options: ScanOptions,
    models: &LibraryModelRegistry,
    report: &mut AstScanReport,
) {
    if files.is_empty() {
        return;
    }

    // Pass 1: Parse every `.java` file once via `tree-sitter-java`
    let mut parsed_files: Vec<Option<JavaFile>> = Vec::with_capacity(files.len());
    let mut file_models: Vec<ActiveFileModels> = Vec::with_capacity(files.len());
    for &(file, src) in files {
        report.files_scanned += 1;
        report.java_files += 1;
        file_models.push(models.active_for_file(Language::Java, src));
        match parse_java_file(src) {
            Ok(jf) => parsed_files.push(Some(jf)),
            Err(err) => {
                report
                    .parse_errors
                    .push(format!("{file}: java parse error: {err}"));
                parsed_files.push(None);
            }
        }
    }

    // Build package-scoped enums, class index, import table, and raw `extends` edges
    let mut pkg_enums: BTreeMap<String, BTreeMap<String, Vec<String>>> = BTreeMap::new();
    let mut all_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut class_decls: BTreeMap<JavaClassKey, &JavaClassDecl> = BTreeMap::new();
    let mut fqcn_to_key: BTreeMap<String, JavaClassKey> = BTreeMap::new();
    let mut pkg_classes: BTreeMap<(String, String), JavaClassKey> = BTreeMap::new();
    let mut classes_by_name: BTreeMap<String, Vec<JavaClassKey>> = BTreeMap::new();
    let mut own_fields: BTreeMap<JavaClassKey, JavaFieldMap> = BTreeMap::new();
    let mut own_atomic_ints: BTreeMap<JavaClassKey, BTreeSet<String>> = BTreeMap::new();
    let mut raw_supers: BTreeMap<JavaClassKey, String> = BTreeMap::new();

    for jf_opt in &parsed_files {
        let Some(jf) = jf_opt.as_ref() else {
            continue;
        };
        let pe = pkg_enums.entry(jf.package.clone()).or_default();
        for (en, vars) in &jf.enums {
            pe.insert(en.clone(), vars.clone());
            all_enums.entry(en.clone()).or_insert_with(|| vars.clone());
        }
    }

    for (file_idx, jf_opt) in parsed_files.iter().enumerate() {
        let Some(jf) = jf_opt.as_ref() else {
            continue;
        };
        let empty_enums = BTreeMap::new();
        let p_enums = pkg_enums.get(&jf.package).unwrap_or(&empty_enums);

        for cls in &jf.classes {
            let ckey = (file_idx, cls.name.clone());
            class_decls.insert(ckey.clone(), cls);
            let fqcn = if jf.package.is_empty() {
                cls.name.clone()
            } else {
                format!("{}.{}", jf.package, cls.name)
            };
            fqcn_to_key.insert(fqcn, ckey.clone());
            pkg_classes.insert((jf.package.clone(), cls.name.clone()), ckey.clone());
            classes_by_name
                .entry(cls.name.clone())
                .or_default()
                .push(ckey.clone());

            if let Some(ref sup) = cls.superclass {
                raw_supers.insert(ckey.clone(), sup.clone());
            }

            let mut fdefs: JavaFieldMap = BTreeMap::new();
            let mut atom_ints: BTreeSet<String> = BTreeSet::new();
            let updaters = extract_java_field_updaters(cls);
            for f in &cls.fields {
                if f.is_static {
                    continue;
                }
                let modeled_kind = file_models[file_idx].classify_type(&f.ty);
                let classified = classify_java_field_type(
                    &f.ty,
                    f.init.as_ref(),
                    p_enums,
                    &cls.nested_enums,
                    &all_enums,
                    options.v06_go_java_precision_enabled(),
                );
                let updater_kind = updaters
                    .values()
                    .find(|(target, _)| target == &f.name)
                    .map(|(_, k)| *k);
                let final_kind = match (modeled_kind, classified, updater_kind) {
                    (Some("handle"), None | Some("option"), _) => Some("handle"),
                    (_, Some(k), _) => Some(k),
                    (_, None, Some(uk)) => Some(uk),
                    _ => None,
                };
                if let Some(kind) = final_kind {
                    fdefs.insert(f.name.clone(), (f.ty.clone(), kind));
                } else if is_java_atomic_int_type(&f.ty, options.v06_go_java_precision_enabled()) {
                    atom_ints.insert(f.name.clone());
                }
            }
            own_fields.insert(ckey.clone(), fdefs);
            own_atomic_ints.insert(ckey, atom_ints);
        }
    }

    // Resolve cross-file `extends Base` superclass DAG:
    // same file -> explicit import -> same package / wildcard import -> globally unique name
    let mut super_map: BTreeMap<JavaClassKey, JavaClassKey> = BTreeMap::new();
    let mut needed_ancestors: BTreeSet<JavaClassKey> = BTreeSet::new();
    for (ckey, raw_sup) in &raw_supers {
        let jf = parsed_files[ckey.0].as_ref().unwrap();
        let resolved = if class_decls.contains_key(&(ckey.0, raw_sup.clone())) {
            Some((ckey.0, raw_sup.clone()))
        } else {
            // Explicit `import a.b.Base;`
            let from_explicit = jf.imports.iter().find_map(|imp| {
                if !imp.is_wildcard && !imp.is_static && imp.path.rsplit('.').next() == Some(raw_sup.as_str()) {
                    fqcn_to_key.get(&imp.path).cloned()
                } else {
                    None
                }
            });
            from_explicit
                .or_else(|| pkg_classes.get(&(jf.package.clone(), raw_sup.clone())).cloned())
                .or_else(|| {
                    jf.imports.iter().find_map(|imp| {
                        if imp.is_wildcard && !imp.is_static {
                            let pkg = imp.path.trim_end_matches(".*");
                            pkg_classes.get(&(pkg.to_string(), raw_sup.clone())).cloned()
                        } else {
                            None
                        }
                    })
                })
                .or_else(|| {
                    classes_by_name
                        .get(raw_sup)
                        .filter(|v| v.len() == 1)
                        .map(|v| v[0].clone())
                })
        };

        if let Some(parent_key) = resolved
            && parent_key != *ckey
        {
            if parent_key.0 != ckey.0 {
                report.workspace_links.cross_file_superclasses += 1;
            }
            needed_ancestors.insert(parent_key.clone());
            super_map.insert(ckey.clone(), parent_key);
        }
    }

    // Transitive inherited fields per class
    let mut resolved_fields: BTreeMap<JavaClassKey, JavaFieldMap> = BTreeMap::new();
    for ckey in class_decls.keys() {
        resolved_fields.insert(
            ckey.clone(),
            resolve_java_inherited_fields(ckey, &own_fields, &super_map),
        );
    }

    // Pass 1b: Collect method clear summaries for referenced ancestor classes
    let mut class_method_clears: BTreeMap<JavaClassKey, BTreeMap<String, MethodClearSummary>> =
        BTreeMap::new();
    for anc_key in &needed_ancestors {
        let Some(cls) = class_decls.get(anc_key) else {
            continue;
        };
        let Some(fdefs) = resolved_fields.get(anc_key) else {
            continue;
        };
        let known: BTreeMap<String, &'static str> = fdefs
            .iter()
            .map(|(k, (_, kind))| (k.clone(), *kind))
            .collect();
        class_method_clears.insert(
            anc_key.clone(),
            collect_java_class_method_clears(
                cls,
                &known,
                options.v06_go_java_precision_enabled(),
                &file_models[anc_key.0],
            ),
        );
    }

    // Pass 2: Full path-sensitive CFG analysis per class
    for (ckey, cls) in &class_decls {
        if cls.is_record {
            continue;
        }
        let file = files[ckey.0].0;
        let fdefs = resolved_fields.get(ckey).cloned().unwrap_or_default();
        let atom_ints = own_atomic_ints.get(ckey).cloned().unwrap_or_default();
        let ancestor_clears = collect_java_ancestor_clears(ckey, &super_map, &class_method_clears);

        analyze_java_class(
            file,
            ckey.0,
            cls,
            fdefs,
            atom_ints,
            &ancestor_clears,
            &file_models[ckey.0],
            options,
            report,
        );
    }
}

pub(crate) fn classify_java_field_type(
    ty: &str,
    init: Option<&JavaExpr>,
    pkg_enums: &BTreeMap<String, Vec<String>>,
    nested_enums: &BTreeMap<String, Vec<String>>,
    all_enums: &BTreeMap<String, Vec<String>>,
    v06_precision: bool,
) -> Option<&'static str> {
    let base = java_simple_type_name(ty);
    if base.is_empty() {
        return None;
    }
    if matches!(base.as_str(), "boolean" | "Boolean") {
        return Some("bool");
    }
    if base == "AtomicBoolean" {
        return Some("atomic_bool");
    }
    if is_java_atomic_int_type(ty, v06_precision)
        || matches!(base.as_str(), "AtomicInteger" | "AtomicLong")
    {
        return None;
    }
    if matches!(
        base.as_str(),
        "Map"
            | "HashMap"
            | "ConcurrentHashMap"
            | "LinkedHashMap"
            | "TreeMap"
            | "WeakHashMap"
            | "Set"
            | "HashSet"
            | "LinkedHashSet"
            | "TreeSet"
            | "CopyOnWriteArraySet"
            | "List"
            | "ArrayList"
            | "LinkedList"
            | "CopyOnWriteArrayList"
            | "Queue"
            | "Deque"
            | "ArrayDeque"
            | "ConcurrentLinkedQueue"
            | "LinkedBlockingQueue"
            | "ArrayBlockingQueue"
            | "BlockingQueue"
            | "PriorityQueue"
            | "Collection"
            | "Vector"
            | "Stack"
    ) {
        return Some("collection");
    }
    if matches!(
        base.as_str(),
        "Timer" | "ScheduledFuture" | "ScheduledExecutorService" | "TimerTask"
    ) {
        return Some("timer");
    }
    if matches!(
        base.as_str(),
        "Future"
            | "CompletableFuture"
            | "ExecutorService"
            | "Thread"
            | "Socket"
            | "ServerSocket"
            | "Channel"
            | "SocketChannel"
            | "Selector"
            | "InputStream"
            | "OutputStream"
            | "Reader"
            | "Writer"
            | "Closeable"
            | "AutoCloseable"
            | "Connection"
            | "Session"
            | "Subscription"
            | "Flow"
    ) || (!v06_precision
        && matches!(
            base.as_str(),
            "Lock" | "ReentrantLock" | "ReadWriteLock" | "Semaphore" | "CountDownLatch"
        ))
    {
        return Some("handle");
    }
    if nested_enums.contains_key(&base)
        || pkg_enums.contains_key(&base)
        || all_enums.contains_key(&base)
    {
        return Some("enum");
    }
    if matches!(base.as_str(), "Optional" | "AtomicReference") {
        return Some("option");
    }
    // Nullable reference field initialized explicitly to `null` (excluding primitives & String/numbers)
    if matches!(init, Some(JavaExpr::Null { .. }))
        && !matches!(
            base.as_str(),
            "byte" | "short" | "int" | "long" | "float" | "double" | "char" | "String" | "Integer"
                | "Long" | "Double" | "Float" | "Object"
        )
    {
        return Some("option");
    }
    None
}

fn is_java_atomic_int_type(ty: &str, v06_precision: bool) -> bool {
    let base = java_simple_type_name(ty);
    if v06_precision {
        base == "AtomicInteger"
    } else {
        matches!(base.as_str(), "AtomicInteger" | "AtomicLong")
    }
}

fn resolve_java_inherited_fields(
    ckey: &JavaClassKey,
    own_fields: &BTreeMap<JavaClassKey, JavaFieldMap>,
    super_map: &BTreeMap<JavaClassKey, JavaClassKey>,
) -> JavaFieldMap {
    fn dfs(
        cur: &JavaClassKey,
        own_fields: &BTreeMap<JavaClassKey, JavaFieldMap>,
        super_map: &BTreeMap<JavaClassKey, JavaClassKey>,
        visited: &mut BTreeSet<JavaClassKey>,
        out: &mut JavaFieldMap,
    ) {
        if !visited.insert(cur.clone()) {
            return;
        }
        if let Some(parent) = super_map.get(cur) {
            dfs(parent, own_fields, super_map, visited, out);
        }
        if let Some(fmap) = own_fields.get(cur) {
            for (k, v) in fmap {
                out.insert(k.clone(), v.clone());
            }
        }
    }
    let mut out = BTreeMap::new();
    let mut visited = BTreeSet::new();
    dfs(ckey, own_fields, super_map, &mut visited, &mut out);
    out
}

fn collect_java_ancestor_clears(
    ckey: &JavaClassKey,
    super_map: &BTreeMap<JavaClassKey, JavaClassKey>,
    class_method_clears: &BTreeMap<JavaClassKey, BTreeMap<String, MethodClearSummary>>,
) -> BTreeMap<String, (usize, MethodClearSummary)> {
    let mut out = BTreeMap::new();
    let mut visited = BTreeSet::new();
    visited.insert(ckey.clone());
    let mut cur = super_map.get(ckey).cloned();
    while let Some(anc) = cur {
        if !visited.insert(anc.clone()) {
            break;
        }
        if let Some(cmap) = class_method_clears.get(&anc) {
            for (mname, sum) in cmap {
                out.entry(mname.clone()).or_insert((anc.0, sum.clone()));
            }
        }
        cur = super_map.get(&anc).cloned();
    }
    out
}

fn collect_java_class_method_clears(
    cls: &JavaClassDecl,
    known_fields: &BTreeMap<String, &'static str>,
    v06_precision: bool,
    file_models: &ActiveFileModels,
) -> BTreeMap<String, MethodClearSummary> {
    let field_updaters = extract_java_field_updaters(cls);
    let mut raw: BTreeMap<String, MethodClearSummary> = BTreeMap::new();
    let mut calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for m in &cls.methods {
        if m.is_constructor || m.is_static {
            continue;
        }
        let mut cfg = JavaMethodCfg::new(
            known_fields,
            &field_updaters,
            &m.params,
            v06_precision,
            file_models,
        );
        cfg.analyze_stmts(&m.body, false, false);
        raw.insert(
            m.name.clone(),
            MethodClearSummary {
                clears: cfg.clears,
                whole_clears: cfg.whole_clears,
                bulk_clears: cfg.bulk_clears,
            },
        );
        calls.insert(m.name.clone(), cfg.self_calls);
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
fn analyze_java_class(
    file: &str,
    file_idx: usize,
    cls: &JavaClassDecl,
    field_defs: JavaFieldMap,
    atomic_int_fields: BTreeSet<String>,
    ancestor_clears: &BTreeMap<String, (usize, MethodClearSummary)>,
    file_models: &ActiveFileModels,
    options: ScanOptions,
    report: &mut AstScanReport,
) {
    let class_name = &cls.name;
    let class_line = cls.line;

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

    let mut methods: Vec<MethodFieldSummary> = Vec::new();
    let mut method_super_calls: Vec<BTreeSet<String>> = Vec::new();
    let mut deferred_early_throws: Vec<(usize, String, String, Vec<String>)> = Vec::new();
    let mut effectful_removed_cols: BTreeSet<String> = BTreeSet::new();
    let mut atomic_int_mutated: BTreeSet<String> = BTreeSet::new();
    let mut atomic_int_guarded: BTreeSet<String> = BTreeSet::new();

    let field_updaters = extract_java_field_updaters(cls);
    let v06_precision = options.v06_go_java_precision_enabled();
    for m in &cls.methods {
        if m.is_static {
            continue;
        }
        let mut cfg = JavaMethodCfg::new(
            &known_fields,
            &field_updaters,
            &m.params,
            v06_precision,
            file_models,
        );
        cfg.field_types = field_tracks
            .iter()
            .map(|(k, sf)| (k.clone(), java_simple_type_name(&sf.ty)))
            .collect();
        cfg.atomic_int_fields = atomic_int_fields.clone();
        cfg.analyze_stmts(&m.body, false, false);

        if !m.is_constructor {
            for f in &cfg.populates {
                if let Some(sf) = field_tracks.get_mut(f) {
                    sf.populated_in.insert(m.name.clone());
                }
            }
            for f in &cfg.clears {
                if let Some(sf) = field_tracks.get_mut(f) {
                    sf.cleared_in.insert(m.name.clone());
                }
            }
            for f in &cfg.reads {
                if let Some(sf) = field_tracks.get_mut(f) {
                    sf.read_in.insert(m.name.clone());
                }
            }
            for f in &cfg.guards {
                if let Some(sf) = field_tracks.get_mut(f) {
                    sf.guarded_in.insert(m.name.clone());
                }
            }
        }
        effectful_removed_cols.extend(cfg.effectful_removed_cols.iter().cloned());
        atomic_int_mutated.extend(cfg.atomic_int_mutated.iter().cloned());
        atomic_int_guarded.extend(cfg.atomic_int_guarded.iter().cloned());

        let method_scope = if m.is_private {
            "internal_only"
        } else {
            "public"
        };
        let is_sink_return = m.return_type == "void" || m.return_type == "Void";
        let clears_resource = cfg.clears.iter().any(|f| {
            known_fields
                .get(f)
                .is_some_and(|k| matches!(*k, "collection" | "timer" | "handle"))
        });
        let is_fluent_builder_step = if v06_precision {
            !m.is_constructor
                && java_simple_type_name(&m.return_type) == *class_name
                && !clears_resource
                && method_returns_this(m)
        } else {
            !m.is_constructor
                && java_simple_type_name(&m.return_type) == *class_name
                && cfg.clears.is_empty()
                && cfg.guards.is_empty()
                && method_returns_this(m)
        };

        if !m.is_constructor && !cfg.early_throw_torn_fields.is_empty() {
            let fields: Vec<String> = cfg.early_throw_torn_fields.iter().cloned().collect();
            deferred_early_throws.push((
                cfg.first_throw_line.unwrap_or(m.line),
                m.name.clone(),
                method_scope.to_string(),
                fields,
            ));
        }

        if !m.is_constructor && !cfg.interrupt_cancel_torn_fields.is_empty() {
            let fields: Vec<String> = cfg.interrupt_cancel_torn_fields.iter().cloned().collect();
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::AsyncAwaitCancelUnsafe,
                patterns: Vec::new(),
                language: Language::Java,
                file: file.to_string(),
                line: cfg.first_blocking_hazard_line.unwrap_or(m.line),
                type_name: class_name.clone(),
                method_name: Some(m.name.clone()),
                caller_scope: Some(method_scope.to_string()),
                fields: fields.clone(),
                summary: format!(
                    "Java `{class_name}.{}()` mutates [{}] before a blocking/interruptible call and restores after without `try/finally` — `InterruptedException`/`CancellationException` leaves torn/leaked state",
                    m.name,
                    fields.join(", ")
                ),
                fix_hint: "Move cleanup/state restoration into a `finally` block so thread interruption or future cancellation cannot bypass cleanup.".to_string(),
            });
        }

        method_super_calls.push(cfg.super_calls);
        methods.push(MethodFieldSummary {
            method_name: m.name.clone(),
            line: m.line,
            is_async: cfg.blocking_points > 0,
            is_constructor: m.is_constructor,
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

    // Intra-class & cross-file `super.*` call-graph propagation (4-hop fixed-point in v0.6+,
    // 1-hop in OFF baseline) + pure sink-teardown discovery
    let direct_names: BTreeSet<String> = methods.iter().map(|m| m.method_name.clone()).collect();
    for (m, super_calls) in methods.iter_mut().zip(method_super_calls.iter()) {
        let calls: Vec<String> = m.self_calls.iter().cloned().collect();
        for callee in calls {
            if !direct_names.contains(&callee)
                && let Some((anc_idx, sub)) = ancestor_clears.get(&callee)
            {
                m.clears.extend(sub.clears.iter().cloned());
                m.whole_clears.extend(sub.whole_clears.iter().cloned());
                m.bulk_clears.extend(sub.bulk_clears.iter().cloned());
                if *anc_idx != file_idx {
                    report.workspace_links.cross_file_super_calls += 1;
                }
            }
        }
        for sup_callee in super_calls {
            if let Some((anc_idx, sub)) = ancestor_clears.get(sup_callee) {
                m.clears.extend(sub.clears.iter().cloned());
                m.whole_clears.extend(sub.whole_clears.iter().cloned());
                m.bulk_clears.extend(sub.bulk_clears.iter().cloned());
                if *anc_idx != file_idx {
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
        if !m.is_constructor && m.is_sink_return {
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
            let single_res_class = v06_precision && tracked_res_count <= 1;
            if whole_clears_res
                && !populates_res
                && (bulk_clears_res || multi_field_teardown || single_res_class)
            {
                m.is_teardown = true;
            }
        }
        if options.heuristic_audit
            && !m.is_teardown
            && !m.is_constructor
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

    // Pass C (deferred): early `throw` state tear outside `try/finally` (via frozen transition_kernel)
    let java_monotonic_latches: BTreeSet<String> = {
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
    for (tline, mname, method_scope, raw_fields) in deferred_early_throws {
        let fields = ilvm_core::transition_kernel::evaluate_early_fault_tear(
            &ilvm_core::transition_kernel::EarlyFaultTransitionIr {
                mutated_before_fault: raw_fields.into_iter().collect(),
                rolled_back_on_fault: BTreeSet::new(),
                monotonic_latch_fields: java_monotonic_latches.clone(),
            },
        );
        if !fields.is_empty() {
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::EarlyReturnStateTear,
                patterns: Vec::new(),
                language: Language::Java,
                file: file.to_string(),
                line: tline,
                type_name: class_name.clone(),
                method_name: Some(mname.clone()),
                caller_scope: Some(method_scope),
                fields: fields.clone(),
                summary: format!(
                    "Java `{class_name}.{mname}()` mutates [{}] before an unguarded `throw` without `try/finally` rollback",
                    fields.join(", ")
                ),
                fix_hint: "Wrap state mutation + fallible operations in `try { ... } finally { ... }` or commit state only after checks succeed.".to_string(),
            });
        }
    }

    // Pure DTO / Fluent Builder suppression
    let non_ctor_mutating: Vec<&MethodFieldSummary> = methods
        .iter()
        .filter(|m| !m.is_constructor && (!m.populates.is_empty() || !m.clears.is_empty()))
        .collect();
    if !non_ctor_mutating.is_empty()
        && non_ctor_mutating.iter().all(|m| m.is_fluent_builder_step)
    {
        return;
    }

    // Pass A: Implicit FSM (`multi_flag`, `atomic_encoded`, `coupled_collections`)
    let active_fields: Vec<AstStateField> = field_tracks
        .values()
        .filter(|sf| sf.kind != "atomic_updater_int" && sf.is_active_state_var())
        .cloned()
        .collect();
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
            language: Language::Java,
            file: file.to_string(),
            line: class_line,
            type_name: class_name.clone(),
            method_name: None,
            caller_scope: None,
            fields: field_names.clone(),
            summary: format!(
                "class `{class_name}` [{}]: ~{combo_states} implicit states across {} active fields [{}]",
                patterns.join(", "),
                field_names.len(),
                field_names.join(", ")
            ),
            fix_hint: format!(
                "Consolidate lifecycle booleans/Atomics/collections into an explicit enum FSM (run `ilvm fsm-scan --scaffold {class_name}`)."
            ),
        });

        report.matrices.push(TypeStateMatrix {
            file: file.to_string(),
            line: class_line,
            language: Language::Java,
            type_name: class_name.clone(),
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
            file: file.to_string(),
            line: class_line,
            language: Language::Java,
            type_name: class_name.clone(),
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
            language: Language::Java,
            file: file.to_string(),
            line: class_line,
            type_name: class_name.clone(),
            method_name: Some(asym.teardown_names.join(",")),
            caller_scope: None,
            fields: asym.uncleaned_fields.clone(),
            summary: format!(
                "class `{class_name}` teardown [{}] does not clear tracked resource(s)/map(s)/timer(s) [{}]",
                asym.teardown_names.join(", "),
                asym.uncleaned_fields.join(", ")
            ),
            fix_hint: "Clear all Maps/Sets/Lists, cancel ScheduledFutures/Timers, and close/shutdown handles in teardown paths.".to_string(),
        });
    } else if !lifecycle_verdict.missing_teardown_fields.is_empty() {
        let missing = lifecycle_verdict.missing_teardown_fields;
        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::MissingTeardownCleanup,
            patterns: Vec::new(),
            language: Language::Java,
            file: file.to_string(),
            line: class_line,
            type_name: class_name.clone(),
            method_name: None,
            caller_scope: None,
            fields: missing.clone(),
            summary: format!(
                "class `{class_name}` stores effectfully-released resources in [{}] without any bulk `.clear()`/`close()` teardown method",
                missing.join(", ")
            ),
            fix_hint: "Implement `AutoCloseable.close()` to release every remaining entry and clear the collection.".to_string(),
        });
    }
}

fn method_returns_this(m: &JavaMethodDecl) -> bool {
    matches!(
        m.body.last(),
        Some(JavaStmt::Return {
            value: Some(JavaExpr::This { .. }),
            ..
        })
    )
}

// ---------------------------------------------------------------------------
// Path-Sensitive Java Method CFG Analyzer
// ---------------------------------------------------------------------------

struct JavaMethodCfg<'a> {
    known_fields: &'a BTreeMap<String, &'static str>,
    field_updaters: &'a BTreeMap<String, (String, &'static str)>,
    v06_precision: bool,
    file_models: &'a ActiveFileModels,
    field_types: BTreeMap<String, String>,
    local_types: BTreeMap<String, String>,
    shadowed: BTreeSet<String>,
    atomic_int_fields: BTreeSet<String>,
    reads: BTreeSet<String>,
    guards: BTreeSet<String>,
    populates: BTreeSet<String>,
    clears: BTreeSet<String>,
    whole_clears: BTreeSet<String>,
    bulk_clears: BTreeSet<String>,
    self_calls: BTreeSet<String>,
    super_calls: BTreeSet<String>,
    mutated_so_far: BTreeSet<String>,
    mutated_before_blocking: BTreeSet<String>,
    early_throw_torn_fields: BTreeSet<String>,
    first_throw_line: Option<usize>,
    interrupt_cancel_torn_fields: BTreeSet<String>,
    first_blocking_hazard_line: Option<usize>,
    blocking_points: usize,
    early_exits: usize,
    removed_local_to_col: BTreeMap<String, String>,
    effectful_removed_cols: BTreeSet<String>,
    atomic_int_mutated: BTreeSet<String>,
    atomic_int_guarded: BTreeSet<String>,
}

impl<'a> JavaMethodCfg<'a> {
    fn new(
        known_fields: &'a BTreeMap<String, &'static str>,
        field_updaters: &'a BTreeMap<String, (String, &'static str)>,
        params: &[crate::java_parser::JavaParam],
        v06_precision: bool,
        file_models: &'a ActiveFileModels,
    ) -> Self {
        let shadowed: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
        let local_types: BTreeMap<String, String> = params
            .iter()
            .map(|p| (p.name.clone(), java_simple_type_name(&p.ty)))
            .collect();
        Self {
            known_fields,
            field_updaters,
            v06_precision,
            file_models,
            field_types: BTreeMap::new(),
            local_types,
            shadowed,
            atomic_int_fields: BTreeSet::new(),
            reads: BTreeSet::new(),
            guards: BTreeSet::new(),
            populates: BTreeSet::new(),
            clears: BTreeSet::new(),
            whole_clears: BTreeSet::new(),
            bulk_clears: BTreeSet::new(),
            self_calls: BTreeSet::new(),
            super_calls: BTreeSet::new(),
            mutated_so_far: BTreeSet::new(),
            mutated_before_blocking: BTreeSet::new(),
            early_throw_torn_fields: BTreeSet::new(),
            first_throw_line: None,
            interrupt_cancel_torn_fields: BTreeSet::new(),
            first_blocking_hazard_line: None,
            blocking_points: 0,
            early_exits: 0,
            removed_local_to_col: BTreeMap::new(),
            effectful_removed_cols: BTreeSet::new(),
            atomic_int_mutated: BTreeSet::new(),
            atomic_int_guarded: BTreeSet::new(),
        }
    }

    fn field_name(&self, expr: &JavaExpr) -> Option<String> {
        match expr {
            JavaExpr::FieldAccess { object, field, .. }
                if matches!(object.as_ref(), JavaExpr::This { .. }) =>
            {
                Some(field.clone())
            }
            JavaExpr::Ident { name, .. }
                if !self.shadowed.contains(name)
                    && (self.known_fields.contains_key(name)
                        || self.atomic_int_fields.contains(name)) =>
            {
                Some(name.clone())
            }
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

    fn mark_clear(&mut self, field: &str, whole: bool, bulk: bool, in_finally: bool) {
        if self.known_fields.contains_key(field) {
            self.clears.insert(field.to_string());
            if whole {
                self.whole_clears.insert(field.to_string());
            }
            if bulk {
                self.bulk_clears.insert(field.to_string());
            }
            self.mutated_so_far.remove(field);
            if !in_finally
                && self.blocking_points > 0
                && self.mutated_before_blocking.contains(field)
            {
                self.interrupt_cancel_torn_fields.insert(field.to_string());
            }
        }
    }

    fn analyze_stmts(&mut self, stmts: &[JavaStmt], protected_by_finally: bool, in_finally: bool) {
        for stmt in stmts {
            self.analyze_stmt(stmt, protected_by_finally, in_finally);
        }
    }

    fn analyze_stmt(&mut self, stmt: &JavaStmt, protected_by_finally: bool, in_finally: bool) {
        match stmt {
            JavaStmt::Block { stmts, .. } | JavaStmt::Synchronized { body: stmts, .. } => {
                let saved_shadow = self.shadowed.clone();
                self.analyze_stmts(stmts, protected_by_finally, in_finally);
                self.shadowed = saved_shadow;
            }
            JavaStmt::LocalVar { ty, decls, .. } => {
                let simple_ty = java_simple_type_name(ty);
                for (name, init) in decls {
                    if let Some(expr) = init {
                        self.track_removed_collection_local(name, expr);
                        self.scan_expr(expr, false, protected_by_finally, in_finally);
                    }
                    self.shadowed.insert(name.clone());
                    if !simple_ty.is_empty() {
                        self.local_types.insert(name.clone(), simple_ty.clone());
                    }
                }
            }
            JavaStmt::Expr { expr, .. } => {
                self.scan_expr(expr, false, protected_by_finally, in_finally);
            }
            JavaStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let before_cond = self.mutated_so_far.clone();
                self.scan_expr(cond, true, protected_by_finally, in_finally);
                let saved = self.mutated_so_far.clone();
                // Negated boolean-returning mutation guard (`if (!col.add(x))` / `if (!cas(...))`):
                // entering `then_body` means the mutation returned `false` (did NOT mutate the field).
                let negated_failed = self.negated_boolean_guard_fields(cond);
                if !negated_failed.is_empty() {
                    for f in &negated_failed {
                        if !before_cond.contains(f) {
                            self.mutated_so_far.remove(f);
                        }
                    }
                }
                self.analyze_stmts(then_body, protected_by_finally, in_finally);
                let after_then = std::mem::replace(&mut self.mutated_so_far, saved.clone());
                self.analyze_stmts(else_body, protected_by_finally, in_finally);
                let after_else = self.mutated_so_far.clone();
                let then_exits = java_stmts_exit(then_body);
                let else_exits = java_stmts_exit(else_body);
                self.mutated_so_far = match (then_exits, else_exits) {
                    (true, true) => BTreeSet::new(),
                    (true, false) => after_else,
                    (false, true) => after_then,
                    (false, false) => after_then.union(&after_else).cloned().collect(),
                };
            }
            JavaStmt::Loop { cond, body, .. } => {
                if let Some(c) = cond {
                    self.scan_expr(c, true, protected_by_finally, in_finally);
                }
                self.analyze_stmts(body, protected_by_finally, in_finally);
            }
            JavaStmt::Switch {
                selector, cases, ..
            } => {
                self.scan_expr(selector, true, protected_by_finally, in_finally);
                let saved = self.mutated_so_far.clone();
                let mut merged = BTreeSet::new();
                for c in cases {
                    self.mutated_so_far = saved.clone();
                    self.analyze_stmts(&c.body, protected_by_finally, in_finally);
                    if !java_stmts_exit(&c.body) {
                        merged.extend(self.mutated_so_far.iter().cloned());
                    }
                }
                self.mutated_so_far = merged;
            }
            JavaStmt::Try {
                resources,
                body,
                catches,
                finally_body,
                ..
            } => {
                let has_finally = !finally_body.is_empty();
                let inner_protected = protected_by_finally || has_finally;
                let saved_shadow = self.shadowed.clone();
                self.analyze_stmts(resources, inner_protected, in_finally);

                let before_try = self.mutated_so_far.clone();
                let early_throws_before_try = self.early_throw_torn_fields.clone();
                let blocking_before = self.blocking_points;
                self.analyze_stmts(body, inner_protected, in_finally);
                let try_had_blocking = self.blocking_points > blocking_before;

                let catches_interrupt = catches.iter().any(|cc| {
                    cc.types.iter().any(|t| {
                        matches!(
                            t.as_str(),
                            "InterruptedException" | "Throwable" | "Exception"
                        )
                    })
                });
                let mut catch_clears = BTreeSet::new();
                for cc in catches {
                    let prev_clears = self.clears.clone();
                    let prev_early_throws = self.early_throw_torn_fields.clone();
                    let catches_broad = cc.types.iter().any(|t| {
                        matches!(t.as_str(), "Throwable" | "Exception" | "RuntimeException")
                    });
                    let saved_mut = self.mutated_so_far.clone();
                    self.mutated_so_far = before_try.clone();
                    self.analyze_stmts(&cc.body, inner_protected, in_finally);
                    for f in self.clears.difference(&prev_clears) {
                        catch_clears.insert(f.clone());
                        if self.v06_precision
                            && (!prev_early_throws.contains(f)
                                || (catches_broad && !early_throws_before_try.contains(f)))
                        {
                            self.early_throw_torn_fields.remove(f);
                        }
                    }
                    self.mutated_so_far = saved_mut;
                }

                let mut finally_clears = BTreeSet::new();
                if has_finally {
                    let prev_clears = self.clears.clone();
                    self.analyze_stmts(finally_body, protected_by_finally, true);
                    for f in self.clears.difference(&prev_clears) {
                        finally_clears.insert(f.clone());
                    }
                    for f in &finally_clears {
                        self.mutated_before_blocking.remove(f);
                        self.interrupt_cancel_torn_fields.remove(f);
                        self.early_throw_torn_fields.remove(f);
                    }
                }

                // If `try` had a blocking call and a `catch` cleaned up a field (e.g. `catch (RuntimeException)`)
                // WITHOUT catching `InterruptedException`/`Throwable` AND without `finally`, that field
                // leaks on `InterruptedException` (exact Java analog of Python `CancelledError`!).
                if try_had_blocking && !has_finally && !catches_interrupt {
                    for f in &catch_clears {
                        if self.mutated_before_blocking.contains(f) {
                            self.interrupt_cancel_torn_fields.insert(f.clone());
                        }
                    }
                }
                self.shadowed = saved_shadow;
            }
            JavaStmt::Throw { line, expr } => {
                self.scan_expr(expr, false, protected_by_finally, in_finally);
                self.early_exits += 1;
                if !protected_by_finally && !in_finally {
                    for f in &self.mutated_so_far {
                        self.early_throw_torn_fields.insert(f.clone());
                        self.first_throw_line.get_or_insert(*line);
                    }
                }
            }
            JavaStmt::Return { value, .. } => {
                if let Some(v) = value {
                    self.scan_expr(v, false, protected_by_finally, in_finally);
                }
            }
            JavaStmt::Assert { cond, .. } => {
                self.scan_expr(cond, false, protected_by_finally, in_finally);
            }
            JavaStmt::Branch { .. } => {}
        }
    }

    fn track_removed_collection_local(&mut self, local: &str, expr: &JavaExpr) {
        if let JavaExpr::Call {
            receiver: Some(recv),
            method,
            ..
        } = expr
            && matches!(method.as_str(), "remove" | "poll" | "pop" | "get")
            && let Some(rf) = self.field_name(recv)
            && self.known_fields.get(&rf) == Some(&"collection")
        {
            self.removed_local_to_col.insert(local.to_string(), rf);
        }
    }

    fn scan_expr(
        &mut self,
        expr: &JavaExpr,
        in_guard: bool,
        protected_by_finally: bool,
        in_finally: bool,
    ) {
        match expr {
            JavaExpr::Ident { .. } | JavaExpr::FieldAccess { .. } => {
                if let Some(rf) = self.field_name(expr) {
                    if self.known_fields.contains_key(&rf) {
                        self.reads.insert(rf.clone());
                        if in_guard {
                            self.guards.insert(rf);
                        }
                    } else if self.atomic_int_fields.contains(&rf) && in_guard {
                        self.atomic_int_guarded.insert(rf);
                    }
                } else if let JavaExpr::FieldAccess { object, .. } = expr {
                    self.scan_expr(object, in_guard, protected_by_finally, in_finally);
                }
            }
            JavaExpr::Assign { left, right, .. } => {
                self.scan_expr(right, false, protected_by_finally, in_finally);
                if let Some(rf) = self.field_name(left) {
                    let fkind = self.known_fields.get(&rf).copied().unwrap_or("");
                    if is_java_clear_rhs(right, fkind) {
                        let is_bulk = matches!(fkind, "collection" | "timer" | "handle")
                            || matches!(right.as_ref(), JavaExpr::Null { .. });
                        self.mark_clear(&rf, true, is_bulk, in_finally);
                    } else {
                        self.mark_populate(&rf);
                    }
                }
            }
            JavaExpr::Call {
                line,
                receiver,
                method,
                args,
            } => {
                // Detect blocking / interruptible calls purely by stdlib method & declared receiver type
                // (zero identifier wordlists — strictly alpha-invariant!)
                if self.is_blocking_call(receiver.as_deref(), method, args) {
                    self.blocking_points += 1;
                    if !protected_by_finally && !self.mutated_so_far.is_empty() {
                        self.mutated_before_blocking
                            .extend(self.mutated_so_far.iter().cloned());
                        self.first_blocking_hazard_line.get_or_insert(*line);
                    }
                }

                match receiver.as_deref() {
                    None | Some(JavaExpr::This { .. }) => {
                        self.self_calls.insert(method.clone());
                    }
                    Some(JavaExpr::Super { .. }) => {
                        self.super_calls.insert(method.clone());
                    }
                    Some(recv) => {
                        // Effectful release on a local removed from a collection (`item.close()`)
                        if let JavaExpr::Ident { name: loc, .. } = recv
                            && (is_java_release_method(method)
                                || self.file_models.is_release_method(method))
                            && let Some(col) = self.removed_local_to_col.get(loc).cloned()
                        {
                            self.effectful_removed_cols.insert(col);
                        }
                        // Modeled static/module release call (`Helper.release(this.field)`)
                        if let JavaExpr::Ident { name: recv_ident, .. } = recv
                            && self.file_models.is_static_release_call(recv_ident, method)
                            && let Some(arg0) = args.first()
                            && let Some(rf) = self.field_name(arg0)
                        {
                            self.mark_clear(&rf, true, true, in_finally);
                        }
                        // JDK `Atomic{Integer,Long,Reference}FieldUpdater` / `VarHandle` call targeting `this`
                        if let Some((target_field, _)) = self.updater_target_for_call(recv, args) {
                            match method.as_str() {
                                "get" | "getVolatile" | "getAcquire" | "getOpaque" => {
                                    self.reads.insert(target_field.clone());
                                    if in_guard {
                                        self.guards.insert(target_field);
                                    }
                                }
                                "getAndIncrement" | "incrementAndGet" | "getAndUpdate"
                                | "updateAndGet" | "getAndAccumulate" | "accumulateAndGet"
                                | "getAndBitwiseOr" | "getAndBitwiseOrAcquire"
                                | "getAndBitwiseOrRelease" | "getAndBitwiseXor"
                                | "getAndBitwiseXorAcquire" | "getAndBitwiseXorRelease" => {
                                    if in_guard {
                                        self.guards.insert(target_field.clone());
                                    }
                                    self.mark_populate(&target_field);
                                }
                                "getAndDecrement" | "decrementAndGet" | "getAndBitwiseAnd"
                                | "getAndBitwiseAndAcquire" | "getAndBitwiseAndRelease" => {
                                    if in_guard {
                                        self.guards.insert(target_field.clone());
                                    }
                                    self.mark_clear(&target_field, false, false, in_finally);
                                }
                                "addAndGet" | "getAndAdd" | "getAndAddAcquire"
                                | "getAndAddRelease" => {
                                    if in_guard {
                                        self.guards.insert(target_field.clone());
                                    }
                                    if args.get(1).is_some_and(is_java_negative_expr) {
                                        self.mark_clear(&target_field, false, false, in_finally);
                                    } else {
                                        self.mark_populate(&target_field);
                                    }
                                }
                                "set" | "lazySet" | "setVolatile" | "setRelease" | "setOpaque"
                                | "getAndSet" | "getAndSetAcquire" | "getAndSetRelease" => {
                                    if in_guard {
                                        self.guards.insert(target_field.clone());
                                    }
                                    if args.get(1).is_some_and(is_java_zero_or_null_expr) {
                                        self.mark_clear(&target_field, true, false, in_finally);
                                    } else {
                                        self.mark_populate(&target_field);
                                    }
                                }
                                "compareAndSet" | "weakCompareAndSet"
                                | "weakCompareAndSetPlain" | "weakCompareAndSetAcquire"
                                | "weakCompareAndSetRelease" | "compareAndExchange"
                                | "compareAndExchangeAcquire" | "compareAndExchangeRelease" => {
                                    if in_guard {
                                        self.guards.insert(target_field.clone());
                                    }
                                    if args.get(2).is_some_and(is_java_zero_or_null_expr) {
                                        self.mark_clear(&target_field, true, false, in_finally);
                                    } else {
                                        self.mark_populate(&target_field);
                                    }
                                }
                                _ => {}
                            }
                            for a in args.iter().skip(1) {
                                self.scan_expr(a, false, protected_by_finally, in_finally);
                            }
                            return;
                        }
                        if let Some(rf) = self.field_name(recv) {
                            match method.as_str() {
                                "get" | "isEmpty" | "size" | "containsKey" | "contains"
                                | "isPresent" | "isDone" | "isCancelled" => {
                                    if self.known_fields.contains_key(&rf) {
                                        self.reads.insert(rf.clone());
                                        if in_guard {
                                            self.guards.insert(rf);
                                        }
                                    } else if self.atomic_int_fields.contains(&rf) && in_guard {
                                        self.atomic_int_guarded.insert(rf);
                                    }
                                }
                                "set" | "lazySet" | "getAndSet" => {
                                    if self.atomic_int_fields.contains(&rf) {
                                        self.atomic_int_mutated.insert(rf);
                                    } else if args.first().is_some_and(|a| {
                                        matches!(
                                            a,
                                            JavaExpr::Bool { value: false, .. }
                                                | JavaExpr::Null { .. }
                                        )
                                    }) {
                                        self.mark_clear(&rf, true, false, in_finally);
                                    } else {
                                        self.mark_populate(&rf);
                                    }
                                }
                                "compareAndSet" | "weakCompareAndSet" => {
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
                                            matches!(
                                                a,
                                                JavaExpr::Bool { value: false, .. }
                                                    | JavaExpr::Null { .. }
                                            )
                                        }) {
                                            self.mark_clear(&rf, true, false, in_finally);
                                        } else {
                                            self.mark_populate(&rf);
                                        }
                                    }
                                }
                                "incrementAndGet" | "decrementAndGet" | "addAndGet"
                                | "getAndIncrement" | "getAndDecrement" => {
                                    if !self.v06_precision && self.atomic_int_fields.contains(&rf) {
                                        self.atomic_int_mutated.insert(rf);
                                    }
                                }
                                "put" | "putIfAbsent" | "add" | "addAll" | "offer" | "push"
                                | "schedule" | "scheduleAtFixedRate" | "scheduleWithFixedDelay"
                                | "submit" | "execute" | "lock" | "acquire" => {
                                    self.mark_populate(&rf);
                                }
                                "remove" | "poll" | "pop" => {
                                    self.mark_clear(&rf, false, false, in_finally);
                                }
                                "clear" => {
                                    self.mark_clear(&rf, true, true, in_finally);
                                }
                                m if is_java_release_method(m)
                                    || self.file_models.is_release_method(m) =>
                                {
                                    self.mark_clear(&rf, true, true, in_finally);
                                }
                                m if self.file_models.is_populate_method(m) => {
                                    self.mark_populate(&rf);
                                }
                                _ => {
                                    self.scan_expr(recv, in_guard, protected_by_finally, in_finally);
                                }
                            }
                            for a in args {
                                self.scan_expr(a, false, protected_by_finally, in_finally);
                            }
                            return;
                        }
                        self.scan_expr(recv, false, protected_by_finally, in_finally);
                    }
                }
                for a in args {
                    self.scan_expr(a, false, protected_by_finally, in_finally);
                }
            }
            JavaExpr::New { args, .. } => {
                for a in args {
                    self.scan_expr(a, false, protected_by_finally, in_finally);
                }
            }
            JavaExpr::Unary { expr, .. } | JavaExpr::Cast { expr, .. } | JavaExpr::InstanceOf { expr, .. } => {
                self.scan_expr(expr, in_guard, protected_by_finally, in_finally);
            }
            JavaExpr::Binary { left, right, .. } => {
                self.scan_expr(left, in_guard, protected_by_finally, in_finally);
                self.scan_expr(right, in_guard, protected_by_finally, in_finally);
            }
            JavaExpr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => {
                self.scan_expr(cond, true, protected_by_finally, in_finally);
                self.scan_expr(then_expr, in_guard, protected_by_finally, in_finally);
                self.scan_expr(else_expr, in_guard, protected_by_finally, in_finally);
            }
            JavaExpr::ArrayAccess { array, index, .. } => {
                self.scan_expr(array, in_guard, protected_by_finally, in_finally);
                self.scan_expr(index, false, protected_by_finally, in_finally);
            }
            JavaExpr::Lambda { body, .. } => {
                self.analyze_stmts(body, protected_by_finally, in_finally);
            }
            _ => {}
        }
    }
    fn updater_target_for_call(
        &self,
        recv: &JavaExpr,
        args: &[JavaExpr],
    ) -> Option<(String, &'static str)> {
        if !matches!(args.first(), Some(JavaExpr::This { .. })) {
            return None;
        }
        let uname = match recv {
            JavaExpr::Ident { name, .. } if !self.shadowed.contains(name) => name.as_str(),
            JavaExpr::FieldAccess { field, .. } => field.as_str(),
            _ => return None,
        };
        self.field_updaters.get(uname).cloned()
    }

    fn negated_boolean_guard_fields(&self, cond: &JavaExpr) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let JavaExpr::Unary { op, expr, .. } = cond else {
            return out;
        };
        if op != "!" {
            return out;
        }
        if let JavaExpr::Call {
            receiver: Some(recv),
            method,
            args,
            ..
        } = expr.as_ref()
        {
            if matches!(
                method.as_str(),
                "add" | "offer" | "compareAndSet" | "weakCompareAndSet"
            ) && let Some(rf) = self.field_name(recv)
            {
                out.insert(rf);
            } else if matches!(
                method.as_str(),
                "compareAndSet"
                    | "weakCompareAndSet"
                    | "weakCompareAndSetPlain"
                    | "weakCompareAndSetAcquire"
                    | "weakCompareAndSetRelease"
            ) && let Some((target_field, _)) = self.updater_target_for_call(recv, args)
            {
                out.insert(target_field);
            }
        }
        out
    }

    fn is_blocking_call(
        &self,
        receiver: Option<&JavaExpr>,
        method: &str,
        args: &[JavaExpr],
    ) -> bool {
        match method {
            "sleep" | "await" | "awaitTermination" | "take" | "lockInterruptibly" | "join"
            | "wait" => true,
            "get" => {
                // Only treat `.get()` (0 args or `(timeout, TimeUnit)` 2 args) as blocking when
                // the receiver's declared Java type is a Future/CompletableFuture/ScheduledFuture
                // (or an inline `.submit(...)` / `.supplyAsync(...)` call returning a Future).
                if !matches!(args.len(), 0 | 2) {
                    return false;
                }
                let Some(recv) = receiver else {
                    return false;
                };
                if let Some(rf) = self.field_name(recv)
                    && let Some(fty) = self.field_types.get(&rf)
                {
                    return matches!(
                        fty.as_str(),
                        "Future" | "CompletableFuture" | "ScheduledFuture" | "FutureTask"
                    );
                }
                if let JavaExpr::Ident { name, .. } = recv
                    && let Some(lty) = self.local_types.get(name)
                {
                    return matches!(
                        lty.as_str(),
                        "Future" | "CompletableFuture" | "ScheduledFuture" | "FutureTask"
                    );
                }
                if let JavaExpr::Call { method: inner_m, .. } = recv {
                    return matches!(
                        inner_m.as_str(),
                        "submit" | "supplyAsync" | "runAsync" | "schedule"
                    );
                }
                false
            }
            _ => false,
        }
    }
}

fn extract_java_field_updaters(cls: &JavaClassDecl) -> BTreeMap<String, (String, &'static str)> {
    let mut out = BTreeMap::new();
    let instance_field_types: BTreeMap<&str, String> = cls
        .fields
        .iter()
        .filter(|f| !f.is_static)
        .map(|f| (f.name.as_str(), java_simple_type_name(&f.ty)))
        .collect();
    for f in &cls.fields {
        if !f.is_static {
            continue;
        }
        let base = java_simple_type_name(&f.ty);
        match base.as_str() {
            "AtomicIntegerFieldUpdater" | "AtomicLongFieldUpdater" => {
                if let Some(JavaExpr::Call { method, args, .. }) = &f.init
                    && method == "newUpdater"
                    && let Some(JavaExpr::Str { value, .. }) = args.last()
                    && !value.is_empty()
                {
                    out.insert(f.name.clone(), (value.clone(), "atomic_updater_int"));
                }
            }
            "AtomicReferenceFieldUpdater" => {
                if let Some(JavaExpr::Call { method, args, .. }) = &f.init
                    && method == "newUpdater"
                    && let Some(JavaExpr::Str { value, .. }) = args.last()
                    && !value.is_empty()
                {
                    out.insert(f.name.clone(), (value.clone(), "option"));
                }
            }
            "VarHandle" => {
                // `MethodHandles.lookup().findVarHandle(Cls.class, "field", int.class)`
                if let Some(JavaExpr::Call { method, args, .. }) = &f.init
                    && method == "findVarHandle"
                    && let Some(JavaExpr::Str { value, .. }) = args.get(1)
                    && !value.is_empty()
                {
                    let kind = match instance_field_types.get(value.as_str()).map(String::as_str) {
                        Some("boolean" | "Boolean") => "atomic_bool",
                        Some("int" | "long" | "short" | "byte") => "atomic_updater_int",
                        _ => "option",
                    };
                    out.insert(f.name.clone(), (value.clone(), kind));
                }
            }
            _ => {}
        }
    }
    out
}

fn is_java_zero_or_null_expr(expr: &JavaExpr) -> bool {
    match expr {
        JavaExpr::Null { .. } | JavaExpr::Bool { value: false, .. } => true,
        JavaExpr::Int { raw, .. } => {
            let trimmed = raw.trim_end_matches(['l', 'L']);
            trimmed == "0" || trimmed == "0x0" || trimmed == "0X0" || trimmed == "0b0"
        }
        _ => false,
    }
}

fn is_java_negative_expr(expr: &JavaExpr) -> bool {
    match expr {
        JavaExpr::Unary { op, .. } => op == "-",
        JavaExpr::Int { raw, .. } => raw.starts_with('-'),
        _ => false,
    }
}

fn is_java_release_method(name: &str) -> bool {
    matches!(
        name,
        "close"
            | "cancel"
            | "shutdown"
            | "shutdownNow"
            | "dispose"
            | "destroy"
            | "abort"
            | "stop"
            | "release"
            | "unlock"
            | "disconnect"
    )
}

fn is_java_clear_rhs(rhs: &JavaExpr, fkind: &str) -> bool {
    match rhs {
        JavaExpr::Bool { value: false, .. } | JavaExpr::Null { .. } => true,
        JavaExpr::Call {
            receiver: Some(recv),
            method,
            ..
        } if matches!(recv.as_ref(), JavaExpr::Ident { name, .. } if name == "Optional")
            && method == "empty" =>
        {
            true
        }
        JavaExpr::New { args, .. } if fkind == "collection" && args.is_empty() => true,
        _ => false,
    }
}

fn java_stmts_exit(stmts: &[JavaStmt]) -> bool {
    match stmts.last() {
        Some(JavaStmt::Return { .. } | JavaStmt::Throw { .. }) => true,
        Some(JavaStmt::Block { stmts, .. }) => java_stmts_exit(stmts),
        Some(JavaStmt::If {
            then_body,
            else_body,
            ..
        }) => !else_body.is_empty() && java_stmts_exit(then_body) && java_stmts_exit(else_body),
        _ => false,
    }
}
