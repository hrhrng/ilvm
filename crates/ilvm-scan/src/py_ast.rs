use std::collections::{BTreeMap, BTreeSet};

use rustpython_parser::ast::{self, Constant, ExceptHandler, Expr, Mod, Ranged, Stmt, UnaryOp};
use rustpython_parser::{Mode, parse};

use crate::model::{
    AstFinding, AstScanReport, AstStateField, FindingKind, HelperClearsMap, Language,
    MethodFieldSummary, Severity, TypeStateMatrix,
};

/// Pure, zero-I/O Python 3 AST + path-sensitive intra-procedural CFG + data-flow analyzer
/// powered by `rustpython-parser`. Uses zero user-identifier wordlists and models Python 3.8+
/// `asyncio.CancelledError` (`BaseException`, NOT caught by `except Exception:`).
pub fn scan_py_file(file: &str, src: &str, report: &mut AstScanReport) {
    report.files_scanned += 1;
    report.py_files += 1;

    let parsed = match parse(src, Mode::Module, file) {
        Ok(Mod::Module(m)) => m,
        Ok(_) => return,
        Err(err) => {
            report
                .parse_errors
                .push(format!("{file}: python parse error: {err}"));
            return;
        }
    };

    let lines = LineIndex::new(src);
    let mut classes: Vec<&ast::StmtClassDef> = Vec::new();
    collect_classes(&parsed.body, &mut classes);

    for cls in classes {
        analyze_py_class(file, &lines, cls, report);
    }
}

struct LineIndex {
    line_starts: Vec<usize>,
}

impl LineIndex {
    fn new(src: &str) -> Self {
        let mut starts = vec![0usize];
        for (idx, b) in src.bytes().enumerate() {
            if b == b'\n' {
                starts.push(idx + 1);
            }
        }
        Self {
            line_starts: starts,
        }
    }

    fn line_of(&self, offset: usize) -> usize {
        match self.line_starts.binary_search(&offset) {
            Ok(i) => i + 1,
            Err(i) => i.max(1),
        }
    }
}

fn collect_classes<'a>(stmts: &'a [Stmt], out: &mut Vec<&'a ast::StmtClassDef>) {
    for stmt in stmts {
        if let Stmt::ClassDef(cls) = stmt {
            out.push(cls);
            collect_classes(&cls.body, out);
        }
    }
}

fn analyze_py_class(
    file: &str,
    lines: &LineIndex,
    cls: &ast::StmtClassDef,
    report: &mut AstScanReport,
) {
    let class_name = cls.name.as_str().to_string();
    let class_line = lines.line_of(cls.range().start().to_usize());

    // 1. Collect class-level annotated fields + `__init__`/`__post_init__` `self.<attr>` fields
    // Pure AST types / initializers only — zero field-name inspection!
    let mut field_defs: BTreeMap<String, (String, &'static str)> = BTreeMap::new();
    let mut sync_waiter_fields: BTreeMap<String, String> = BTreeMap::new();
    let mut sync_lock_fields: BTreeMap<String, String> = BTreeMap::new();

    for stmt in &cls.body {
        if let Stmt::AnnAssign(aa) = stmt
            && let Expr::Name(n) = &*aa.target
        {
            let fname = n.id.as_str().to_string();
            let ty_str = expr_type_summary(&aa.annotation);
            let init_ty = aa.value.as_deref().map(infer_py_expr_type);
            record_py_field(
                &fname,
                &ty_str,
                init_ty.as_deref(),
                &mut field_defs,
                &mut sync_waiter_fields,
                &mut sync_lock_fields,
            );
        }
    }

    for stmt in &cls.body {
        match stmt {
            Stmt::FunctionDef(f)
                if matches!(f.name.as_str(), "__init__" | "__post_init__") =>
            {
                collect_init_self_fields(
                    &f.body,
                    &mut field_defs,
                    &mut sync_waiter_fields,
                    &mut sync_lock_fields,
                );
            }
            _ => {}
        }
    }

    if field_defs.is_empty() && sync_waiter_fields.is_empty() {
        return;
    }

    let known_fields: BTreeMap<String, &'static str> = field_defs
        .iter()
        .map(|(k, (_, kind))| (k.clone(), *kind))
        .collect();

    let mut field_tracks: BTreeMap<String, AstStateField> = field_defs
        .iter()
        .map(|(name, (ty, kind))| {
            (
                name.clone(),
                AstStateField {
                    name: name.clone(),
                    ty: ty.clone(),
                    kind: (*kind).to_string(),
                    populated_in: BTreeSet::new(),
                    cleared_in: BTreeSet::new(),
                    read_in: BTreeSet::new(),
                    guarded_in: BTreeSet::new(),
                },
            )
        })
        .collect();

    let mut methods: Vec<MethodFieldSummary> = Vec::new();
    let mut task_fields: BTreeSet<String> = BTreeSet::new();

    // 2. Analyze every method with path-sensitive CFG + Python `CancelledError` semantics
    for stmt in &cls.body {
        let (mname, mline, is_async, body) = match stmt {
            Stmt::FunctionDef(f) => (
                f.name.as_str().to_string(),
                lines.line_of(f.range().start().to_usize()),
                false,
                &f.body,
            ),
            Stmt::AsyncFunctionDef(f) => (
                f.name.as_str().to_string(),
                lines.line_of(f.range().start().to_usize()),
                true,
                &f.body,
            ),
            _ => continue,
        };

        // Pure Python grammar dunders
        let is_ctor = matches!(mname.as_str(), "__init__" | "__post_init__");
        let is_dunder_teardown = matches!(mname.as_str(), "__del__" | "__exit__" | "__aexit__");
        let is_fluent = !is_ctor && py_stmts_end_with_return_self(body);
        let is_sink_return = !is_ctor && !py_stmts_return_non_none_value(body);

        let mut cfg = PyMethodCfg::new(&known_fields, lines);
        cfg.analyze_stmts(body, false, false);

        task_fields.extend(cfg.assigned_task_fields.iter().cloned());

        for f in &cfg.populates {
            if let Some(sf) = field_tracks.get_mut(f)
                && !is_ctor
            {
                sf.populated_in.insert(mname.clone());
            }
        }
        for f in &cfg.clears {
            if let Some(sf) = field_tracks.get_mut(f)
                && !is_ctor
            {
                sf.cleared_in.insert(mname.clone());
            }
        }
        for f in &cfg.reads {
            if let Some(sf) = field_tracks.get_mut(f) {
                sf.read_in.insert(mname.clone());
            }
        }
        for f in &cfg.guards {
            if let Some(sf) = field_tracks.get_mut(f) {
                sf.guarded_in.insert(mname.clone());
            }
        }

        methods.push(MethodFieldSummary {
            method_name: mname.clone(),
            line: mline,
            is_async,
            is_constructor: is_ctor,
            is_teardown: is_dunder_teardown,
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

        // Pass C: Path-sensitive early `raise` state tear outside `try/finally`
        if !cfg.early_raise_torn_fields.is_empty() && !is_ctor {
            let fields: Vec<String> = cfg.early_raise_torn_fields.iter().cloned().collect();
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::EarlyReturnStateTear,
                patterns: Vec::new(),
                language: Language::Python,
                file: file.to_string(),
                line: cfg.first_raise_line.unwrap_or(mline),
                type_name: class_name.clone(),
                method_name: Some(mname.clone()),
                fields: fields.clone(),
                summary: format!(
                    "`{class_name}.{mname}()` mutates [{}] before an unguarded `raise` without `try/finally` rollback",
                    fields.join(", ")
                ),
                fix_hint: "Wrap state mutation + fallible logic in `try: ... finally: ...` or defer state commit until after validation/I/O succeeds.".to_string(),
            });
        }

        // Pass D: Python `async def` `await` cancel-safety CFG hazard
        // Note: In Python 3.8+, `asyncio.CancelledError` is a `BaseException`, NOT caught by `except Exception:`!
        if is_async && !cfg.await_cancel_torn_fields.is_empty() {
            let fields: Vec<String> = cfg.await_cancel_torn_fields.iter().cloned().collect();
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::AsyncAwaitCancelUnsafe,
                patterns: Vec::new(),
                language: Language::Python,
                file: file.to_string(),
                line: cfg.first_await_hazard_line.unwrap_or(mline),
                type_name: class_name.clone(),
                method_name: Some(mname.clone()),
                fields: fields.clone(),
                summary: format!(
                    "async `{class_name}.{mname}()` mutates [{}] before `await` and clears/restores after `await` without `finally` / `CancelledError` handler — task cancellation leaves torn/leaked state",
                    fields.join(", ")
                ),
                fix_hint: "Move cleanup into a `finally:` block (not just `except Exception:`, which misses `asyncio.CancelledError`).".to_string(),
            });
        }
    }

    // 3. 1-hop intra-class call-graph propagation + pure Sink-Teardown discovery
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
        if !m.is_teardown && !m.is_constructor && m.is_sink_return {
            let whole_clears_res = m.whole_clears.iter().any(|f| {
                field_tracks.get(f).is_some_and(|sf| {
                    matches!(sf.kind.as_str(), "collection" | "handle" | "option")
                })
            });
            let bulk_clears_res = m.bulk_clears.iter().any(|f| {
                field_tracks.get(f).is_some_and(|sf| {
                    matches!(sf.kind.as_str(), "collection" | "handle" | "option")
                })
            });
            let populates_res = m.populates.iter().any(|f| {
                field_tracks.get(f).is_some_and(|sf| {
                    matches!(sf.kind.as_str(), "collection" | "handle" | "option")
                })
            });
            let multi_field_teardown = m.whole_clears.len() >= 2
                || (whole_clears_res
                    && m.populates.iter().any(|f| {
                        field_tracks.get(f).is_some_and(|sf| sf.kind == "bool")
                    }));
            if whole_clears_res && !populates_res && (bulk_clears_res || multi_field_teardown) {
                m.is_teardown = true;
            }
        }
    }

    // Pure Fluent Builder suppression
    let non_ctor_mutating: Vec<&MethodFieldSummary> = methods
        .iter()
        .filter(|m| !m.is_constructor && (!m.populates.is_empty() || !m.clears.is_empty()))
        .collect();
    if !non_ctor_mutating.is_empty()
        && non_ctor_mutating.iter().all(|m| m.is_fluent_builder_step)
    {
        return;
    }

    // 4. Unified IMPLICIT_FSM emission (`multi_flag`, `coupled_collections`, `barrier_drain`)
    let active_fields: Vec<AstStateField> = field_tracks
        .values()
        .filter(|sf| sf.is_active_state_var())
        .cloned()
        .collect();
    let has_teardown = methods.iter().any(|m| m.is_teardown);

    let mut fsm_patterns: Vec<String> = Vec::new();
    let mut fsm_fields: BTreeMap<String, String> = BTreeMap::new();
    let mut fsm_notes: Vec<String> = Vec::new();

    if active_fields.len() >= 2 {
        let bits = active_fields.len().clamp(2, 30) as u32;
        let combo_states = 1u64 << bits;
        fsm_patterns.push("multi_flag".to_string());
        for f in &active_fields {
            fsm_fields.insert(f.name.clone(), f.kind.clone());
        }
        fsm_notes.push(format!(
            "~{combo_states} implicit states across {} active (guarded/toggled) fields",
            active_fields.len()
        ));
    }

    // Pure data-flow coupled collections (transfer edge OR co-mutation of ≥2 active collections)
    let active_cols: BTreeSet<&str> = active_fields
        .iter()
        .filter(|f| f.kind == "collection")
        .map(|f| f.name.as_str())
        .collect();
    if active_cols.len() >= 2 {
        let has_transfer = methods.iter().any(|m| {
            !m.is_constructor
                && m.clears.iter().any(|c1| {
                    active_cols.contains(c1.as_str())
                        && m.populates
                            .iter()
                            .any(|c2| c2 != c1 && active_cols.contains(c2.as_str()))
                })
        });
        let has_comutation = methods.iter().any(|m| {
            !m.is_constructor
                && m.populates
                    .union(&m.clears)
                    .filter(|f| active_cols.contains(f.as_str()))
                    .count()
                    >= 2
        });
        if has_transfer || has_comutation {
            fsm_patterns.push("coupled_collections".to_string());
            for c in &active_cols {
                if let Some(sf) = field_tracks.get(*c) {
                    fsm_fields.insert(sf.name.clone(), sf.ty.clone());
                }
            }
            fsm_notes.push(format!("{} data-flow-coupled collections", active_cols.len()));
        }
    }

    // Pure sync waiter + mutable state (`asyncio.Event`/`Condition`/`Semaphore` + `Lock`/active bool/handle)
    if !sync_waiter_fields.is_empty() && (!sync_lock_fields.is_empty() || !active_fields.is_empty())
    {
        fsm_patterns.push("barrier_drain".to_string());
        for (n, ty) in &sync_waiter_fields {
            fsm_fields.insert(n.clone(), ty.clone());
        }
        for (n, ty) in &sync_lock_fields {
            fsm_fields.insert(n.clone(), ty.clone());
        }
        for f in &active_fields {
            fsm_fields.insert(f.name.clone(), f.kind.clone());
        }
        fsm_notes.push("sync waiter (Event/Condition/Semaphore) paired with mutable state/lock".to_string());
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
            language: Language::Python,
            file: file.to_string(),
            line: class_line,
            type_name: class_name.clone(),
            method_name: None,
            fields: field_list.clone(),
            summary: format!(
                "class `{class_name}` [{}]: {} [{}]",
                fsm_patterns.join("+"),
                fsm_notes.join("; "),
                field_list.join(", ")
            ),
            fix_hint: format!(
                "Consolidate implicit lifecycle state into an explicit Enum FSM (run `ilvm fsm-scan --scaffold {class_name}`)."
            ),
        });

        if active_fields.len() >= 2 {
            let bits = active_fields.len().clamp(2, 30) as u32;
            report.matrices.push(TypeStateMatrix {
                file: file.to_string(),
                line: class_line,
                language: Language::Python,
                type_name: class_name.clone(),
                suppressed_clippy_bools: false,
                has_teardown_method: has_teardown,
                state_fields: active_fields.clone(),
                methods: methods.clone(),
                combo_states: 1u64 << bits,
            });
        }
    }

    // 5. Pass B: Asymmetric Init/Teardown Cleanup
    let teardown_methods: Vec<&MethodFieldSummary> =
        methods.iter().filter(|m| m.is_teardown).collect();
    if !teardown_methods.is_empty() {
        let mut cleared_in_teardown: BTreeSet<String> = BTreeSet::new();
        for tm in &teardown_methods {
            cleared_in_teardown.extend(tm.clears.iter().cloned());
        }
        let tracked_resources: Vec<String> = field_tracks
            .values()
            .filter(|f| {
                matches!(f.kind.as_str(), "collection" | "handle" | "option")
                    && !f.populated_in.is_empty()
                    && (f.kind == "handle"
                        || task_fields.contains(&f.name)
                        || !f.cleared_in.is_empty()
                        || !f.guarded_in.is_empty())
            })
            .map(|f| f.name.clone())
            .collect();

        if !tracked_resources.is_empty() {
            let uncleaned: Vec<String> = tracked_resources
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
                    language: Language::Python,
                    file: file.to_string(),
                    line: class_line,
                    type_name: class_name.clone(),
                    method_name: Some(td_names.join(",")),
                    fields: uncleaned.clone(),
                    summary: format!(
                        "class `{class_name}` teardown [{}] does not clear/cancel tracked resource(s) [{}]",
                        td_names.join(", "),
                        uncleaned.join(", ")
                    ),
                    fix_hint: "Clear all dicts/sets/queues and `.cancel()`/`.close()` all Task/handle fields in teardown (`close`/`__aexit__`).".to_string(),
                });
            }
        }
    } else if !task_fields.is_empty() {
        // Spawned `asyncio.create_task` stored on `self` without ANY cancel/teardown method!
        let uncancelled: Vec<String> = task_fields
            .into_iter()
            .filter(|tf| field_tracks.get(tf).is_none_or(|sf| sf.cleared_in.is_empty()))
            .collect();
        if !uncancelled.is_empty() {
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::AsymmetricCleanup,
                patterns: Vec::new(),
                language: Language::Python,
                file: file.to_string(),
                line: class_line,
                type_name: class_name.clone(),
                method_name: None,
                fields: uncancelled.clone(),
                summary: format!(
                    "class `{class_name}` spawns background task(s) [{}] without any `.cancel()` teardown path",
                    uncancelled.join(", ")
                ),
                fix_hint: "Cancel and await background tasks in `close()` / `__aexit__()` to prevent orphaned asyncio tasks.".to_string(),
            });
        }
    }
}

fn record_py_field(
    fname: &str,
    ty_str: &str,
    init_ty: Option<&str>,
    field_defs: &mut BTreeMap<String, (String, &'static str)>,
    sync_waiters: &mut BTreeMap<String, String>,
    sync_locks: &mut BTreeMap<String, String>,
) {
    let effective = if ty_str == "unknown" {
        init_ty.unwrap_or("unknown")
    } else {
        ty_str
    };
    let lower = effective.to_ascii_lowercase();
    if is_py_sync_waiter_type(&lower) {
        sync_waiters.insert(fname.to_string(), effective.to_string());
        return;
    }
    if is_py_sync_lock_type(&lower) {
        sync_locks.insert(fname.to_string(), effective.to_string());
        return;
    }
    if let Some(kind) = classify_py_type(effective) {
        field_defs
            .entry(fname.to_string())
            .or_insert_with(|| (effective.to_string(), kind));
    }
}

fn collect_init_self_fields(
    stmts: &[Stmt],
    field_defs: &mut BTreeMap<String, (String, &'static str)>,
    sync_waiters: &mut BTreeMap<String, String>,
    sync_locks: &mut BTreeMap<String, String>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Assign(a) => {
                let init_ty = infer_py_expr_type(&a.value);
                for tgt in &a.targets {
                    if let Some(fname) = extract_self_attr(tgt) {
                        record_py_field(
                            &fname,
                            &init_ty,
                            None,
                            field_defs,
                            sync_waiters,
                            sync_locks,
                        );
                    }
                }
            }
            Stmt::AnnAssign(aa) => {
                if let Some(fname) = extract_self_attr(&aa.target) {
                    let ty_str = expr_type_summary(&aa.annotation);
                    let init_ty = aa.value.as_deref().map(infer_py_expr_type);
                    record_py_field(
                        &fname,
                        &ty_str,
                        init_ty.as_deref(),
                        field_defs,
                        sync_waiters,
                        sync_locks,
                    );
                }
            }
            Stmt::If(ifs) => {
                collect_init_self_fields(&ifs.body, field_defs, sync_waiters, sync_locks);
                collect_init_self_fields(&ifs.orelse, field_defs, sync_waiters, sync_locks);
            }
            _ => {}
        }
    }
}

fn is_py_sync_waiter_type(lower: &str) -> bool {
    lower.ends_with("event")
        || lower.ends_with("condition")
        || lower.ends_with("semaphore")
        || lower.ends_with("boundedsemaphore")
        || lower.ends_with("barrier")
}

fn is_py_sync_lock_type(lower: &str) -> bool {
    lower.ends_with(".lock")
        || lower == "lock"
        || lower.ends_with(".rlock")
        || lower == "rlock"
}

/// Pure Python type-constructor classifier (zero field-name inspection!).
fn classify_py_type(ty: &str) -> Option<&'static str> {
    let lower = ty.to_ascii_lowercase();
    if lower.contains("callable")
        || lower == "int"
        || lower == "float"
        || lower == "str"
        || lower == "bytes"
        || lower == "optional[str]"
        || lower == "optional[int]"
        || lower == "optional[float]"
        || lower == "str | none"
        || lower == "int | none"
        || lower == "float | none"
    {
        return None;
    }
    if lower == "bool" || lower == "optional[bool]" || lower == "bool | none" {
        return Some("bool");
    }
    if lower.starts_with("dict")
        || lower.starts_with("set")
        || lower.starts_with("list")
        || lower.starts_with("deque")
        || lower.starts_with("defaultdict")
        || lower.starts_with("ordereddict")
        || lower.starts_with("collections.deque")
        || lower.starts_with("collections.defaultdict")
        || lower.starts_with("mapping")
        || lower.starts_with("mutablemapping")
        || lower.starts_with("queue")
        || lower.contains(".queue")
    {
        return Some("collection");
    }
    if lower.contains("task")
        || lower.contains("future")
        || lower.contains("timerhandle")
        || lower.contains("handle")
        || lower.contains("process")
        || lower.contains("streamwriter")
        || lower.contains("streamreader")
        || lower.contains("websocket")
        || lower.contains("transport")
        || lower.contains("socket")
        || lower.contains("clientsession")
        || lower.contains("exitstack")
        || lower.contains("asyncexitstack")
        || lower.contains("thread")
    {
        return Some("handle");
    }
    if lower.starts_with("optional[") || lower.contains("| none") || lower == "none" {
        return Some("option");
    }
    None
}

fn expr_type_summary(expr: &Expr) -> String {
    match expr {
        Expr::Name(n) => n.id.as_str().to_string(),
        Expr::Attribute(a) => format!("{}.{}", expr_type_summary(&a.value), a.attr.as_str()),
        Expr::Subscript(s) => format!(
            "{}[{}]",
            expr_type_summary(&s.value),
            expr_type_summary(&s.slice)
        ),
        Expr::BinOp(b) => format!(
            "{} | {}",
            expr_type_summary(&b.left),
            expr_type_summary(&b.right)
        ),
        Expr::Constant(c) => match &c.value {
            Constant::None => "None".to_string(),
            Constant::Str(s) => s.clone(),
            _ => "unknown".to_string(),
        },
        Expr::Tuple(t) => t
            .elts
            .iter()
            .map(expr_type_summary)
            .collect::<Vec<_>>()
            .join(", "),
        _ => "unknown".to_string(),
    }
}

fn infer_py_expr_type(expr: &Expr) -> String {
    match expr {
        Expr::Constant(c) => match &c.value {
            Constant::Bool(_) => "bool".to_string(),
            Constant::None => "None".to_string(),
            Constant::Int(_) => "int".to_string(),
            Constant::Float(_) => "float".to_string(),
            Constant::Str(_) => "str".to_string(),
            Constant::Bytes(_) => "bytes".to_string(),
            _ => "unknown".to_string(),
        },
        Expr::Dict(_) => "dict".to_string(),
        Expr::Set(_) => "set".to_string(),
        Expr::List(_) => "list".to_string(),
        Expr::Call(call) => {
            let callee = expr_type_summary(&call.func);
            if callee.ends_with("create_task") || callee.ends_with("ensure_future") {
                "Task".to_string()
            } else {
                callee
            }
        }
        _ => "unknown".to_string(),
    }
}

fn py_stmts_end_with_return_self(stmts: &[Stmt]) -> bool {
    matches!(
        stmts.last(),
        Some(Stmt::Return(r))
            if matches!(r.value.as_deref(), Some(Expr::Name(n)) if n.id.as_str() == "self")
    )
}

fn py_stmts_return_non_none_value(stmts: &[Stmt]) -> bool {
    stmts.iter().any(py_stmt_returns_non_none)
}

fn py_stmt_returns_non_none(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Return(r) => match r.value.as_deref() {
            None => false,
            Some(Expr::Constant(c)) if matches!(c.value, Constant::None) => false,
            Some(_) => true,
        },
        Stmt::If(ifs) => {
            py_stmts_return_non_none_value(&ifs.body)
                || py_stmts_return_non_none_value(&ifs.orelse)
        }
        Stmt::Try(t) => {
            py_stmts_return_non_none_value(&t.body)
                || py_stmts_return_non_none_value(&t.orelse)
                || t.handlers.iter().any(|h| match h {
                    ExceptHandler::ExceptHandler(eh) => py_stmts_return_non_none_value(&eh.body),
                })
        }
        Stmt::With(w) => py_stmts_return_non_none_value(&w.body),
        Stmt::AsyncWith(w) => py_stmts_return_non_none_value(&w.body),
        _ => false,
    }
}

fn py_stmts_definitely_diverge(stmts: &[Stmt]) -> bool {
    let Some(last) = stmts.last() else {
        return false;
    };
    match last {
        Stmt::Return(_) | Stmt::Raise(_) | Stmt::Break(_) | Stmt::Continue(_) => true,
        Stmt::If(ifs) => {
            py_stmts_definitely_diverge(&ifs.body)
                && !ifs.orelse.is_empty()
                && py_stmts_definitely_diverge(&ifs.orelse)
        }
        _ => false,
    }
}

fn handler_catches_cancelled_error(eh: &ast::ExceptHandlerExceptHandler) -> bool {
    match eh.type_.as_deref() {
        None => true, // bare `except:` catches BaseException including CancelledError
        Some(ty) => {
            let s = expr_type_summary(ty);
            s.contains("BaseException") || s.contains("CancelledError")
        }
    }
}

struct PyMethodCfg<'a> {
    known_fields: &'a BTreeMap<String, &'static str>,
    lines: &'a LineIndex,
    reads: BTreeSet<String>,
    guards: BTreeSet<String>,
    populates: BTreeSet<String>,
    clears: BTreeSet<String>,
    whole_clears: BTreeSet<String>,
    bulk_clears: BTreeSet<String>,
    self_calls: BTreeSet<String>,
    assigned_task_fields: BTreeSet<String>,
    local_aliases: BTreeMap<String, String>,
    await_points: usize,
    early_exits: usize,

    in_guard: bool,
    currently_mutated: BTreeSet<String>,
    mutated_before_await: BTreeSet<String>,
    early_raise_torn_fields: BTreeSet<String>,
    first_raise_line: Option<usize>,
    await_cancel_torn_fields: BTreeSet<String>,
    first_await_hazard_line: Option<usize>,
}

impl<'a> PyMethodCfg<'a> {
    fn new(known_fields: &'a BTreeMap<String, &'static str>, lines: &'a LineIndex) -> Self {
        Self {
            known_fields,
            lines,
            reads: BTreeSet::new(),
            guards: BTreeSet::new(),
            populates: BTreeSet::new(),
            clears: BTreeSet::new(),
            whole_clears: BTreeSet::new(),
            bulk_clears: BTreeSet::new(),
            self_calls: BTreeSet::new(),
            assigned_task_fields: BTreeSet::new(),
            local_aliases: BTreeMap::new(),
            await_points: 0,
            early_exits: 0,
            in_guard: false,
            currently_mutated: BTreeSet::new(),
            mutated_before_await: BTreeSet::new(),
            early_raise_torn_fields: BTreeSet::new(),
            first_raise_line: None,
            await_cancel_torn_fields: BTreeSet::new(),
            first_await_hazard_line: None,
        }
    }

    fn analyze_stmts(
        &mut self,
        stmts: &[Stmt],
        in_try_finally: bool,
        in_cancel_safe_try: bool,
    ) {
        for stmt in stmts {
            self.analyze_stmt(stmt, in_try_finally, in_cancel_safe_try);
        }
    }

    fn analyze_stmt(
        &mut self,
        stmt: &Stmt,
        in_try_finally: bool,
        in_cancel_safe_try: bool,
    ) {
        match stmt {
            Stmt::Assign(a) => {
                self.analyze_expr(&a.value, in_cancel_safe_try);
                let is_task_spawn = expr_spawns_py_task(&a.value);
                for tgt in &a.targets {
                    if let Expr::Name(n) = tgt
                        && let Some(field) = extract_self_attr(&a.value)
                    {
                        self.local_aliases.insert(n.id.as_str().to_string(), field);
                    }
                    if let Some(field) = extract_self_attr(tgt) {
                        if is_task_spawn {
                            self.assigned_task_fields.insert(field.clone());
                        }
                        let line = self.lines.line_of(a.range().start().to_usize());
                        if expr_is_py_clear(&a.value) {
                            let is_bulk = matches!(
                                &*a.value,
                                Expr::Dict(_) | Expr::Set(_) | Expr::List(_) | Expr::Call(_)
                            );
                            self.record_clear(&field, line, in_cancel_safe_try, true, is_bulk);
                        } else {
                            self.record_populate(&field);
                        }
                    } else if let Expr::Subscript(sub) = tgt
                        && let Some(field) = extract_self_attr(&sub.value)
                    {
                        // `self._map[k] = v`
                        self.analyze_expr(&sub.slice, in_cancel_safe_try);
                        self.record_populate(&field);
                    }
                }
            }
            Stmt::AnnAssign(aa) => {
                if let Some(val) = &aa.value {
                    self.analyze_expr(val, in_cancel_safe_try);
                    if let Some(field) = extract_self_attr(&aa.target) {
                        if expr_spawns_py_task(val) {
                            self.assigned_task_fields.insert(field.clone());
                        }
                        let line = self.lines.line_of(aa.range().start().to_usize());
                        if expr_is_py_clear(val) {
                            let is_bulk = matches!(
                                &**val,
                                Expr::Dict(_) | Expr::Set(_) | Expr::List(_) | Expr::Call(_)
                            );
                            self.record_clear(&field, line, in_cancel_safe_try, true, is_bulk);
                        } else {
                            self.record_populate(&field);
                        }
                    }
                }
            }
            Stmt::Delete(del) => {
                let line = self.lines.line_of(del.range().start().to_usize());
                for tgt in &del.targets {
                    if let Expr::Subscript(sub) = tgt
                        && let Some(field) = extract_self_attr(&sub.value)
                    {
                        // `del self._map[k]`
                        self.record_clear(&field, line, in_cancel_safe_try, false, false);
                    }
                }
            }
            Stmt::Expr(es) => {
                self.analyze_expr(&es.value, in_cancel_safe_try);
            }
            Stmt::Return(r) => {
                self.early_exits += 1;
                if let Some(v) = &r.value {
                    self.analyze_expr(v, in_cancel_safe_try);
                }
            }
            Stmt::Raise(r) => {
                self.early_exits += 1;
                if let Some(exc) = &r.exc {
                    self.analyze_expr(exc, in_cancel_safe_try);
                }
                if !in_try_finally && !self.currently_mutated.is_empty() {
                    let line = self.lines.line_of(r.range().start().to_usize());
                    for f in &self.currently_mutated {
                        self.early_raise_torn_fields.insert(f.clone());
                    }
                    if self.first_raise_line.is_none() {
                        self.first_raise_line = Some(line);
                    }
                }
            }
            Stmt::Assert(a) => {
                let prev = self.in_guard;
                self.in_guard = true;
                self.analyze_expr(&a.test, in_cancel_safe_try);
                self.in_guard = prev;
            }
            Stmt::If(ifs) => {
                let prev = self.in_guard;
                self.in_guard = true;
                self.analyze_expr(&ifs.test, in_cancel_safe_try);
                self.in_guard = prev;

                let before = self.currently_mutated.clone();
                self.analyze_stmts(&ifs.body, in_try_finally, in_cancel_safe_try);
                let then_after = self.currently_mutated.clone();
                let then_div = py_stmts_definitely_diverge(&ifs.body);

                let (else_after, else_div) = if !ifs.orelse.is_empty() {
                    self.currently_mutated = before.clone();
                    self.analyze_stmts(&ifs.orelse, in_try_finally, in_cancel_safe_try);
                    (
                        self.currently_mutated.clone(),
                        py_stmts_definitely_diverge(&ifs.orelse),
                    )
                } else {
                    (before, false)
                };

                self.currently_mutated = match (then_div, else_div) {
                    (true, true) => BTreeSet::new(),
                    (true, false) => else_after,
                    (false, true) => then_after,
                    (false, false) => then_after.union(&else_after).cloned().collect(),
                };
            }
            Stmt::Try(t) => {
                self.analyze_try_parts(
                    &t.body,
                    &t.handlers,
                    &t.orelse,
                    &t.finalbody,
                    in_try_finally,
                    in_cancel_safe_try,
                );
            }
            Stmt::TryStar(t) => {
                self.analyze_try_parts(
                    &t.body,
                    &t.handlers,
                    &t.orelse,
                    &t.finalbody,
                    in_try_finally,
                    in_cancel_safe_try,
                );
            }
            Stmt::While(w) => {
                let prev = self.in_guard;
                self.in_guard = true;
                self.analyze_expr(&w.test, in_cancel_safe_try);
                self.in_guard = prev;
                self.analyze_stmts(&w.body, in_try_finally, in_cancel_safe_try);
            }
            Stmt::For(f) => {
                self.analyze_expr(&f.iter, in_cancel_safe_try);
                self.analyze_stmts(&f.body, in_try_finally, in_cancel_safe_try);
            }
            Stmt::AsyncFor(f) => {
                self.analyze_expr(&f.iter, in_cancel_safe_try);
                self.analyze_stmts(&f.body, in_try_finally, in_cancel_safe_try);
            }
            Stmt::With(w) => {
                for item in &w.items {
                    self.analyze_expr(&item.context_expr, in_cancel_safe_try);
                }
                self.analyze_stmts(&w.body, in_try_finally, in_cancel_safe_try);
            }
            Stmt::AsyncWith(w) => {
                for item in &w.items {
                    self.analyze_expr(&item.context_expr, in_cancel_safe_try);
                }
                self.analyze_stmts(&w.body, in_try_finally, in_cancel_safe_try);
            }
            Stmt::Match(m) => {
                let prev = self.in_guard;
                self.in_guard = true;
                self.analyze_expr(&m.subject, in_cancel_safe_try);
                self.in_guard = prev;
                for case in &m.cases {
                    self.analyze_stmts(&case.body, in_try_finally, in_cancel_safe_try);
                }
            }
            _ => {}
        }
    }

    fn analyze_try_parts(
        &mut self,
        body: &[Stmt],
        handlers: &[ExceptHandler],
        orelse: &[Stmt],
        finalbody: &[Stmt],
        in_try_finally: bool,
        in_cancel_safe_try: bool,
    ) {
        let has_finally = !finalbody.is_empty();
        // Python 3.8+ semantics: `except Exception:` does NOT catch `asyncio.CancelledError`!
        let mut cancel_safe_handler_clears = BTreeSet::new();
        let mut any_handler_clears = BTreeSet::new();
        for h in handlers {
            let ExceptHandler::ExceptHandler(eh) = h;
            let mut sub = PyMethodCfg::new(self.known_fields, self.lines);
            sub.analyze_stmts(&eh.body, true, true);
            any_handler_clears.extend(sub.clears.iter().cloned());
            if handler_catches_cancelled_error(eh) {
                cancel_safe_handler_clears.extend(sub.clears.iter().cloned());
            }
        }

        self.analyze_stmts(
            body,
            in_try_finally || has_finally,
            in_cancel_safe_try || has_finally,
        );
        // Rollback in any `except` clears `currently_mutated` for regular raises,
        // while ONLY `BaseException`/`CancelledError` or `finally:` clears `mutated_before_await`!
        for f in &any_handler_clears {
            self.currently_mutated.remove(f);
        }
        for f in &cancel_safe_handler_clears {
            self.mutated_before_await.remove(f);
        }
        for h in handlers {
            let ExceptHandler::ExceptHandler(eh) = h;
            self.analyze_stmts(
                &eh.body,
                in_try_finally || has_finally,
                in_cancel_safe_try || has_finally,
            );
        }
        self.analyze_stmts(
            orelse,
            in_try_finally || has_finally,
            in_cancel_safe_try || has_finally,
        );
        if has_finally {
            self.analyze_stmts(finalbody, true, true);
        }
    }

    fn analyze_expr(&mut self, expr: &Expr, in_cancel_safe_try: bool) {
        match expr {
            Expr::Await(aw) => {
                self.analyze_expr(&aw.value, in_cancel_safe_try);
                self.await_points += 1;
                if !in_cancel_safe_try && !self.currently_mutated.is_empty() {
                    let line = self.lines.line_of(aw.range().start().to_usize());
                    for f in &self.currently_mutated {
                        self.mutated_before_await.insert(f.clone());
                    }
                    if self.first_await_hazard_line.is_none() {
                        self.first_await_hazard_line = Some(line);
                    }
                }
            }
            Expr::Call(call) => {
                let line = self.lines.line_of(call.range().start().to_usize());
                if let Expr::Attribute(attr) = &*call.func {
                    let mname = attr.attr.as_str();
                    if matches!(&*attr.value, Expr::Name(n) if n.id.as_str() == "self") {
                        self.self_calls.insert(mname.to_string());
                    }
                    if let Some(field) = extract_self_attr(&attr.value) {
                        for arg in &call.args {
                            self.analyze_expr(arg, in_cancel_safe_try);
                        }
                        match mname {
                            "add" | "append" | "appendleft" | "extend" | "insert" | "put"
                            | "put_nowait" | "setdefault" | "update" => {
                                self.record_populate(&field);
                                return;
                            }
                            "clear" | "cancel" | "close" | "aclose" | "terminate" | "kill"
                            | "shutdown" | "dispose" => {
                                self.record_clear(&field, line, in_cancel_safe_try, true, true);
                                return;
                            }
                            "pop" | "popleft" | "popitem" | "remove" | "discard" => {
                                self.record_clear(&field, line, in_cancel_safe_try, false, false);
                                return;
                            }
                            _ => {
                                self.record_read(&field);
                            }
                        }
                    }
                }
                self.analyze_expr(&call.func, in_cancel_safe_try);
                for arg in &call.args {
                    self.analyze_expr(arg, in_cancel_safe_try);
                }
                for kw in &call.keywords {
                    self.analyze_expr(&kw.value, in_cancel_safe_try);
                }
            }
            Expr::Attribute(a) => {
                if let Some(field) = extract_self_attr(expr) {
                    self.record_read(&field);
                } else {
                    self.analyze_expr(&a.value, in_cancel_safe_try);
                }
            }
            Expr::Name(n) => {
                if self.in_guard
                    && let Some(field) = self.local_aliases.get(n.id.as_str()).cloned()
                {
                    self.record_read(&field);
                }
            }
            Expr::BoolOp(bo) => {
                let prev = self.in_guard;
                self.in_guard = true;
                for v in &bo.values {
                    self.analyze_expr(v, in_cancel_safe_try);
                }
                self.in_guard = prev;
            }
            Expr::Compare(cmp) => {
                let prev = self.in_guard;
                self.in_guard = true;
                self.analyze_expr(&cmp.left, in_cancel_safe_try);
                for c in &cmp.comparators {
                    self.analyze_expr(c, in_cancel_safe_try);
                }
                self.in_guard = prev;
            }
            Expr::UnaryOp(uo) => {
                let prev = self.in_guard;
                if matches!(uo.op, UnaryOp::Not) {
                    self.in_guard = true;
                }
                self.analyze_expr(&uo.operand, in_cancel_safe_try);
                self.in_guard = prev;
            }
            Expr::IfExp(ie) => {
                let prev = self.in_guard;
                self.in_guard = true;
                self.analyze_expr(&ie.test, in_cancel_safe_try);
                self.in_guard = prev;
                self.analyze_expr(&ie.body, in_cancel_safe_try);
                self.analyze_expr(&ie.orelse, in_cancel_safe_try);
            }
            Expr::Subscript(s) => {
                self.analyze_expr(&s.value, in_cancel_safe_try);
                self.analyze_expr(&s.slice, in_cancel_safe_try);
            }
            Expr::Tuple(t) => {
                for e in &t.elts {
                    self.analyze_expr(e, in_cancel_safe_try);
                }
            }
            Expr::List(l) => {
                for e in &l.elts {
                    self.analyze_expr(e, in_cancel_safe_try);
                }
            }
            _ => {}
        }
    }

    fn record_populate(&mut self, field: &str) {
        if self.known_fields.contains_key(field) {
            self.populates.insert(field.to_string());
            self.currently_mutated.insert(field.to_string());
        }
    }

    fn record_clear(
        &mut self,
        field: &str,
        line: usize,
        in_cancel_safe_try: bool,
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
            self.currently_mutated.remove(field);
            if !in_cancel_safe_try && self.mutated_before_await.contains(field) {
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
}

fn extract_self_attr(expr: &Expr) -> Option<String> {
    if let Expr::Attribute(a) = expr
        && matches!(&*a.value, Expr::Name(n) if n.id.as_str() == "self")
    {
        Some(a.attr.as_str().to_string())
    } else {
        None
    }
}

fn expr_is_py_clear(expr: &Expr) -> bool {
    match expr {
        Expr::Constant(c) => matches!(c.value, Constant::Bool(false) | Constant::None),
        Expr::Dict(d) => d.keys.is_empty(),
        Expr::Set(s) => s.elts.is_empty(),
        Expr::List(l) => l.elts.is_empty(),
        Expr::Call(call) => {
            call.args.is_empty()
                && matches!(
                    expr_type_summary(&call.func).as_str(),
                    "dict" | "set" | "list" | "deque" | "collections.deque"
                )
        }
        _ => false,
    }
}

fn expr_spawns_py_task(expr: &Expr) -> bool {
    if let Expr::Call(call) = expr {
        let callee = expr_type_summary(&call.func);
        return callee.ends_with("create_task") || callee.ends_with("ensure_future");
    }
    false
}
