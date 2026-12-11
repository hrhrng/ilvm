use std::collections::{BTreeMap, BTreeSet};

use rustpython_parser::ast::{self, Constant, ExceptHandler, Expr, Mod, Ranged, Stmt, UnaryOp};
use rustpython_parser::{Mode, parse};

use crate::lib_model::{ActiveFileModels, LibraryModelRegistry};
use crate::model::{
    AstFinding, AstScanReport, AstStateField, FindingKind, HelperClearsMap, Language,
    MethodFieldSummary, ScanOptions, Severity, TypeStateMatrix, is_audit_teardown_name,
};
use crate::workspace::{MethodClearSummary, py_file_stem, resolve_py_import_file};

type PyClassKey = (usize, String);

/// Pure, zero-I/O single-file Python 3 AST + CFG + data-flow analyzer (`rustpython-parser`).
pub fn scan_py_file(file: &str, src: &str, report: &mut AstScanReport) {
    scan_py_workspace(&[(file, src)], ScanOptions::default(), report);
}

/// Pure, zero-I/O workspace-level multi-file Python 3 AST + CFG + data-flow analyzer.
/// Pass 1 parses every `.py` file once and resolves cross-file `from ... import ...` base classes
/// and ancestor method clear summaries so subclasses inherit parent fields/waiters/locks and
/// `super().<method>()` / inherited helper cleanup semantics across files without running mypy/pyright.
pub fn scan_py_workspace(files: &[(&str, &str)], options: ScanOptions, report: &mut AstScanReport) {
    scan_py_workspace_with_models(files, options, &LibraryModelRegistry::empty(), report);
}

pub fn scan_py_workspace_with_models(
    files: &[(&str, &str)],
    options: ScanOptions,
    models: &LibraryModelRegistry,
    report: &mut AstScanReport,
) {
    if files.is_empty() {
        return;
    }

    let mut stem_to_file: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, &(file, _)) in files.iter().enumerate() {
        stem_to_file.insert(py_file_stem(file), idx);
    }

    // Pass 1: Parse each Python file once
    let mut parsed_modules: Vec<Option<ast::ModModule>> = Vec::with_capacity(files.len());
    let mut line_indices: Vec<LineIndex> = Vec::with_capacity(files.len());
    let mut file_models: Vec<ActiveFileModels> = Vec::with_capacity(files.len());
    for &(file, src) in files {
        report.files_scanned += 1;
        report.py_files += 1;
        line_indices.push(LineIndex::new(src));
        file_models.push(models.active_for_file(Language::Python, src));
        match parse(src, Mode::Module, file) {
            Ok(Mod::Module(m)) => parsed_modules.push(Some(m)),
            Ok(_) => parsed_modules.push(None),
            Err(err) => {
                report
                    .parse_errors
                    .push(format!("{file}: python parse error: {err}"));
                parsed_modules.push(None);
            }
        }
    }

    // Collect per-file imports, class definitions, and raw base class names
    let mut file_imports: Vec<BTreeMap<String, (usize, String)>> =
        vec![BTreeMap::new(); files.len()];
    let mut file_classes: Vec<Vec<&ast::StmtClassDef>> = vec![Vec::new(); files.len()];
    let mut class_own_defs: BTreeMap<PyClassKey, PyClassDefs> = BTreeMap::new();
    let mut classes_by_name: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut raw_bases: BTreeMap<PyClassKey, Vec<String>> = BTreeMap::new();

    for (file_idx, mod_opt) in parsed_modules.iter().enumerate() {
        let Some(m) = mod_opt.as_ref() else {
            continue;
        };
        let file = files[file_idx].0;
        for stmt in &m.body {
            if let Stmt::ImportFrom(imp) = stmt {
                let level = imp
                    .level
                    .as_ref()
                    .map(|l| l.to_u32() as usize)
                    .unwrap_or(0);
                let mod_name = imp.module.as_ref().map(|id| id.as_str());
                if let Some(target_idx) =
                    resolve_py_import_file(file, level, mod_name, &stem_to_file)
                {
                    for alias in &imp.names {
                        let orig = alias.name.as_str().to_string();
                        let local = alias
                            .asname
                            .as_ref()
                            .map(|a| a.as_str().to_string())
                            .unwrap_or_else(|| orig.clone());
                        file_imports[file_idx].insert(local, (target_idx, orig));
                    }
                }
            }
        }

        let mut classes: Vec<&ast::StmtClassDef> = Vec::new();
        collect_classes(&m.body, &mut classes);
        for cls in &classes {
            let cname = cls.name.as_str().to_string();
            let ckey = (file_idx, cname.clone());
            let bases: Vec<String> = cls
                .bases
                .iter()
                .filter_map(extract_py_base_class_name)
                .collect();
            raw_bases.insert(ckey.clone(), bases);
            classes_by_name.entry(cname).or_default().push(file_idx);
            class_own_defs.insert(ckey, collect_py_class_defs(cls, &file_models[file_idx]));
        }
        file_classes[file_idx] = classes;
    }

    // Resolve cross-file base class DAG: same file -> `from ... import ...` -> globally unique class
    let mut bases_key_map: BTreeMap<PyClassKey, Vec<PyClassKey>> = BTreeMap::new();
    let mut needed_ancestors: BTreeSet<PyClassKey> = BTreeSet::new();
    for (ckey, raw_list) in &raw_bases {
        let (file_idx, _) = ckey;
        let mut resolved_list = Vec::new();
        for base in raw_list {
            let resolved = if class_own_defs.contains_key(&(*file_idx, base.clone())) {
                Some((*file_idx, base.clone()))
            } else if let Some((target_idx, orig)) = file_imports[*file_idx].get(base)
                && class_own_defs.contains_key(&(*target_idx, orig.clone()))
            {
                Some((*target_idx, orig.clone()))
            } else if let Some(cands) = classes_by_name.get(base)
                && cands.len() == 1
            {
                Some((cands[0], base.clone()))
            } else {
                None
            };
            if let Some(parent_key) = resolved
                && parent_key != *ckey
            {
                if parent_key.0 != *file_idx {
                    report.workspace_links.cross_file_superclasses += 1;
                }
                needed_ancestors.insert(parent_key.clone());
                resolved_list.push(parent_key);
            }
        }
        bases_key_map.insert(ckey.clone(), resolved_list);
    }

    // Resolve transitive inherited PyClassDefs for every class
    let mut resolved_defs_by_class: BTreeMap<PyClassKey, PyClassDefs> = BTreeMap::new();
    for ckey in class_own_defs.keys() {
        resolved_defs_by_class.insert(
            ckey.clone(),
            resolve_py_inherited_defs(ckey, &class_own_defs, &bases_key_map),
        );
    }

    let cf_fp_filter = options.cf_fp_refinement_enabled();

    // Pass 1a (cf_fp_filter): Zero-wordlist intra-workspace class release-effect inference.
    // Infers which non-constructor methods on any workspace class perform pure standard resource
    // release / reset (e.g. `os.close`, `fcntl.flock(..., LOCK_UN)`, `self.<f> = None`, `.clear()`
    // without acquiring/populating) — 100% alpha-invariant on class & method names!
    let workspace_release_methods: BTreeMap<String, BTreeSet<String>> = if cf_fp_filter {
        collect_py_workspace_release_methods(&file_classes, &bases_key_map)
    } else {
        BTreeMap::new()
    };

    // Pass 1b: For parent classes referenced by subclasses, collect per-method clear summaries
    let mut class_method_clears: BTreeMap<PyClassKey, BTreeMap<String, MethodClearSummary>> =
        BTreeMap::new();
    for (file_idx, classes) in file_classes.iter().enumerate() {
        for cls in classes {
            let ckey = (file_idx, cls.name.as_str().to_string());
            if !needed_ancestors.contains(&ckey) {
                continue;
            }
            let Some(defs) = resolved_defs_by_class.get(&ckey) else {
                continue;
            };
            let known: BTreeMap<String, &'static str> = defs
                .field_defs
                .iter()
                .map(|(k, (_, kind))| (k.clone(), *kind))
                .collect();
            let field_class_types = if cf_fp_filter {
                collect_py_field_class_types(cls, &defs.field_defs)
            } else {
                BTreeMap::new()
            };
            class_method_clears.insert(
                ckey,
                collect_py_class_method_clears(
                    cls,
                    &known,
                    &field_class_types,
                    &workspace_release_methods,
                    &line_indices[file_idx],
                    cf_fp_filter,
                    &file_models[file_idx],
                ),
            );
        }
    }

    // Pass 2: Full path-sensitive analysis per class using resolved workspace fields & ancestor clears
    for (file_idx, classes) in file_classes.iter().enumerate() {
        let file = files[file_idx].0;
        let lines = &line_indices[file_idx];
        let file_has_cancel_safe_rollback = parsed_modules[file_idx]
            .as_ref()
            .is_some_and(|m| py_stmts_have_cancel_safe_except_rollback(&m.body));
        for cls in classes {
            let ckey = (file_idx, cls.name.as_str().to_string());
            let resolved = resolved_defs_by_class
                .get(&ckey)
                .cloned()
                .unwrap_or_default();
            let ancestor_clears =
                collect_py_ancestor_method_clears(&ckey, &bases_key_map, &class_method_clears);
            analyze_py_class(
                file,
                file_idx,
                lines,
                cls,
                resolved,
                &ancestor_clears,
                &workspace_release_methods,
                &file_models[file_idx],
                file_has_cancel_safe_rollback,
                options,
                report,
            );
        }
    }
}

fn collect_py_class_method_clears(
    cls: &ast::StmtClassDef,
    known_fields: &BTreeMap<String, &'static str>,
    field_class_types: &BTreeMap<String, BTreeSet<String>>,
    workspace_release_methods: &BTreeMap<String, BTreeSet<String>>,
    lines: &LineIndex,
    cf_fp_filter: bool,
    file_models: &ActiveFileModels,
) -> BTreeMap<String, MethodClearSummary> {
    let empty_helpers: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut raw: BTreeMap<String, MethodClearSummary> = BTreeMap::new();
    let mut calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for stmt in &cls.body {
        let (mname, is_async, body) = match stmt {
            Stmt::FunctionDef(f) => (f.name.as_str().to_string(), false, &f.body),
            Stmt::AsyncFunctionDef(f) => (f.name.as_str().to_string(), true, &f.body),
            _ => continue,
        };
        if matches!(mname.as_str(), "__init__" | "__post_init__") {
            continue;
        }
        let mut cfg = PyMethodCfg::new(
            known_fields,
            &empty_helpers,
            field_class_types,
            workspace_release_methods,
            lines,
            is_async,
            cf_fp_filter,
            file_models,
        );
        cfg.analyze_stmts(body, false, false);
        raw.insert(
            mname.clone(),
            MethodClearSummary {
                clears: cfg.clears,
                whole_clears: cfg.whole_clears,
                bulk_clears: cfg.bulk_clears,
            },
        );
        calls.insert(mname, cfg.self_calls);
    }
    let max_iters = if cf_fp_filter { calls.len().max(1) } else { 1 };
    for _ in 0..max_iters {
        let snapshot = raw.clone();
        let mut changed = false;
        for (mname, mcalls) in &calls {
            if let Some(entry) = raw.get_mut(mname) {
                let before = (
                    entry.clears.len(),
                    entry.whole_clears.len(),
                    entry.bulk_clears.len(),
                );
                for callee in mcalls {
                    if let Some(sub) = snapshot.get(callee) {
                        entry.clears.extend(sub.clears.iter().cloned());
                        entry.whole_clears.extend(sub.whole_clears.iter().cloned());
                        entry.bulk_clears.extend(sub.bulk_clears.iter().cloned());
                    }
                }
                if (
                    entry.clears.len(),
                    entry.whole_clears.len(),
                    entry.bulk_clears.len(),
                ) != before
                {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    raw
}

fn extract_py_class_names_from_type(ty: &str, out: &mut BTreeSet<String>) {
    let mut token = String::new();
    for ch in ty.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' || ch == '.' {
            token.push(ch);
        } else if !token.is_empty() {
            if let Some(last) = token.rsplit('.').next()
                && !matches!(
                    last,
                    "None"
                        | "Optional"
                        | "Union"
                        | "Any"
                        | "bool"
                        | "int"
                        | "float"
                        | "str"
                        | "bytes"
                        | "dict"
                        | "set"
                        | "list"
                        | "tuple"
                        | "Dict"
                        | "Set"
                        | "List"
                        | "Tuple"
                        | "unknown"
                )
            {
                out.insert(last.to_string());
            }
            token.clear();
        }
    }
    if !token.is_empty()
        && let Some(last) = token.rsplit('.').next()
        && !matches!(
            last,
            "None"
                | "Optional"
                | "Union"
                | "Any"
                | "bool"
                | "int"
                | "float"
                | "str"
                | "bytes"
                | "dict"
                | "set"
                | "list"
                | "tuple"
                | "Dict"
                | "Set"
                | "List"
                | "Tuple"
                | "unknown"
        )
    {
        out.insert(last.to_string());
    }
}

fn collect_py_field_class_types_from_stmts(
    stmts: &[Stmt],
    out: &mut BTreeMap<String, BTreeSet<String>>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Assign(a) => {
                if let Expr::Call(call) = &*a.value {
                    let callee = expr_type_summary(&call.func);
                    if let Some(last) = callee.rsplit('.').next()
                        && last.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                    {
                        for tgt in &a.targets {
                            if let Some(field) = extract_self_attr(tgt) {
                                out.entry(field).or_default().insert(last.to_string());
                            }
                        }
                    }
                }
            }
            Stmt::AnnAssign(aa) => {
                if let Some(field) = extract_self_attr(&aa.target) {
                    let ty = expr_type_summary(&aa.annotation);
                    extract_py_class_names_from_type(&ty, out.entry(field.clone()).or_default());
                    if let Some(val) = &aa.value
                        && let Expr::Call(call) = &**val
                    {
                        let callee = expr_type_summary(&call.func);
                        if let Some(last) = callee.rsplit('.').next()
                            && last.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                        {
                            out.entry(field).or_default().insert(last.to_string());
                        }
                    }
                }
            }
            Stmt::If(ifs) => {
                collect_py_field_class_types_from_stmts(&ifs.body, out);
                collect_py_field_class_types_from_stmts(&ifs.orelse, out);
            }
            Stmt::For(f) => {
                collect_py_field_class_types_from_stmts(&f.body, out);
                collect_py_field_class_types_from_stmts(&f.orelse, out);
            }
            Stmt::AsyncFor(f) => {
                collect_py_field_class_types_from_stmts(&f.body, out);
                collect_py_field_class_types_from_stmts(&f.orelse, out);
            }
            Stmt::While(w) => {
                collect_py_field_class_types_from_stmts(&w.body, out);
                collect_py_field_class_types_from_stmts(&w.orelse, out);
            }
            Stmt::With(w) => collect_py_field_class_types_from_stmts(&w.body, out),
            Stmt::AsyncWith(w) => collect_py_field_class_types_from_stmts(&w.body, out),
            Stmt::Try(t) => {
                collect_py_field_class_types_from_stmts(&t.body, out);
                for h in &t.handlers {
                    let ExceptHandler::ExceptHandler(eh) = h;
                    collect_py_field_class_types_from_stmts(&eh.body, out);
                }
                collect_py_field_class_types_from_stmts(&t.orelse, out);
                collect_py_field_class_types_from_stmts(&t.finalbody, out);
            }
            Stmt::TryStar(t) => {
                collect_py_field_class_types_from_stmts(&t.body, out);
                for h in &t.handlers {
                    let ExceptHandler::ExceptHandler(eh) = h;
                    collect_py_field_class_types_from_stmts(&eh.body, out);
                }
                collect_py_field_class_types_from_stmts(&t.orelse, out);
                collect_py_field_class_types_from_stmts(&t.finalbody, out);
            }
            Stmt::FunctionDef(f) => collect_py_field_class_types_from_stmts(&f.body, out),
            Stmt::AsyncFunctionDef(f) => collect_py_field_class_types_from_stmts(&f.body, out),
            _ => {}
        }
    }
}

fn collect_py_field_class_types(
    cls: &ast::StmtClassDef,
    field_defs: &BTreeMap<String, (String, &'static str)>,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (field, (ty, _)) in field_defs {
        let mut names = BTreeSet::new();
        extract_py_class_names_from_type(ty, &mut names);
        if !names.is_empty() {
            out.insert(field.clone(), names);
        }
    }
    collect_py_field_class_types_from_stmts(&cls.body, &mut out);
    out
}

#[derive(Default)]
struct PyReleaseEffectSummary {
    does_release: bool,
    does_acquire: bool,
    self_calls: BTreeSet<String>,
}

fn py_expr_is_unlock_flag(expr: &Expr) -> bool {
    let s = expr_type_summary(expr);
    s == "LOCK_UN" || s.ends_with(".LOCK_UN")
}

fn py_expr_is_lock_acquire_flag(expr: &Expr) -> bool {
    let s = expr_type_summary(expr);
    s == "LOCK_EX" || s.ends_with(".LOCK_EX") || s == "LOCK_SH" || s.ends_with(".LOCK_SH")
}

fn py_inspect_release_assign(tgt: &Expr, val: &Expr, out: &mut PyReleaseEffectSummary) {
    let lhs_elts = match tgt {
        Expr::Tuple(t) => Some(t.elts.as_slice()),
        Expr::List(l) => Some(l.elts.as_slice()),
        _ => None,
    };
    let rhs_elts = match val {
        Expr::Tuple(t) => Some(t.elts.as_slice()),
        Expr::List(l) => Some(l.elts.as_slice()),
        _ => None,
    };
    if let (Some(lhs), Some(rhs)) = (lhs_elts, rhs_elts)
        && lhs.len() == rhs.len()
    {
        for (l, r) in lhs.iter().zip(rhs.iter()) {
            py_inspect_release_assign(l, r, out);
        }
        return;
    }
    if extract_self_attr(tgt).is_some() {
        if expr_is_py_clear(val) {
            out.does_release = true;
        } else if !matches!(val, Expr::Constant(_)) {
            out.does_acquire = true;
        }
    }
}

fn py_inspect_release_expr(expr: &Expr, out: &mut PyReleaseEffectSummary) {
    match expr {
        Expr::Await(aw) => py_inspect_release_expr(&aw.value, out),
        Expr::Call(call) => {
            let callee = expr_type_summary(&call.func);
            if callee == "os.close" {
                out.does_release = true;
            } else if callee == "os.open" {
                out.does_acquire = true;
            } else if callee == "fcntl.flock" || callee == "fcntl.lockf" {
                if call.args.iter().any(py_expr_is_unlock_flag) {
                    out.does_release = true;
                }
                if call.args.iter().any(py_expr_is_lock_acquire_flag) {
                    out.does_acquire = true;
                }
            }
            if let Expr::Attribute(attr) = &*call.func {
                let mname = attr.attr.as_str();
                if matches!(&*attr.value, Expr::Name(n) if n.id.as_str() == "self") {
                    out.self_calls.insert(mname.to_string());
                } else if extract_self_attr(&attr.value).is_some() {
                    if matches!(
                        mname,
                        "clear"
                            | "cancel"
                            | "close"
                            | "aclose"
                            | "terminate"
                            | "kill"
                            | "shutdown"
                            | "dispose"
                            | "release"
                    ) {
                        out.does_release = true;
                    } else if matches!(
                        mname,
                        "add" | "append" | "extend" | "put" | "put_nowait" | "acquire"
                    ) {
                        out.does_acquire = true;
                    }
                }
            }
            for arg in &call.args {
                py_inspect_release_expr(arg, out);
            }
            for kw in &call.keywords {
                py_inspect_release_expr(&kw.value, out);
            }
        }
        _ => {}
    }
}

fn py_stmts_release_effect_summary(stmts: &[Stmt], out: &mut PyReleaseEffectSummary) {
    for stmt in stmts {
        match stmt {
            Stmt::Assign(a) => {
                py_inspect_release_expr(&a.value, out);
                for tgt in &a.targets {
                    py_inspect_release_assign(tgt, &a.value, out);
                }
            }
            Stmt::AnnAssign(aa) => {
                if let Some(val) = &aa.value {
                    py_inspect_release_expr(val, out);
                    py_inspect_release_assign(&aa.target, val, out);
                }
            }
            Stmt::Expr(es) => py_inspect_release_expr(&es.value, out),
            Stmt::Return(r) => {
                if let Some(v) = &r.value {
                    py_inspect_release_expr(v, out);
                }
            }
            Stmt::If(ifs) => {
                py_stmts_release_effect_summary(&ifs.body, out);
                py_stmts_release_effect_summary(&ifs.orelse, out);
            }
            Stmt::For(f) => {
                py_stmts_release_effect_summary(&f.body, out);
                py_stmts_release_effect_summary(&f.orelse, out);
            }
            Stmt::AsyncFor(f) => {
                py_stmts_release_effect_summary(&f.body, out);
                py_stmts_release_effect_summary(&f.orelse, out);
            }
            Stmt::While(w) => {
                py_stmts_release_effect_summary(&w.body, out);
                py_stmts_release_effect_summary(&w.orelse, out);
            }
            Stmt::With(w) => py_stmts_release_effect_summary(&w.body, out),
            Stmt::AsyncWith(w) => py_stmts_release_effect_summary(&w.body, out),
            Stmt::Try(t) => {
                py_stmts_release_effect_summary(&t.body, out);
                for h in &t.handlers {
                    let ExceptHandler::ExceptHandler(eh) = h;
                    py_stmts_release_effect_summary(&eh.body, out);
                }
                py_stmts_release_effect_summary(&t.orelse, out);
                py_stmts_release_effect_summary(&t.finalbody, out);
            }
            Stmt::TryStar(t) => {
                py_stmts_release_effect_summary(&t.body, out);
                for h in &t.handlers {
                    let ExceptHandler::ExceptHandler(eh) = h;
                    py_stmts_release_effect_summary(&eh.body, out);
                }
                py_stmts_release_effect_summary(&t.orelse, out);
                py_stmts_release_effect_summary(&t.finalbody, out);
            }
            _ => {}
        }
    }
}

fn collect_py_workspace_release_methods(
    file_classes: &[Vec<&ast::StmtClassDef>],
    bases_key_map: &BTreeMap<PyClassKey, Vec<PyClassKey>>,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut per_key: BTreeMap<PyClassKey, BTreeSet<String>> = BTreeMap::new();
    for (file_idx, classes) in file_classes.iter().enumerate() {
        for cls in classes {
            let ckey = (file_idx, cls.name.as_str().to_string());
            let mut summaries: BTreeMap<String, PyReleaseEffectSummary> = BTreeMap::new();
            for stmt in &cls.body {
                let (mname, body) = match stmt {
                    Stmt::FunctionDef(f) => (f.name.as_str().to_string(), &f.body),
                    Stmt::AsyncFunctionDef(f) => (f.name.as_str().to_string(), &f.body),
                    _ => continue,
                };
                if matches!(mname.as_str(), "__init__" | "__post_init__") {
                    continue;
                }
                let mut sum = PyReleaseEffectSummary::default();
                py_stmts_release_effect_summary(body, &mut sum);
                summaries.insert(mname, sum);
            }
            let mut released: BTreeSet<String> = summaries
                .iter()
                .filter(|(_, s)| s.does_release && !s.does_acquire)
                .map(|(m, _)| m.clone())
                .collect();
            for _ in 0..summaries.len().max(1) {
                let before = released.len();
                for (m, s) in &summaries {
                    if !s.does_acquire && s.self_calls.iter().any(|c| released.contains(c)) {
                        released.insert(m.clone());
                    }
                }
                if released.len() == before {
                    break;
                }
            }
            if !released.is_empty() {
                per_key.insert(ckey, released);
            }
        }
    }

    // Inherit release methods along class inheritance DAG
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    fn dfs_rel(
        cur: &PyClassKey,
        bases_map: &BTreeMap<PyClassKey, Vec<PyClassKey>>,
        per_key: &BTreeMap<PyClassKey, BTreeSet<String>>,
        visited: &mut BTreeSet<PyClassKey>,
        acc: &mut BTreeSet<String>,
    ) {
        if !visited.insert(cur.clone()) {
            return;
        }
        if let Some(bases) = bases_map.get(cur) {
            for b in bases {
                dfs_rel(b, bases_map, per_key, visited, acc);
            }
        }
        if let Some(ms) = per_key.get(cur) {
            acc.extend(ms.iter().cloned());
        }
    }
    for (file_idx, classes) in file_classes.iter().enumerate() {
        for cls in classes {
            let cname = cls.name.as_str().to_string();
            let ckey = (file_idx, cname.clone());
            let mut acc = BTreeSet::new();
            let mut visited = BTreeSet::new();
            dfs_rel(&ckey, bases_key_map, &per_key, &mut visited, &mut acc);
            if !acc.is_empty() {
                out.entry(cname).or_default().extend(acc);
            }
        }
    }
    out
}

fn collect_py_ancestor_method_clears(
    ckey: &PyClassKey,
    bases_map: &BTreeMap<PyClassKey, Vec<PyClassKey>>,
    class_method_clears: &BTreeMap<PyClassKey, BTreeMap<String, MethodClearSummary>>,
) -> BTreeMap<String, (usize, MethodClearSummary)> {
    fn dfs(
        cur: &PyClassKey,
        bases_map: &BTreeMap<PyClassKey, Vec<PyClassKey>>,
        class_method_clears: &BTreeMap<PyClassKey, BTreeMap<String, MethodClearSummary>>,
        visited: &mut BTreeSet<PyClassKey>,
        out: &mut BTreeMap<String, (usize, MethodClearSummary)>,
    ) {
        if !visited.insert(cur.clone()) {
            return;
        }
        if let Some(bases) = bases_map.get(cur) {
            for b in bases {
                dfs(b, bases_map, class_method_clears, visited, out);
            }
        }
        if let Some(cmap) = class_method_clears.get(cur) {
            for (mname, summary) in cmap {
                out.insert(mname.clone(), (cur.0, summary.clone()));
            }
        }
    }
    let mut out = BTreeMap::new();
    let mut visited = BTreeSet::new();
    visited.insert(ckey.clone());
    if let Some(bases) = bases_map.get(ckey) {
        for b in bases {
            dfs(b, bases_map, class_method_clears, &mut visited, &mut out);
        }
    }
    out
}

#[derive(Default, Clone)]
struct PyClassDefs {
    field_defs: BTreeMap<String, (String, &'static str)>,
    sync_waiters: BTreeMap<String, String>,
    sync_locks: BTreeMap<String, String>,
}

fn extract_py_base_class_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Name(n) => Some(n.id.as_str().to_string()),
        Expr::Subscript(s) => extract_py_base_class_name(&s.value),
        Expr::Attribute(a) => Some(a.attr.as_str().to_string()),
        _ => None,
    }
}

fn collect_py_class_defs(
    cls: &ast::StmtClassDef,
    file_models: &ActiveFileModels,
) -> PyClassDefs {
    let mut defs = PyClassDefs::default();
    for stmt in &cls.body {
        match stmt {
            Stmt::AnnAssign(aa) => {
                if let Expr::Name(n) = &*aa.target {
                    let fname = n.id.as_str().to_string();
                    let ty_str = expr_type_summary(&aa.annotation);
                    let init_ty = aa.value.as_deref().map(infer_py_expr_type);
                    record_py_field(
                        &fname,
                        &ty_str,
                        init_ty.as_deref(),
                        file_models,
                        &mut defs.field_defs,
                        &mut defs.sync_waiters,
                        &mut defs.sync_locks,
                    );
                }
            }
            Stmt::Assign(a) => {
                let init_ty = infer_py_expr_type(&a.value);
                for tgt in &a.targets {
                    if let Expr::Name(n) = tgt {
                        let fname = n.id.as_str().to_string();
                        if !fname.chars().all(|c| c.is_ascii_uppercase() || c == '_' || c.is_ascii_digit()) {
                            record_py_field(
                                &fname,
                                &init_ty,
                                None,
                                file_models,
                                &mut defs.field_defs,
                                &mut defs.sync_waiters,
                                &mut defs.sync_locks,
                            );
                        }
                    }
                }
            }
            Stmt::FunctionDef(f)
                if matches!(f.name.as_str(), "__init__" | "__post_init__") =>
            {
                collect_init_self_fields(
                    &f.body,
                    file_models,
                    &mut defs.field_defs,
                    &mut defs.sync_waiters,
                    &mut defs.sync_locks,
                );
            }
            _ => {}
        }
    }
    defs
}

fn resolve_py_inherited_defs(
    class_key: &PyClassKey,
    class_own_defs: &BTreeMap<PyClassKey, PyClassDefs>,
    bases_map: &BTreeMap<PyClassKey, Vec<PyClassKey>>,
) -> PyClassDefs {
    fn dfs(
        ckey: &PyClassKey,
        class_own_defs: &BTreeMap<PyClassKey, PyClassDefs>,
        bases_map: &BTreeMap<PyClassKey, Vec<PyClassKey>>,
        visited: &mut BTreeSet<PyClassKey>,
        out: &mut PyClassDefs,
    ) {
        if !visited.insert(ckey.clone()) {
            return;
        }
        if let Some(bases) = bases_map.get(ckey) {
            for b in bases {
                dfs(b, class_own_defs, bases_map, visited, out);
            }
        }
        if let Some(own) = class_own_defs.get(ckey) {
            for (k, v) in &own.field_defs {
                out.field_defs.insert(k.clone(), v.clone());
            }
            for (k, v) in &own.sync_waiters {
                out.sync_waiters.insert(k.clone(), v.clone());
            }
            for (k, v) in &own.sync_locks {
                out.sync_locks.insert(k.clone(), v.clone());
            }
        }
    }
    let mut out = PyClassDefs::default();
    let mut visited = BTreeSet::new();
    dfs(class_key, class_own_defs, bases_map, &mut visited, &mut out);
    out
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

#[allow(clippy::too_many_arguments)]
fn analyze_py_class(
    file: &str,
    file_idx: usize,
    lines: &LineIndex,
    cls: &ast::StmtClassDef,
    resolved: PyClassDefs,
    ancestor_clears: &BTreeMap<String, (usize, MethodClearSummary)>,
    workspace_release_methods: &BTreeMap<String, BTreeSet<String>>,
    file_models: &ActiveFileModels,
    file_has_cancel_safe_rollback: bool,
    options: ScanOptions,
    report: &mut AstScanReport,
) {
    let cf_fp_filter = options.cf_fp_refinement_enabled();
    let class_name = cls.name.as_str().to_string();
    let class_line = lines.line_of(cls.range().start().to_usize());

    // 1. Use resolved workspace own + inherited fields (pure AST types / initializers only)
    let field_defs = resolved.field_defs;
    let sync_waiter_fields = resolved.sync_waiters;
    let sync_lock_fields = resolved.sync_locks;

    let known_fields: BTreeMap<String, &'static str> = field_defs
        .iter()
        .map(|(k, (_, kind))| (k.clone(), *kind))
        .collect();
    let field_class_types: BTreeMap<String, BTreeSet<String>> = if cf_fp_filter {
        collect_py_field_class_types(cls, &field_defs)
    } else {
        BTreeMap::new()
    };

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

    // Pass 1 (lightweight): pre-collect per-method direct clears + self_calls so Pass 2's
    // `except` rollback handler can recognize 1-hop cleanup helpers (e.g. `self._release_acquired()`).
    let empty_helpers: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut raw_method_clears: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut raw_method_calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for stmt in &cls.body {
        let (mname, is_async, body) = match stmt {
            Stmt::FunctionDef(f) => (f.name.as_str().to_string(), false, &f.body),
            Stmt::AsyncFunctionDef(f) => (f.name.as_str().to_string(), true, &f.body),
            _ => continue,
        };
        let mut pre = PyMethodCfg::new(
            &known_fields,
            &empty_helpers,
            &field_class_types,
            workspace_release_methods,
            lines,
            is_async,
            cf_fp_filter,
            file_models,
        );
        pre.analyze_stmts(body, false, false);
        raw_method_clears.insert(mname.clone(), pre.clears);
        raw_method_calls.insert(mname, pre.self_calls);
    }
    let mut helper_clears_1hop: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (mname, (_, summary)) in ancestor_clears {
        helper_clears_1hop.insert(mname.clone(), summary.clears.clone());
    }
    for (mname, clears) in &raw_method_clears {
        helper_clears_1hop.insert(mname.clone(), clears.clone());
    }
    let closure_iters = if cf_fp_filter {
        raw_method_calls.len().max(1)
    } else {
        1
    };
    for _ in 0..closure_iters {
        let snapshot = helper_clears_1hop.clone();
        let mut changed = false;
        for (mname, calls) in &raw_method_calls {
            let entry = helper_clears_1hop.entry(mname.clone()).or_default();
            let before = entry.len();
            for callee in calls {
                if let Some(c) = snapshot.get(callee) {
                    entry.extend(c.iter().cloned());
                } else if let Some((_, sub)) = ancestor_clears.get(callee) {
                    entry.extend(sub.clears.iter().cloned());
                }
            }
            if entry.len() != before {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut methods: Vec<MethodFieldSummary> = Vec::new();
    let mut method_super_calls: Vec<BTreeSet<String>> = Vec::new();
    let mut task_fields: BTreeSet<String> = BTreeSet::new();
    let mut effectful_removed_cols: BTreeSet<String> = BTreeSet::new();
    let mut has_dunder_teardown_any = false;
    let mut class_has_cancel_safe_rollback = file_has_cancel_safe_rollback;
    let mut deferred_cancel_bypassed: Vec<(String, usize, Vec<String>, String)> = Vec::new();
    let mut deferred_narrow_rollbacks: Vec<(String, usize, Vec<String>, String)> = Vec::new();

    // 2. Analyze every method with path-sensitive CFG + 1-hop rollback + Python `CancelledError` semantics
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
        if is_dunder_teardown {
            has_dunder_teardown_any = true;
        }
        let is_fluent = !is_ctor && py_stmts_end_with_return_self(body);
        let is_sink_return = !is_ctor && !py_stmts_return_non_none_value(body);

        let mut cfg = PyMethodCfg::new(
            &known_fields,
            &helper_clears_1hop,
            &field_class_types,
            workspace_release_methods,
            lines,
            is_async,
            cf_fp_filter,
            file_models,
        );
        cfg.analyze_stmts(body, false, false);
        if cfg.has_cancel_safe_except_rollback {
            class_has_cancel_safe_rollback = true;
        }

        task_fields.extend(cfg.assigned_task_fields.iter().cloned());
        effectful_removed_cols.extend(cfg.effectful_removed_fields.iter().cloned());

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

        method_super_calls.push(cfg.super_calls.clone());
        methods.push(MethodFieldSummary {
            method_name: mname.clone(),
            line: mline,
            is_async,
            is_constructor: is_ctor,
            is_teardown: is_dunder_teardown,
            is_drop_teardown: is_dunder_teardown,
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

        // Pass C: Path-sensitive early `raise` state tear outside `try/finally` (via frozen transition_kernel)
        if !cfg.early_raise_torn_fields.is_empty() && !is_ctor {
            let fields = ilvm_core::transition_kernel::evaluate_early_fault_tear(
                &ilvm_core::transition_kernel::EarlyFaultTransitionIr {
                    mutated_before_fault: cfg.early_raise_torn_fields.clone(),
                    rolled_back_on_fault: BTreeSet::new(),
                    monotonic_latch_fields: BTreeSet::new(),
                },
            );
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::EarlyReturnStateTear,
                patterns: Vec::new(),
                language: Language::Python,
                file: file.to_string(),
                line: cfg.first_raise_line.unwrap_or(mline),
                type_name: class_name.clone(),
                method_name: Some(mname.clone()),
                caller_scope: None,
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
                caller_scope: None,
                fields: fields.clone(),
                summary: format!(
                    "async `{class_name}.{mname}()` mutates [{}] before `await` and clears/restores after `await` without `finally` / `CancelledError` handler — task cancellation leaves torn/leaked state",
                    fields.join(", ")
                ),
                fix_hint: "Move cleanup into a `finally:` block (not just `except Exception:`, which misses `asyncio.CancelledError`).".to_string(),
            });
        }

        // Pass D2 (deferred): Python 3.8+ `except <Narrow>:` cleanup bypassed by `asyncio.CancelledError`,
        // enriched with `catch_granularity_mismatch` when a sibling method in the class/file already catches `BaseException`.
        if is_async && let Some((exc_line, resources, exc_name)) = cfg.cancel_bypassed_cleanups.first() {
            deferred_cancel_bypassed.push((
                mname.clone(),
                *exc_line,
                resources.clone(),
                exc_name.clone(),
            ));
        }
        if is_async {
            for (exc_line, targets, exc_name) in cfg.narrow_except_rollbacks {
                deferred_narrow_rollbacks.push((mname.clone(), exc_line, targets, exc_name));
            }
        }
    }

    // Emit Pass D2 & Catch-Granularity-Mismatch findings now that class-wide `BaseException` usage is known
    let mut emitted_cancel_lines: BTreeSet<(String, usize)> = BTreeSet::new();
    for (mname, exc_line, resources, exc_name) in deferred_cancel_bypassed {
        emitted_cancel_lines.insert((mname.clone(), exc_line));
        let (patterns, summary, fix_hint) = if class_has_cancel_safe_rollback {
            (
                vec!["catch_granularity_mismatch".to_string()],
                format!(
                    "async `{class_name}.{mname}()` rolls back/cleans up [{}] inside narrow `except {exc_name}:` across `await`, while sibling async code in this class/file catches `BaseException`/`CancelledError` — task cancellation bypasses rollback",
                    resources.join(", ")
                ),
                "Widen `except` to `BaseException` (matching sibling cancel-safe rollback in this class/file) or move cleanup into `finally:` / `anyio.CancelScope(shield=True)`.".to_string(),
            )
        } else {
            (
                Vec::new(),
                format!(
                    "async `{class_name}.{mname}()` cleans up [{}] inside `except {exc_name}:` across `await` without `finally:` or `except BaseException:` — Python 3.8+ `asyncio.CancelledError` bypasses cleanup",
                    resources.join(", ")
                ),
                "Catch `BaseException` (and shield cleanup with `anyio.CancelScope(shield=True)` / `try/finally`) so task cancellation still releases resources.".to_string(),
            )
        };
        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::AsyncAwaitCancelUnsafe,
            patterns,
            language: Language::Python,
            file: file.to_string(),
            line: exc_line,
            type_name: class_name.clone(),
            method_name: Some(mname),
            caller_scope: None,
            fields: resources,
            summary,
            fix_hint,
        });
    }
    if class_has_cancel_safe_rollback {
        for (mname, exc_line, targets, exc_name) in deferred_narrow_rollbacks {
            if !emitted_cancel_lines.insert((mname.clone(), exc_line)) {
                continue;
            }
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::AsyncAwaitCancelUnsafe,
                patterns: vec!["catch_granularity_mismatch".to_string()],
                language: Language::Python,
                file: file.to_string(),
                line: exc_line,
                type_name: class_name.clone(),
                method_name: Some(mname),
                caller_scope: None,
                fields: targets.clone(),
                summary: format!(
                    "async `{class_name}` rolls back [{}] and re-raises inside narrow `except {exc_name}:` across `await`, while sibling async code in this class/file catches `BaseException`/`CancelledError` — `asyncio.CancelledError` bypasses rollback",
                    targets.join(", ")
                ),
                fix_hint: "Widen `except` to `BaseException` (consistent with sibling rollback in this class/file) so cancellation restores state before propagating.".to_string(),
            });
        }
    }

    if field_defs.is_empty() && sync_waiter_fields.is_empty() {
        return;
    }

    // 3. Intra-class call-graph propagation (multi-hop closure when cf_fp_filter enabled) + pure Sink-Teardown discovery
    let mut counted_super_links: BTreeSet<(usize, String)> = BTreeSet::new();
    let prop_iters = if cf_fp_filter { methods.len().max(1) } else { 1 };
    for _ in 0..prop_iters {
        let helper_clears: HelperClearsMap = methods
            .iter()
            .map(|m| {
                (
                    m.method_name.clone(),
                    (m.clears.clone(), m.whole_clears.clone(), m.bulk_clears.clone()),
                )
            })
            .collect();
        let mut changed = false;
        for (idx, (m, super_calls)) in methods.iter_mut().zip(method_super_calls.iter()).enumerate()
        {
            let before = (m.clears.len(), m.whole_clears.len(), m.bulk_clears.len());
            let calls: Vec<String> = m.self_calls.iter().cloned().collect();
            for callee in calls {
                if let Some((c, wc, bc)) = helper_clears.get(&callee) {
                    m.clears.extend(c.iter().cloned());
                    m.whole_clears.extend(wc.iter().cloned());
                    m.bulk_clears.extend(bc.iter().cloned());
                } else if let Some((anc_file_idx, sub)) = ancestor_clears.get(&callee) {
                    m.clears.extend(sub.clears.iter().cloned());
                    m.whole_clears.extend(sub.whole_clears.iter().cloned());
                    m.bulk_clears.extend(sub.bulk_clears.iter().cloned());
                    if *anc_file_idx != file_idx
                        && counted_super_links.insert((idx, format!("self:{callee}")))
                    {
                        report.workspace_links.cross_file_super_calls += 1;
                    }
                }
            }
            for sup_callee in super_calls {
                if let Some((anc_file_idx, sub)) = ancestor_clears.get(sup_callee) {
                    m.clears.extend(sub.clears.iter().cloned());
                    m.whole_clears.extend(sub.whole_clears.iter().cloned());
                    m.bulk_clears.extend(sub.bulk_clears.iter().cloned());
                    if *anc_file_idx != file_idx
                        && counted_super_links.insert((idx, format!("super:{sup_callee}")))
                    {
                        report.workspace_links.cross_file_super_calls += 1;
                    }
                }
            }
            if (m.clears.len(), m.whole_clears.len(), m.bulk_clears.len()) != before {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for m in &mut methods {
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
        if options.heuristic_audit
            && !m.is_teardown
            && !m.is_constructor
            && is_audit_teardown_name(&m.method_name)
            && !m.clears.is_empty()
        {
            let populates_res = m.populates.iter().any(|f| {
                field_tracks.get(f).is_some_and(|sf| {
                    matches!(sf.kind.as_str(), "collection" | "handle" | "option")
                })
            });
            if !populates_res {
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

    let mut matrix_emitted = false;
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
            caller_scope: None,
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
            matrix_emitted = true;
        }
    }

    // Stage-1 Heuristic Candidate Locator ONLY (never emits raw heuristic alerts!):
    if options.heuristic_audit && !matrix_emitted && has_teardown && !active_fields.is_empty() {
        let bits = active_fields.len().clamp(1, 30) as u32;
        report.matrices.push(TypeStateMatrix {
            file: file.to_string(),
            line: class_line,
            language: Language::Python,
            type_name: class_name.clone(),
            suppressed_clippy_bools: false,
            has_teardown_method: has_teardown,
            state_fields: field_tracks.values().cloned().collect(),
            methods: methods.clone(),
            combo_states: 1u64 << bits,
        });
    }

    // 5. Pass B & B3: Asymmetric Init/Teardown Cleanup & Missing Teardown Cleanup (via frozen transition_kernel)
    let teardown_methods: Vec<ilvm_core::transition_kernel::IrTeardownMethod> = methods
        .iter()
        .filter(|m| m.is_teardown)
        .map(|m| ilvm_core::transition_kernel::IrTeardownMethod {
            name: m.method_name.clone(),
            clears: m.clears.clone(),
        })
        .collect();
    let check_spawned_tasks_only = teardown_methods.is_empty() && !task_fields.is_empty();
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
                always_tracked_resource: matches!(kind, ilvm_core::transition_kernel::IrFieldKind::Handle)
                    || task_fields.contains(&f.name),
                requires_explicit_teardown: matches!(
                    f.kind.as_str(),
                    "collection" | "handle" | "option"
                ),
            }
        })
        .collect();
    let lifecycle_verdict = ilvm_core::transition_kernel::evaluate_type_lifecycle(
        &ilvm_core::transition_kernel::TypeLifecycleIr {
            fields: ir_fields,
            check_missing_teardown: teardown_methods.is_empty()
                && !check_spawned_tasks_only
                && !has_dunder_teardown_any
                && !effectful_removed_cols.is_empty(),
            teardown_methods,
            precision: ilvm_core::transition_kernel::LifecyclePrecision::Standard,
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
            language: Language::Python,
            file: file.to_string(),
            line: class_line,
            type_name: class_name.clone(),
            method_name: Some(asym.teardown_names.join(",")),
            caller_scope: None,
            fields: asym.uncleaned_fields.clone(),
            summary: format!(
                "class `{class_name}` teardown [{}] does not clear/cancel tracked resource(s) [{}]",
                asym.teardown_names.join(", "),
                asym.uncleaned_fields.join(", ")
            ),
            fix_hint: "Clear all dicts/sets/queues and `.cancel()`/`.close()` all Task/handle fields in teardown (`close`/`__aexit__`).".to_string(),
        });
    } else if check_spawned_tasks_only {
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
                caller_scope: None,
                fields: uncancelled.clone(),
                summary: format!(
                    "class `{class_name}` spawns background task(s) [{}] without any `.cancel()` teardown path",
                    uncancelled.join(", ")
                ),
                fix_hint: "Cancel and await background tasks in `close()` / `__aexit__()` to prevent orphaned asyncio tasks.".to_string(),
            });
        }
    } else if !lifecycle_verdict.missing_teardown_fields.is_empty() {
        let missing_teardown = lifecycle_verdict.missing_teardown_fields;
        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::MissingTeardownCleanup,
            patterns: Vec::new(),
            language: Language::Python,
            file: file.to_string(),
            line: class_line,
            type_name: class_name.clone(),
            method_name: None,
            caller_scope: None,
            fields: missing_teardown.clone(),
            summary: format!(
                "class `{class_name}` stores effectfully-released resources in [{}] without `__aexit__`/`__exit__` or any bulk `.clear()` teardown",
                missing_teardown.join(", ")
            ),
            fix_hint: "Add a teardown method (`close`/`__aexit__`) that releases every remaining resource and clears the collection.".to_string(),
        });
    }

    // Pass E: Synchronous Re-entrant State Tear Before Resource Arming (`sync_reentrant_arm_after_stop`)
    detect_py_sync_reentrant_arm_after_stop(file, &class_name, lines, cls, &known_fields, report);
}

fn record_py_field(
    fname: &str,
    ty_str: &str,
    init_ty: Option<&str>,
    file_models: &ActiveFileModels,
    field_defs: &mut BTreeMap<String, (String, &'static str)>,
    sync_waiters: &mut BTreeMap<String, String>,
    sync_locks: &mut BTreeMap<String, String>,
) {
    let effective = if ty_str == "unknown" {
        init_ty.unwrap_or("unknown")
    } else {
        ty_str
    };
    if let Some(kind) = file_models.classify_type(effective) {
        field_defs
            .entry(fname.to_string())
            .or_insert_with(|| (effective.to_string(), kind));
        return;
    }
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
    file_models: &ActiveFileModels,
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
                            file_models,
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
                        file_models,
                        field_defs,
                        sync_waiters,
                        sync_locks,
                    );
                }
            }
            Stmt::If(ifs) => {
                collect_init_self_fields(&ifs.body, file_models, field_defs, sync_waiters, sync_locks);
                collect_init_self_fields(&ifs.orelse, file_models, field_defs, sync_waiters, sync_locks);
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

fn py_stmt_is_compound(stmt: &Stmt) -> bool {
    matches!(
        stmt,
        Stmt::If(_)
            | Stmt::For(_)
            | Stmt::AsyncFor(_)
            | Stmt::While(_)
            | Stmt::With(_)
            | Stmt::AsyncWith(_)
            | Stmt::Try(_)
            | Stmt::TryStar(_)
            | Stmt::Match(_)
    )
}

fn py_stmt_is_self_field_assign(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Assign(a) => a.targets.iter().any(|t| extract_self_attr(t).is_some()),
        Stmt::AnnAssign(a) => extract_self_attr(&a.target).is_some(),
        _ => false,
    }
}

fn py_stmt_can_raise(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Raise(_) | Stmt::Assert(_) => true,
        Stmt::Expr(e) => py_expr_can_raise(&e.value),
        Stmt::Assign(a) => py_expr_can_raise(&a.value),
        Stmt::AnnAssign(a) => a.value.as_deref().is_some_and(py_expr_can_raise),
        Stmt::AugAssign(a) => py_expr_can_raise(&a.value),
        Stmt::Return(r) => r.value.as_deref().is_some_and(py_expr_can_raise),
        Stmt::If(ifs) => {
            py_expr_can_raise(&ifs.test)
                || ifs.body.iter().any(py_stmt_can_raise)
                || ifs.orelse.iter().any(py_stmt_can_raise)
        }
        Stmt::For(f) => py_expr_can_raise(&f.iter) || f.body.iter().any(py_stmt_can_raise),
        Stmt::AsyncFor(f) => py_expr_can_raise(&f.iter) || f.body.iter().any(py_stmt_can_raise),
        Stmt::While(w) => py_expr_can_raise(&w.test) || w.body.iter().any(py_stmt_can_raise),
        Stmt::With(w) => {
            w.items
                .iter()
                .any(|it| py_expr_can_raise(&it.context_expr))
                || w.body.iter().any(py_stmt_can_raise)
        }
        Stmt::AsyncWith(w) => {
            w.items
                .iter()
                .any(|it| py_expr_can_raise(&it.context_expr))
                || w.body.iter().any(py_stmt_can_raise)
        }
        Stmt::Try(t) => {
            t.body.iter().any(py_stmt_can_raise)
                || t.orelse.iter().any(py_stmt_can_raise)
                || t.finalbody.iter().any(py_stmt_can_raise)
        }
        Stmt::TryStar(t) => {
            t.body.iter().any(py_stmt_can_raise)
                || t.orelse.iter().any(py_stmt_can_raise)
                || t.finalbody.iter().any(py_stmt_can_raise)
        }
        Stmt::Match(m) => {
            py_expr_can_raise(&m.subject)
                || m.cases.iter().any(|c| c.body.iter().any(py_stmt_can_raise))
        }
        _ => false,
    }
}

fn py_expr_can_raise(expr: &Expr) -> bool {
    match expr {
        Expr::Call(_) | Expr::Await(_) | Expr::Subscript(_) => true,
        Expr::BoolOp(b) => b.values.iter().any(py_expr_can_raise),
        Expr::BinOp(b) => py_expr_can_raise(&b.left) || py_expr_can_raise(&b.right),
        Expr::UnaryOp(u) => py_expr_can_raise(&u.operand),
        Expr::IfExp(i) => {
            py_expr_can_raise(&i.test)
                || py_expr_can_raise(&i.body)
                || py_expr_can_raise(&i.orelse)
        }
        Expr::Compare(c) => {
            py_expr_can_raise(&c.left) || c.comparators.iter().any(py_expr_can_raise)
        }
        Expr::List(l) => l.elts.iter().any(py_expr_can_raise),
        Expr::Tuple(t) => t.elts.iter().any(py_expr_can_raise),
        Expr::Set(s) => s.elts.iter().any(py_expr_can_raise),
        Expr::Dict(d) => {
            d.keys
                .iter()
                .flatten()
                .any(py_expr_can_raise)
                || d.values.iter().any(py_expr_can_raise)
        }
        _ => false,
    }
}

fn py_expr_catches_cancelled(expr: &Expr) -> bool {
    match expr {
        Expr::Name(n) => matches!(n.id.as_str(), "BaseException" | "CancelledError"),
        Expr::Attribute(a) => {
            matches!(a.attr.as_str(), "BaseException" | "CancelledError")
                || (a.attr.as_str() == "Cancelled"
                    && matches!(a.value.as_ref(), Expr::Name(v) if v.id.as_str() == "trio"))
        }
        Expr::Call(c) => match c.func.as_ref() {
            Expr::Name(n) => n.id.as_str() == "get_cancelled_exc_class",
            Expr::Attribute(a) => a.attr.as_str() == "get_cancelled_exc_class",
            _ => false,
        },
        Expr::Tuple(t) => t.elts.iter().any(py_expr_catches_cancelled),
        _ => false,
    }
}

fn handler_catches_cancelled_error(eh: &ast::ExceptHandlerExceptHandler) -> bool {
    match eh.type_.as_deref() {
        None => true, // bare `except:` catches BaseException including CancelledError
        Some(ty) => py_expr_catches_cancelled(ty),
    }
}

struct PyMethodCfg<'a> {
    known_fields: &'a BTreeMap<String, &'static str>,
    helper_clears: &'a BTreeMap<String, BTreeSet<String>>,
    field_class_types: &'a BTreeMap<String, BTreeSet<String>>,
    workspace_release_methods: &'a BTreeMap<String, BTreeSet<String>>,
    lines: &'a LineIndex,
    is_async: bool,
    cf_fp_filter: bool,
    file_models: &'a ActiveFileModels,
    reads: BTreeSet<String>,
    guards: BTreeSet<String>,
    populates: BTreeSet<String>,
    clears: BTreeSet<String>,
    whole_clears: BTreeSet<String>,
    bulk_clears: BTreeSet<String>,
    self_calls: BTreeSet<String>,
    super_calls: BTreeSet<String>,
    assigned_task_fields: BTreeSet<String>,
    local_aliases: BTreeMap<String, String>,
    removed_col_vars: BTreeMap<String, String>,
    effectful_removed_fields: BTreeSet<String>,
    await_points: usize,
    early_exits: usize,

    in_guard: bool,
    in_except_rollback_handler: bool,
    currently_mutated: BTreeSet<String>,
    mutated_before_await: BTreeSet<String>,
    early_raise_torn_fields: BTreeSet<String>,
    first_raise_line: Option<usize>,
    await_cancel_torn_fields: BTreeSet<String>,
    first_await_hazard_line: Option<usize>,
    /// Python 3.8+ `except <Narrow>:` cleanup bypassed by `asyncio.CancelledError` (`BaseException`)
    cancel_bypassed_cleanups: Vec<(usize, Vec<String>, String)>,
    /// True when this async method demonstrates `except BaseException:` / `CancelledError` rollback across `await`
    has_cancel_safe_except_rollback: bool,
    /// Narrow `except` rollback-and-reraise sites across `await` (for intra-class/file catch granularity mismatch)
    narrow_except_rollbacks: Vec<(usize, Vec<String>, String)>,
}

impl<'a> PyMethodCfg<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        known_fields: &'a BTreeMap<String, &'static str>,
        helper_clears: &'a BTreeMap<String, BTreeSet<String>>,
        field_class_types: &'a BTreeMap<String, BTreeSet<String>>,
        workspace_release_methods: &'a BTreeMap<String, BTreeSet<String>>,
        lines: &'a LineIndex,
        is_async: bool,
        cf_fp_filter: bool,
        file_models: &'a ActiveFileModels,
    ) -> Self {
        Self {
            known_fields,
            helper_clears,
            field_class_types,
            workspace_release_methods,
            lines,
            is_async,
            cf_fp_filter,
            file_models,
            reads: BTreeSet::new(),
            guards: BTreeSet::new(),
            populates: BTreeSet::new(),
            clears: BTreeSet::new(),
            whole_clears: BTreeSet::new(),
            bulk_clears: BTreeSet::new(),
            self_calls: BTreeSet::new(),
            super_calls: BTreeSet::new(),
            assigned_task_fields: BTreeSet::new(),
            local_aliases: BTreeMap::new(),
            removed_col_vars: BTreeMap::new(),
            effectful_removed_fields: BTreeSet::new(),
            await_points: 0,
            early_exits: 0,
            in_guard: false,
            in_except_rollback_handler: false,
            currently_mutated: BTreeSet::new(),
            mutated_before_await: BTreeSet::new(),
            early_raise_torn_fields: BTreeSet::new(),
            first_raise_line: None,
            await_cancel_torn_fields: BTreeSet::new(),
            first_await_hazard_line: None,
            cancel_bypassed_cleanups: Vec::new(),
            has_cancel_safe_except_rollback: false,
            narrow_except_rollbacks: Vec::new(),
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

    fn record_assign_target(
        &mut self,
        tgt: &Expr,
        val: &Expr,
        line: usize,
        in_cancel_safe_try: bool,
    ) {
        if self.cf_fp_filter {
            let lhs_elts = match tgt {
                Expr::Tuple(t) => Some(t.elts.as_slice()),
                Expr::List(l) => Some(l.elts.as_slice()),
                _ => None,
            };
            let rhs_elts = match val {
                Expr::Tuple(t) => Some(t.elts.as_slice()),
                Expr::List(l) => Some(l.elts.as_slice()),
                _ => None,
            };
            if let (Some(lhs), Some(rhs)) = (lhs_elts, rhs_elts)
                && lhs.len() == rhs.len()
            {
                for (l, r) in lhs.iter().zip(rhs.iter()) {
                    self.record_assign_target(l, r, line, in_cancel_safe_try);
                }
                return;
            }
        }
        let is_task_spawn = expr_spawns_py_task(val);
        if let Expr::Name(n) = tgt {
            if let Some(field) = extract_self_attr(val) {
                self.local_aliases.insert(n.id.as_str().to_string(), field);
            }
            if let Some(col) = extract_py_col_pop(val)
                && self.known_fields.get(&col) == Some(&"collection")
            {
                self.removed_col_vars.insert(n.id.as_str().to_string(), col);
            }
        }
        if let Some(field) = extract_self_attr(tgt) {
            if is_task_spawn {
                self.assigned_task_fields.insert(field.clone());
            }
            if expr_is_py_clear(val) {
                let is_bulk = matches!(
                    val,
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

    fn is_field_release_method(&self, field: &str, mname: &str) -> bool {
        if matches!(
            mname,
            "clear" | "cancel" | "close" | "aclose" | "terminate" | "kill" | "shutdown" | "dispose"
        ) || self.file_models.is_release_method(mname)
        {
            return true;
        }
        if !self.cf_fp_filter {
            return false;
        }
        if mname == "release" {
            return true;
        }
        self.field_class_types.get(field).is_some_and(|classes| {
            classes.iter().any(|cls| {
                self.workspace_release_methods
                    .get(cls)
                    .is_some_and(|methods| methods.contains(mname))
            })
        })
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
                let line = self.lines.line_of(a.range().start().to_usize());
                for tgt in &a.targets {
                    self.record_assign_target(tgt, &a.value, line, in_cancel_safe_try);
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
                let is_bare_reraise_in_rollback =
                    r.exc.is_none() && self.in_except_rollback_handler;
                if !in_try_finally && !is_bare_reraise_in_rollback && !self.currently_mutated.is_empty() {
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
        let mut any_handler_catches_cancelled = false;
        let mut cancel_safe_handler_does_rollback = false;
        let mut handler_teardown_targets: Vec<(usize, Vec<String>, String)> = Vec::new();
        let mut handler_reraise_rollbacks: Vec<(usize, Vec<String>, String)> = Vec::new();

        for h in handlers {
            let ExceptHandler::ExceptHandler(eh) = h;
            let exc_name = eh
                .type_
                .as_deref()
                .map(expr_type_summary)
                .unwrap_or_else(|| "BaseException".to_string());
            let mut sub = PyMethodCfg::new(
                self.known_fields,
                self.helper_clears,
                self.field_class_types,
                self.workspace_release_methods,
                self.lines,
                self.is_async,
                self.cf_fp_filter,
                self.file_models,
            );
            sub.analyze_stmts(&eh.body, true, true);
            // Include 1-hop helper clears (`self._release_acquired()` / `self._close_binding_queues()`)
            let mut effective_clears = sub.clears.clone();
            for callee in &sub.self_calls {
                if let Some(hc) = self.helper_clears.get(callee) {
                    effective_clears.extend(hc.iter().cloned());
                }
            }
            any_handler_clears.extend(effective_clears.iter().cloned());
            let mut teardown_res = collect_py_handler_teardown_resources(&eh.body);
            for f in &effective_clears {
                if !teardown_res.contains(f) {
                    teardown_res.push(f.clone());
                }
            }
            let reraise_targets = collect_py_handler_rollback_and_reraise_targets(&eh.body);
            if handler_catches_cancelled_error(eh) {
                any_handler_catches_cancelled = true;
                cancel_safe_handler_clears.extend(effective_clears.iter().cloned());
                if !teardown_res.is_empty() || !reraise_targets.is_empty() {
                    cancel_safe_handler_does_rollback = true;
                }
            } else {
                let eh_line = self.lines.line_of(eh.range().start().to_usize());
                if !teardown_res.is_empty() {
                    handler_teardown_targets.push((eh_line, teardown_res, exc_name.clone()));
                } else if !reraise_targets.is_empty() {
                    handler_reraise_rollbacks.push((eh_line, reraise_targets, exc_name));
                }
            }
        }

        let awaits_before_body = self.await_points;
        let has_catch_all = handlers.iter().any(|h| {
            let ExceptHandler::ExceptHandler(eh) = h;
            match eh.type_.as_deref() {
                None => true,
                Some(ty) => {
                    let s = expr_type_summary(ty);
                    s == "Exception" || s == "BaseException"
                }
            }
        });
        let mut catch_entry_mutated = self.currently_mutated.clone();
        let body_try_guard = in_try_finally || has_finally || has_catch_all;
        for s in body {
            let can_raise = py_stmt_can_raise(s);
            let is_self_assign = py_stmt_is_self_field_assign(s);
            if can_raise {
                catch_entry_mutated.extend(self.currently_mutated.iter().cloned());
            }
            self.analyze_stmt(s, body_try_guard, in_cancel_safe_try || has_finally);
            if can_raise && !is_self_assign && py_stmt_is_compound(s) {
                catch_entry_mutated.extend(self.currently_mutated.iter().cloned());
            }
        }
        let body_had_await = self.await_points > awaits_before_body;

        if self.is_async && body_had_await && cancel_safe_handler_does_rollback {
            self.has_cancel_safe_except_rollback = true;
        }

        // Dedicated Python 3.8+ `CancelledError` bypass detector:
        // `async def` `try:` with `await` + resource teardown inside narrow `except`
        // without `finally:` or `except BaseException:` / `CancelledError`.
        if self.is_async
            && body_had_await
            && !has_finally
            && !in_cancel_safe_try
            && !any_handler_catches_cancelled
        {
            if let Some((eh_line, resources, exc_name)) = handler_teardown_targets.first() {
                self.cancel_bypassed_cleanups
                    .push((*eh_line, resources.clone(), exc_name.clone()));
            }
            for (eh_line, targets, exc_name) in handler_reraise_rollbacks {
                self.narrow_except_rollbacks
                    .push((eh_line, targets, exc_name));
            }
        }

        // Rollback in any `except` clears `currently_mutated` for regular raises,
        // while ONLY `BaseException`/`CancelledError` or `finally:` clears `mutated_before_await`!
        let after_body_mutated = self.currently_mutated.clone();
        for f in &cancel_safe_handler_clears {
            self.mutated_before_await.remove(f);
        }

        for h in handlers {
            let ExceptHandler::ExceptHandler(eh) = h;
            // Inside each `except` handler, start from `catch_entry_mutated` (state live at
            // potentially-raising points inside `try`, excluding non-raising tail assignments).
            self.currently_mutated = catch_entry_mutated.clone();
            let prev_in_except = self.in_except_rollback_handler;
            let mut sub = PyMethodCfg::new(
                self.known_fields,
                self.helper_clears,
                self.field_class_types,
                self.workspace_release_methods,
                self.lines,
                self.is_async,
                self.cf_fp_filter,
                self.file_models,
            );
            sub.analyze_stmts(&eh.body, true, true);
            let mut eh_clears = sub.clears.clone();
            for callee in &sub.self_calls {
                if let Some(hc) = self.helper_clears.get(callee) {
                    eh_clears.extend(hc.iter().cloned());
                }
            }
            // Only mark as rollback handler if every currently mutated field is actually rolled back
            // inside this handler (via direct clear or 1-hop helper clear).
            self.in_except_rollback_handler = !catch_entry_mutated.is_empty()
                && catch_entry_mutated.iter().all(|f| eh_clears.contains(f));
            self.analyze_stmts(
                &eh.body,
                in_try_finally || has_finally,
                in_cancel_safe_try || has_finally,
            );
            self.in_except_rollback_handler = prev_in_except;
        }

        // Restore normal-path mutated set for `orelse` (with handler-rolled-back fields still pruned for regular raises)
        self.currently_mutated = after_body_mutated;
        for f in &any_handler_clears {
            self.currently_mutated.remove(f);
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
                        if let Some(hc) = self.helper_clears.get(mname) {
                            for f in hc {
                                self.currently_mutated.remove(f);
                            }
                        }
                    } else if is_py_super_call(&attr.value) {
                        self.super_calls.insert(mname.to_string());
                        if let Some(hc) = self.helper_clears.get(mname) {
                            for f in hc {
                                self.currently_mutated.remove(f);
                            }
                        }
                    } else if let Expr::Name(n) = &*attr.value {
                        if let Some(col) = self.removed_col_vars.get(n.id.as_str()).cloned()
                            && (matches!(
                                mname,
                                "close"
                                    | "aclose"
                                    | "cancel"
                                    | "terminate"
                                    | "kill"
                                    | "shutdown"
                                    | "dispose"
                            ) || (self.cf_fp_filter && mname == "release")
                                || self.file_models.is_release_method(mname))
                        {
                            self.effectful_removed_fields.insert(col);
                        }
                        if self.file_models.is_static_release_call(n.id.as_str(), mname)
                            && let Some(arg0) = call.args.first()
                            && let Some(field) = extract_self_attr(arg0)
                        {
                            self.record_clear(&field, line, in_cancel_safe_try, true, true);
                        }
                        if self.cf_fp_filter
                            && let Some(alias_field) = self.local_aliases.get(n.id.as_str()).cloned()
                            && self.is_field_release_method(&alias_field, mname)
                        {
                            self.record_clear(&alias_field, line, in_cancel_safe_try, true, true);
                        }
                    }
                    if let Some(field) = extract_self_attr(&attr.value) {
                        for arg in &call.args {
                            self.analyze_expr(arg, in_cancel_safe_try);
                        }
                        if matches!(
                            mname,
                            "add"
                                | "append"
                                | "appendleft"
                                | "extend"
                                | "insert"
                                | "put"
                                | "put_nowait"
                                | "setdefault"
                                | "update"
                                | "enter_context"
                                | "enter_async_context"
                                | "push"
                                | "push_async_callback"
                                | "callback"
                        ) || self.file_models.is_populate_method(mname)
                        {
                            self.record_populate(&field);
                            return;
                        }
                        if mname == "pop_all" || self.is_field_release_method(&field, mname) {
                            self.record_clear(&field, line, in_cancel_safe_try, true, true);
                            return;
                        }
                        if matches!(mname, "pop" | "popleft" | "popitem" | "remove" | "discard") {
                            self.record_clear(&field, line, in_cancel_safe_try, false, false);
                            return;
                        }
                        self.record_read(&field);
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

fn extract_py_col_pop(expr: &Expr) -> Option<String> {
    if let Expr::Call(call) = expr
        && let Expr::Attribute(attr) = &*call.func
        && matches!(attr.attr.as_str(), "pop" | "popleft" | "popitem")
    {
        return extract_self_attr(&attr.value);
    }
    None
}

fn collect_py_handler_teardown_resources(stmts: &[Stmt]) -> Vec<String> {
    fn walk_expr(expr: &Expr, out: &mut BTreeSet<String>) {
        match expr {
            Expr::Await(aw) => walk_expr(&aw.value, out),
            Expr::Call(call) => {
                if let Expr::Attribute(attr) = &*call.func
                    && matches!(
                        attr.attr.as_str(),
                        "aclose"
                            | "close"
                            | "cancel"
                            | "terminate"
                            | "kill"
                            | "shutdown"
                            | "release"
                            | "dispose"
                    )
                {
                    let target = expr_type_summary(&attr.value);
                    if !target.is_empty() && target != "unknown" {
                        out.insert(target);
                    }
                }
                walk_expr(&call.func, out);
                for arg in &call.args {
                    walk_expr(arg, out);
                }
            }
            _ => {}
        }
    }
    fn walk_stmts(stmts: &[Stmt], out: &mut BTreeSet<String>) {
        for stmt in stmts {
            match stmt {
                Stmt::Expr(es) => walk_expr(&es.value, out),
                Stmt::Assign(a) => walk_expr(&a.value, out),
                Stmt::If(ifs) => {
                    walk_stmts(&ifs.body, out);
                    walk_stmts(&ifs.orelse, out);
                }
                Stmt::With(w) => walk_stmts(&w.body, out),
                Stmt::AsyncWith(w) => walk_stmts(&w.body, out),
                Stmt::Try(t) => {
                    walk_stmts(&t.body, out);
                    walk_stmts(&t.finalbody, out);
                }
                _ => {}
            }
        }
    }
    let mut out = BTreeSet::new();
    walk_stmts(stmts, &mut out);
    out.into_iter().collect()
}

fn is_py_super_call(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Call(c) if matches!(&*c.func, Expr::Name(n) if n.id.as_str() == "super")
    )
}

/// Detect whether any `async def` anywhere in a Python module already uses a cancel-safe
/// `except BaseException:` / `CancelledError` / `trio.Cancelled` / `get_cancelled_exc_class()`
/// rollback across an `await` (zero user-identifier wordlists).
fn py_stmts_have_cancel_safe_except_rollback(stmts: &[Stmt]) -> bool {
    fn body_has_await(stmts: &[Stmt]) -> bool {
        fn expr_has_await(expr: &Expr) -> bool {
            match expr {
                Expr::Await(_) => true,
                Expr::Call(c) => {
                    expr_has_await(&c.func)
                        || c.args.iter().any(expr_has_await)
                        || c.keywords.iter().any(|k| expr_has_await(&k.value))
                }
                Expr::BinOp(b) => expr_has_await(&b.left) || expr_has_await(&b.right),
                Expr::BoolOp(b) => b.values.iter().any(expr_has_await),
                Expr::UnaryOp(u) => expr_has_await(&u.operand),
                Expr::Compare(c) => {
                    expr_has_await(&c.left) || c.comparators.iter().any(expr_has_await)
                }
                Expr::IfExp(i) => {
                    expr_has_await(&i.test) || expr_has_await(&i.body) || expr_has_await(&i.orelse)
                }
                Expr::Tuple(t) => t.elts.iter().any(expr_has_await),
                Expr::List(l) => l.elts.iter().any(expr_has_await),
                Expr::Attribute(a) => expr_has_await(&a.value),
                Expr::Subscript(s) => expr_has_await(&s.value) || expr_has_await(&s.slice),
                _ => false,
            }
        }
        stmts.iter().any(|s| match s {
            Stmt::Expr(e) => expr_has_await(&e.value),
            Stmt::Assign(a) => expr_has_await(&a.value),
            Stmt::AnnAssign(a) => a.value.as_deref().is_some_and(expr_has_await),
            Stmt::Return(r) => r.value.as_deref().is_some_and(expr_has_await),
            Stmt::If(ifs) => {
                expr_has_await(&ifs.test)
                    || body_has_await(&ifs.body)
                    || body_has_await(&ifs.orelse)
            }
            Stmt::For(f) => body_has_await(&f.body),
            Stmt::AsyncFor(_) => true,
            Stmt::While(w) => expr_has_await(&w.test) || body_has_await(&w.body),
            Stmt::With(w) => body_has_await(&w.body),
            Stmt::AsyncWith(_) => true,
            Stmt::Try(t) => {
                body_has_await(&t.body)
                    || body_has_await(&t.orelse)
                    || body_has_await(&t.finalbody)
            }
            Stmt::TryStar(t) => {
                body_has_await(&t.body)
                    || body_has_await(&t.orelse)
                    || body_has_await(&t.finalbody)
            }
            _ => false,
        })
    }

    fn walk_async_body(stmts: &[Stmt]) -> bool {
        for stmt in stmts {
            match stmt {
                Stmt::Try(t) => {
                    if body_has_await(&t.body) {
                        for h in &t.handlers {
                            let ExceptHandler::ExceptHandler(eh) = h;
                            if handler_catches_cancelled_error(eh)
                                && (!collect_py_handler_teardown_resources(&eh.body).is_empty()
                                    || !collect_py_handler_rollback_and_reraise_targets(&eh.body)
                                        .is_empty())
                            {
                                return true;
                            }
                        }
                    }
                    if walk_async_body(&t.body)
                        || walk_async_body(&t.orelse)
                        || walk_async_body(&t.finalbody)
                    {
                        return true;
                    }
                }
                Stmt::TryStar(t) => {
                    if body_has_await(&t.body) {
                        for h in &t.handlers {
                            let ExceptHandler::ExceptHandler(eh) = h;
                            if handler_catches_cancelled_error(eh)
                                && (!collect_py_handler_teardown_resources(&eh.body).is_empty()
                                    || !collect_py_handler_rollback_and_reraise_targets(&eh.body)
                                        .is_empty())
                            {
                                return true;
                            }
                        }
                    }
                    if walk_async_body(&t.body)
                        || walk_async_body(&t.orelse)
                        || walk_async_body(&t.finalbody)
                    {
                        return true;
                    }
                }
                Stmt::If(ifs) => {
                    if walk_async_body(&ifs.body) || walk_async_body(&ifs.orelse) {
                        return true;
                    }
                }
                Stmt::With(w) => {
                    if walk_async_body(&w.body) {
                        return true;
                    }
                }
                Stmt::AsyncWith(w) => {
                    if walk_async_body(&w.body) {
                        return true;
                    }
                }
                Stmt::For(f) => {
                    if walk_async_body(&f.body) {
                        return true;
                    }
                }
                Stmt::AsyncFor(f) => {
                    if walk_async_body(&f.body) {
                        return true;
                    }
                }
                Stmt::While(w) if walk_async_body(&w.body) => return true,
                _ => {}
            }
        }
        false
    }

    for stmt in stmts {
        match stmt {
            Stmt::AsyncFunctionDef(f) if walk_async_body(&f.body) => return true,
            Stmt::ClassDef(cls) if py_stmts_have_cancel_safe_except_rollback(&cls.body) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// Detect structural rollback-and-reraise inside a Python `except` handler:
/// mutates `self.<field>` or invokes `self.<attr>.<method>(...)` / `self.<method>(...)` AND ends with
/// a bare `raise` (zero user-identifier wordlists).
fn collect_py_handler_rollback_and_reraise_targets(stmts: &[Stmt]) -> Vec<String> {
    let has_bare_reraise = stmts
        .iter()
        .any(|s| matches!(s, Stmt::Raise(r) if r.exc.is_none()));
    if !has_bare_reraise {
        return Vec::new();
    }
    let mut targets = BTreeSet::new();
    fn walk_stmts(stmts: &[Stmt], out: &mut BTreeSet<String>) {
        for stmt in stmts {
            match stmt {
                Stmt::Assign(a) => {
                    for tgt in &a.targets {
                        if let Some(f) = extract_self_attr(tgt) {
                            out.insert(f);
                        }
                    }
                }
                Stmt::AnnAssign(a) => {
                    if let Some(f) = extract_self_attr(&a.target) {
                        out.insert(f);
                    }
                }
                Stmt::Expr(es) => {
                    let inner = match &*es.value {
                        Expr::Await(aw) => &*aw.value,
                        other => other,
                    };
                    if let Expr::Call(call) = inner
                        && let Expr::Attribute(attr) = &*call.func
                    {
                        if let Some(sub_field) = extract_self_attr(&attr.value) {
                            out.insert(format!("self.{sub_field}.{}()", attr.attr.as_str()));
                        } else if matches!(&*attr.value, Expr::Name(n) if n.id.as_str() == "self") {
                            out.insert(format!("self.{}()", attr.attr.as_str()));
                        }
                    }
                }
                Stmt::If(ifs) => {
                    walk_stmts(&ifs.body, out);
                    walk_stmts(&ifs.orelse, out);
                }
                Stmt::With(w) => walk_stmts(&w.body, out),
                Stmt::AsyncWith(w) => walk_stmts(&w.body, out),
                _ => {}
            }
        }
    }
    walk_stmts(stmts, &mut targets);
    targets.into_iter().collect()
}

// ---------------------------------------------------------------------------
// Pass E: Python Synchronous Re-entrant State Tear Before Resource Arming
// (`sync_reentrant_arm_after_stop`) — 100% zero-wordlist & alpha-invariant
// ---------------------------------------------------------------------------

#[derive(Default)]
struct PyMethodReentrantInfo {
    direct_self_calls: BTreeSet<String>,
    conditional_self_calls: BTreeSet<String>,
    prop_calls: BTreeSet<String>,
    direct_resource_clears: BTreeSet<String>,
}

fn detect_py_sync_reentrant_arm_after_stop(
    file: &str,
    class_name: &str,
    lines: &LineIndex,
    cls: &ast::StmtClassDef,
    known_fields: &BTreeMap<String, &'static str>,
    report: &mut AstScanReport,
) {
    let mut wired_callbacks: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut method_infos: BTreeMap<String, PyMethodReentrantInfo> = BTreeMap::new();

    for stmt in &cls.body {
        let (mname, body) = match stmt {
            Stmt::FunctionDef(f) => (f.name.as_str().to_string(), &f.body),
            Stmt::AsyncFunctionDef(f) => (f.name.as_str().to_string(), &f.body),
            _ => continue,
        };
        collect_py_wired_callbacks_stmts(body, &mut wired_callbacks);
        if matches!(mname.as_str(), "__init__" | "__post_init__") {
            continue;
        }
        let mut info = PyMethodReentrantInfo::default();
        collect_py_reentrant_info_stmts(body, false, known_fields, &mut info);
        method_infos.insert(mname, info);
    }

    let mut reentrant_method_clears: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (mname, start_info) in &method_infos {
        let mut reachable = BTreeSet::new();
        let mut visited: BTreeSet<(String, bool)> = BTreeSet::new();
        let mut queue: std::collections::VecDeque<(String, bool)> = std::collections::VecDeque::new();
        queue.push_back((mname.clone(), false));
        visited.insert((mname.clone(), false));

        while let Some((cur, crossed)) = queue.pop_front() {
            let Some(info) = method_infos.get(&cur) else {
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
            for prop in &info.prop_calls {
                if let Some(cbs) = wired_callbacks.get(prop) {
                    for cb in cbs {
                        if visited.insert((cb.clone(), true)) {
                            queue.push_back((cb.clone(), true));
                        }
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

    let mut reentrant_prop_clears: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (prop, cbs) in &wired_callbacks {
        let mut reachable = BTreeSet::new();
        let mut visited = BTreeSet::new();
        let mut queue = std::collections::VecDeque::new();
        for cb in cbs {
            if visited.insert(cb.clone()) {
                queue.push_back(cb.clone());
            }
        }
        while let Some(cur) = queue.pop_front() {
            let Some(info) = method_infos.get(&cur) else {
                continue;
            };
            reachable.extend(info.direct_resource_clears.iter().cloned());
            for callee in &info.direct_self_calls {
                if visited.insert(callee.clone()) {
                    queue.push_back(callee.clone());
                }
            }
            for callee in &info.conditional_self_calls {
                if visited.insert(callee.clone()) {
                    queue.push_back(callee.clone());
                }
            }
        }
        if !reachable.is_empty() {
            reentrant_prop_clears.insert(prop.clone(), reachable);
        }
    }

    if reentrant_method_clears.is_empty() && reentrant_prop_clears.is_empty() {
        return;
    }

    for stmt in &cls.body {
        let (mname, body) = match stmt {
            Stmt::FunctionDef(f) => (f.name.as_str().to_string(), &f.body),
            Stmt::AsyncFunctionDef(f) => (f.name.as_str().to_string(), &f.body),
            _ => continue,
        };
        if matches!(mname.as_str(), "__init__" | "__post_init__") {
            continue;
        }
        let mut emitted: BTreeSet<(usize, String)> = BTreeSet::new();
        scan_py_block_reentrant_arm(
            body,
            file,
            class_name,
            &mname,
            lines,
            &reentrant_method_clears,
            &reentrant_prop_clears,
            &mut emitted,
            report,
        );
    }
}

fn collect_py_wired_callbacks_stmts(
    stmts: &[Stmt],
    wired: &mut BTreeMap<String, BTreeSet<String>>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Assign(a) => {
                for tgt in &a.targets {
                    if let Some(prop) = extract_self_attr(tgt) {
                        let mut cbs = BTreeSet::new();
                        collect_py_cb_refs_in_expr(&a.value, &mut cbs);
                        if !cbs.is_empty() {
                            wired.entry(prop).or_default().extend(cbs);
                        }
                    }
                }
            }
            Stmt::AnnAssign(a) => {
                if let Some(val) = &a.value
                    && let Some(prop) = extract_self_attr(&a.target)
                {
                    let mut cbs = BTreeSet::new();
                    collect_py_cb_refs_in_expr(val, &mut cbs);
                    if !cbs.is_empty() {
                        wired.entry(prop).or_default().extend(cbs);
                    }
                }
            }
            Stmt::Expr(es) => {
                if let Expr::Call(call) = &*es.value
                    && let Expr::Attribute(attr) = &*call.func
                    && let Some(prop) = extract_self_attr(&attr.value)
                {
                    let mut cbs = BTreeSet::new();
                    for arg in &call.args {
                        collect_py_cb_refs_in_expr(arg, &mut cbs);
                    }
                    for kw in &call.keywords {
                        collect_py_cb_refs_in_expr(&kw.value, &mut cbs);
                    }
                    if !cbs.is_empty() {
                        wired.entry(prop).or_default().extend(cbs);
                    }
                }
            }
            Stmt::If(ifs) => {
                collect_py_wired_callbacks_stmts(&ifs.body, wired);
                collect_py_wired_callbacks_stmts(&ifs.orelse, wired);
            }
            _ => {}
        }
    }
}

fn collect_py_cb_refs_in_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Lambda(lam) => collect_py_lambda_self_calls(&lam.body, out),
        Expr::Call(call) => {
            for arg in &call.args {
                if let Some(m) = extract_self_attr(arg) {
                    out.insert(m);
                } else {
                    collect_py_cb_refs_in_expr(arg, out);
                }
            }
            for kw in &call.keywords {
                if let Some(m) = extract_self_attr(&kw.value) {
                    out.insert(m);
                } else {
                    collect_py_cb_refs_in_expr(&kw.value, out);
                }
            }
        }
        Expr::Dict(d) => {
            for v in &d.values {
                if let Some(m) = extract_self_attr(v) {
                    out.insert(m);
                } else {
                    collect_py_cb_refs_in_expr(v, out);
                }
            }
        }
        _ => {}
    }
}

fn collect_py_lambda_self_calls(expr: &Expr, out: &mut BTreeSet<String>) {
    if let Expr::Call(call) = expr {
        if let Expr::Attribute(attr) = &*call.func
            && matches!(&*attr.value, Expr::Name(n) if n.id.as_str() == "self")
        {
            out.insert(attr.attr.as_str().to_string());
        }
        for arg in &call.args {
            collect_py_lambda_self_calls(arg, out);
        }
    }
}

fn collect_py_reentrant_info_stmts(
    stmts: &[Stmt],
    in_cond: bool,
    known_fields: &BTreeMap<String, &'static str>,
    info: &mut PyMethodReentrantInfo,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Assign(a) => {
                for tgt in &a.targets {
                    if let Some(f) = extract_self_attr(tgt)
                        && expr_is_py_clear(&a.value)
                        && known_fields
                            .get(&f)
                            .is_some_and(|k| matches!(*k, "handle" | "collection" | "option"))
                    {
                        info.direct_resource_clears.insert(f);
                    }
                }
                collect_py_reentrant_info_expr(&a.value, in_cond, info);
            }
            Stmt::AnnAssign(a) => {
                if let Some(val) = &a.value {
                    if let Some(f) = extract_self_attr(&a.target)
                        && expr_is_py_clear(val)
                        && known_fields
                            .get(&f)
                            .is_some_and(|k| matches!(*k, "handle" | "collection" | "option"))
                    {
                        info.direct_resource_clears.insert(f);
                    }
                    collect_py_reentrant_info_expr(val, in_cond, info);
                }
            }
            Stmt::Expr(es) => collect_py_reentrant_info_expr(&es.value, in_cond, info),
            Stmt::Return(r) => {
                if let Some(v) = &r.value {
                    collect_py_reentrant_info_expr(v, in_cond, info);
                }
            }
            Stmt::If(ifs) => {
                collect_py_reentrant_info_stmts(&ifs.body, true, known_fields, info);
                collect_py_reentrant_info_stmts(&ifs.orelse, true, known_fields, info);
            }
            Stmt::Match(m) => {
                for c in &m.cases {
                    collect_py_reentrant_info_stmts(&c.body, true, known_fields, info);
                }
            }
            Stmt::Try(t) => {
                collect_py_reentrant_info_stmts(&t.body, in_cond, known_fields, info);
                for h in &t.handlers {
                    let ExceptHandler::ExceptHandler(eh) = h;
                    collect_py_reentrant_info_stmts(&eh.body, true, known_fields, info);
                }
                collect_py_reentrant_info_stmts(&t.finalbody, in_cond, known_fields, info);
            }
            _ => {}
        }
    }
}

fn collect_py_reentrant_info_expr(
    expr: &Expr,
    in_cond: bool,
    info: &mut PyMethodReentrantInfo,
) {
    match expr {
        Expr::Await(aw) => collect_py_reentrant_info_expr(&aw.value, in_cond, info),
        Expr::Call(call) => {
            if let Expr::Attribute(attr) = &*call.func {
                let mname = attr.attr.as_str();
                if matches!(&*attr.value, Expr::Name(n) if n.id.as_str() == "self") {
                    if in_cond {
                        info.conditional_self_calls.insert(mname.to_string());
                    } else {
                        info.direct_self_calls.insert(mname.to_string());
                    }
                } else if let Some(prop) = extract_self_attr(&attr.value) {
                    if matches!(
                        mname,
                        "clear" | "cancel" | "close" | "aclose" | "terminate" | "kill" | "shutdown"
                    ) {
                        info.direct_resource_clears.insert(prop.clone());
                    }
                    info.prop_calls.insert(prop);
                }
            }
            for arg in &call.args {
                collect_py_reentrant_info_expr(arg, in_cond, info);
            }
        }
        _ => {}
    }
}

fn is_py_resource_arm_expr(expr: &Expr) -> bool {
    let Expr::Call(call) = expr else {
        return false;
    };
    let callee = expr_type_summary(&call.func);
    callee.ends_with("create_task")
        || callee.ends_with("ensure_future")
        || callee.ends_with("call_later")
        || callee.ends_with("call_at")
        || callee.ends_with("call_soon")
        || callee.ends_with("Timer")
}

#[allow(clippy::too_many_arguments)]
fn scan_py_block_reentrant_arm(
    stmts: &[Stmt],
    file: &str,
    class_name: &str,
    method_name: &str,
    lines: &LineIndex,
    reentrant_method_clears: &BTreeMap<String, BTreeSet<String>>,
    reentrant_prop_clears: &BTreeMap<String, BTreeSet<String>>,
    emitted: &mut BTreeSet<(usize, String)>,
    report: &mut AstScanReport,
) {
    let mut pending_clears: BTreeMap<String, String> = BTreeMap::new();
    for stmt in stmts {
        match stmt {
            Stmt::If(ifs) => {
                pending_clears.clear();
                scan_py_block_reentrant_arm(
                    &ifs.body,
                    file,
                    class_name,
                    method_name,
                    lines,
                    reentrant_method_clears,
                    reentrant_prop_clears,
                    emitted,
                    report,
                );
                scan_py_block_reentrant_arm(
                    &ifs.orelse,
                    file,
                    class_name,
                    method_name,
                    lines,
                    reentrant_method_clears,
                    reentrant_prop_clears,
                    emitted,
                    report,
                );
                continue;
            }
            Stmt::Match(m) => {
                pending_clears.clear();
                for c in &m.cases {
                    scan_py_block_reentrant_arm(
                        &c.body,
                        file,
                        class_name,
                        method_name,
                        lines,
                        reentrant_method_clears,
                        reentrant_prop_clears,
                        emitted,
                        report,
                    );
                }
                continue;
            }
            Stmt::Try(t) => {
                scan_py_block_reentrant_arm(
                    &t.body,
                    file,
                    class_name,
                    method_name,
                    lines,
                    reentrant_method_clears,
                    reentrant_prop_clears,
                    emitted,
                    report,
                );
                continue;
            }
            _ => {}
        }

        // Check resource/task/timer arming assignment: `self.F = asyncio.create_task(...)` / `loop.call_later(...)`
        let armed_opt = match stmt {
            Stmt::Assign(a) if is_py_resource_arm_expr(&a.value) => a
                .targets
                .iter()
                .find_map(extract_self_attr)
                .map(|f| (f, lines.line_of(a.range().start().to_usize()))),
            Stmt::AnnAssign(a)
                if a.value.as_deref().is_some_and(is_py_resource_arm_expr) =>
            {
                extract_self_attr(&a.target)
                    .map(|f| (f, lines.line_of(a.range().start().to_usize())))
            }
            _ => None,
        };
        if let Some((armed_field, line)) = armed_opt {
            if let Some(trigger) = pending_clears.remove(&armed_field)
                && emitted.insert((line, armed_field.clone()))
            {
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::AsymmetricCleanup,
                    patterns: vec!["sync_reentrant_arm_after_stop".to_string()],
                    language: Language::Python,
                    file: file.to_string(),
                    line,
                    type_name: class_name.to_string(),
                    method_name: Some(method_name.to_string()),
                    caller_scope: None,
                    fields: vec![armed_field.clone()],
                    summary: format!(
                        "`{class_name}.{method_name}()` invokes `{trigger}` (which can synchronously trigger teardown of `{armed_field}`) and then unconditionally arms `{armed_field}` without re-checking state — leaked task/timer if teardown ran synchronously"
                    ),
                    fix_hint: "Arm the task/timer before invoking the re-entrant helper, or re-check the active lifecycle state guard immediately before assigning it.".to_string(),
                });
            }
            continue;
        }

        // Record re-entrant helper / callback-prop call triggers
        let expr_opt = match stmt {
            Stmt::Expr(es) => Some(&*es.value),
            Stmt::Assign(a) => Some(&*a.value),
            Stmt::AnnAssign(a) => a.value.as_deref(),
            _ => None,
        };
        if let Some(expr) = expr_opt {
            let inner = match expr {
                Expr::Await(aw) => &*aw.value,
                other => other,
            };
            if let Expr::Call(call) = inner
                && let Expr::Attribute(attr) = &*call.func
            {
                let mname = attr.attr.as_str();
                if matches!(&*attr.value, Expr::Name(n) if n.id.as_str() == "self") {
                    if let Some(clears) = reentrant_method_clears.get(mname) {
                        for f in clears {
                            pending_clears
                                .entry(f.clone())
                                .or_insert_with(|| format!("self.{mname}()"));
                        }
                    }
                } else if let Some(prop) = extract_self_attr(&attr.value)
                    && let Some(clears) = reentrant_prop_clears.get(&prop)
                {
                    for f in clears {
                        pending_clears
                            .entry(f.clone())
                            .or_insert_with(|| format!("self.{prop}.{mname}()"));
                    }
                }
            }
        }
    }
}
