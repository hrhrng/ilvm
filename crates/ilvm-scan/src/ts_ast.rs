use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, Class, ClassElement, Declaration,
    ExportDefaultDeclarationKind, Expression, ImportDeclarationSpecifier, MethodDefinitionKind,
    ObjectPropertyKind, PropertyKey, Statement, TSType,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};

use crate::lib_model::{ActiveFileModels, LibraryModelRegistry};
use crate::model::{
    AstFinding, AstScanReport, AstStateField, FindingKind, HelperClearsMap, Language,
    MethodFieldSummary, ScanOptions, Severity, TypeStateMatrix, is_audit_teardown_name,
};
use crate::ts_closure::{
    NonThrowingWorkspaceAcc, WorkspaceNonThrowingAsync, collect_result_discriminated_vars,
    collect_ts_enums_from_program, collect_ts_non_throwing_signals, collect_unrefd_timer_vars,
    expr_is_non_throwing_await_ts, is_direct_set_timeout_expr,
    is_persistent_or_deferred_timer_call, is_sync_throwing_browser_ctor,
    is_unrefd_set_timeout_call, parse_inline_string_union_from_str, resolve_ts_enum_type_name,
    scan_ts_closure_units,
};
use crate::ts_pure_fsm::scan_ts_pure_fsms;
use crate::workspace::{
    MethodClearSummary, lookup_ts_stem, resolve_ts_relative_import, ts_file_stem,
};

type TsClassKey = (usize, String);
type TsFieldMap = BTreeMap<String, (String, &'static str)>;

/// Pure, zero-I/O single-file TypeScript / JavaScript AST + CFG + data-flow analyzer (`oxc_parser`).
pub fn scan_ts_file(file: &str, src: &str, report: &mut AstScanReport) {
    scan_ts_workspace(&[(file, src)], ScanOptions::default(), report);
}

/// Pure, zero-I/O workspace-level multi-file TypeScript / JavaScript AST + CFG + data-flow analyzer.
/// Pass 1 collects class field definitions, relative ES `import` bindings, and `extends` edges across
/// all files so subclasses inherit parent state fields and `super.<method>()` / inherited helper
/// teardown summaries across files without invoking `tsc`.
pub fn scan_ts_workspace(files: &[(&str, &str)], options: ScanOptions, report: &mut AstScanReport) {
    scan_ts_workspace_with_models(files, options, &LibraryModelRegistry::empty(), report);
}

pub fn scan_ts_workspace_with_models(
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
        stem_to_file.insert(ts_file_stem(file), idx);
    }

    // Pass 1: Lightweight AST index of class fields, workspace enums, relative imports, and raw `extends` edges
    let mut class_own_fields: BTreeMap<TsClassKey, TsFieldMap> = BTreeMap::new();
    let mut class_raw_prop_types: BTreeMap<TsClassKey, BTreeMap<String, String>> = BTreeMap::new();
    let mut workspace_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut non_throwing_acc = NonThrowingWorkspaceAcc::default();
    let mut classes_by_name: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut default_export_class: BTreeMap<usize, String> = BTreeMap::new();
    let mut file_imports: Vec<BTreeMap<String, (usize, String)>> = vec![BTreeMap::new(); files.len()];
    let mut raw_supers: BTreeMap<TsClassKey, String> = BTreeMap::new();
    let mut parse_failed: Vec<bool> = vec![false; files.len()];
    let mut file_models: Vec<ActiveFileModels> = Vec::with_capacity(files.len());

    for (file_idx, &(file, src)) in files.iter().enumerate() {
        report.files_scanned += 1;
        report.ts_files += 1;
        file_models.push(models.active_for_file(Language::TypeScript, src));

        let allocator = Allocator::default();
        let source_type =
            SourceType::from_path(Path::new(file)).unwrap_or_else(|_| SourceType::ts());
        let ret = Parser::new(&allocator, src, source_type).parse();

        if !ret.diagnostics.is_empty() && ret.program.body.is_empty() {
            report.parse_errors.push(format!(
                "{file}: oxc_parser failed with {} diagnostic(s)",
                ret.diagnostics.len()
            ));
            parse_failed[file_idx] = true;
            continue;
        }

        for (ename, vars) in collect_ts_enums_from_program(&ret.program.body) {
            workspace_enums.entry(ename).or_insert(vars);
        }
        collect_ts_non_throwing_signals(&ret.program.body, &mut non_throwing_acc);

        // Collect relative ES import bindings (`import { Base } from './base.js'`)
        for stmt in &ret.program.body {
            if let Statement::ImportDeclaration(imp) = stmt
                && let Some(spec_str) = imp.source.value.as_str()
                && let Some(resolved_stem) = resolve_ts_relative_import(file, spec_str)
                && let Some(target_idx) = lookup_ts_stem(&stem_to_file, &resolved_stem)
                && let Some(specs) = &imp.specifiers
            {
                for spec in specs {
                    match spec {
                        ImportDeclarationSpecifier::ImportSpecifier(s) => {
                            file_imports[file_idx].insert(
                                s.local.name.as_str().to_string(),
                                (target_idx, s.imported.name().as_str().to_string()),
                            );
                        }
                        ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                            file_imports[file_idx].insert(
                                s.local.name.as_str().to_string(),
                                (target_idx, "default".to_string()),
                            );
                        }
                        ImportDeclarationSpecifier::ImportNamespaceSpecifier(_) => {}
                    }
                }
            }
            if let Statement::ExportDefaultDeclaration(exp) = stmt
                && let ExportDefaultDeclarationKind::ClassDeclaration(c) = &exp.declaration
                && let Some(id) = &c.id
            {
                default_export_class.insert(file_idx, id.name.as_str().to_string());
            }
        }

        let mut classes: Vec<&Class<'_>> = Vec::new();
        collect_classes(&ret.program.body, &mut classes);
        for class in classes {
            let Some(id) = &class.id else {
                continue;
            };
            let cname = id.name.as_str().to_string();
            let ckey = (file_idx, cname.clone());
            if let Some(sup_name) = extract_ts_super_name(class) {
                raw_supers.insert(ckey.clone(), sup_name);
            }
            classes_by_name.entry(cname).or_default().push(file_idx);
            let (own_f, raw_props) = collect_ts_class_fields_with_raw(
                src,
                class,
                options.heuristic_audit,
                options.v06_frontend_lifecycle_enabled(),
                &file_models[file_idx],
            );
            class_own_fields.insert(ckey.clone(), own_f);
            class_raw_prop_types.insert(ckey, raw_props);
        }
    }

    // Promote any class field whose type resolves to a workspace TS enum / const-object enum
    if !workspace_enums.is_empty() {
        for (ckey, raw_props) in &class_raw_prop_types {
            let Some(fmap) = class_own_fields.get_mut(ckey) else {
                continue;
            };
            for (pname, ty_str) in raw_props {
                if !fmap.contains_key(pname)
                    && resolve_ts_enum_type_name(ty_str, &workspace_enums).is_some()
                {
                    fmap.insert(pname.clone(), (ty_str.clone(), "enum"));
                }
            }
        }
    }

    // Resolve cross-file superclass edges: same file -> explicit import -> globally unique class
    let mut super_key_map: BTreeMap<TsClassKey, TsClassKey> = BTreeMap::new();
    let mut needed_ancestor_files: BTreeSet<usize> = BTreeSet::new();
    for (ckey, raw_sup) in &raw_supers {
        let (file_idx, _) = ckey;
        let resolved_parent = if class_own_fields.contains_key(&(*file_idx, raw_sup.clone())) {
            Some((*file_idx, raw_sup.clone()))
        } else if let Some((target_idx, exported)) = file_imports[*file_idx].get(raw_sup) {
            if exported == "default" {
                default_export_class
                    .get(target_idx)
                    .map(|dc| (*target_idx, dc.clone()))
            } else if class_own_fields.contains_key(&(*target_idx, exported.clone())) {
                Some((*target_idx, exported.clone()))
            } else {
                None
            }
        } else if let Some(cands) = classes_by_name.get(raw_sup)
            && cands.len() == 1
        {
            Some((cands[0], raw_sup.clone()))
        } else {
            None
        };

        if let Some(parent_key) = resolved_parent
            && parent_key != *ckey
        {
            if parent_key.0 != *file_idx {
                report.workspace_links.cross_file_superclasses += 1;
            }
            needed_ancestor_files.insert(parent_key.0);
            super_key_map.insert(ckey.clone(), parent_key);
        }
    }

    // Resolve transitive inherited fields for every class in the workspace
    let mut resolved_fields_by_class: BTreeMap<TsClassKey, TsFieldMap> = BTreeMap::new();
    for ckey in class_own_fields.keys() {
        resolved_fields_by_class.insert(
            ckey.clone(),
            resolve_ts_inherited_fields(ckey, &class_own_fields, &super_key_map),
        );
    }

    // Pass 1b: For parent classes referenced by subclasses, collect per-method clear summaries
    // so `super.close()` and inherited teardown helpers propagate cleanly across files.
    let mut class_method_clears: BTreeMap<TsClassKey, BTreeMap<String, MethodClearSummary>> =
        BTreeMap::new();
    for &file_idx in &needed_ancestor_files {
        if parse_failed[file_idx] {
            continue;
        }
        let (file, src) = files[file_idx];
        let allocator = Allocator::default();
        let source_type =
            SourceType::from_path(Path::new(file)).unwrap_or_else(|_| SourceType::ts());
        let ret = Parser::new(&allocator, src, source_type).parse();
        let line_index = LineIndex::new(src);
        let mut classes: Vec<&Class<'_>> = Vec::new();
        collect_classes(&ret.program.body, &mut classes);
        for class in classes {
            let Some(id) = &class.id else {
                continue;
            };
            let ckey = (file_idx, id.name.as_str().to_string());
            let Some(fdefs) = resolved_fields_by_class.get(&ckey) else {
                continue;
            };
            let known: BTreeMap<String, &'static str> =
                fdefs.iter().map(|(k, (_, kind))| (k.clone(), *kind)).collect();
            class_method_clears.insert(
                ckey,
                collect_ts_class_method_clears(
                    class,
                    &known,
                    &line_index,
                    options.heuristic_audit,
                    options.v06_frontend_lifecycle_enabled(),
                    &file_models[file_idx],
                ),
            );
        }
    }

    let workspace_non_throwing = non_throwing_acc.finalize();

    // Pass 2: Full path-sensitive analysis per file using resolved workspace fields & ancestor clears
    for (file_idx, &(file, src)) in files.iter().enumerate() {
        if parse_failed[file_idx] {
            continue;
        }
        let allocator = Allocator::default();
        let source_type =
            SourceType::from_path(Path::new(file)).unwrap_or_else(|_| SourceType::ts());
        let ret = Parser::new(&allocator, src, source_type).parse();
        let line_index = LineIndex::new(src);
        let mut classes: Vec<&Class<'_>> = Vec::new();
        collect_classes(&ret.program.body, &mut classes);

        for class in classes {
            let Some(id) = &class.id else {
                continue;
            };
            let ckey = (file_idx, id.name.as_str().to_string());
            let field_defs = resolved_fields_by_class
                .get(&ckey)
                .cloned()
                .unwrap_or_default();
            let ancestor_clears =
                collect_ts_ancestor_method_clears(&ckey, &super_key_map, &class_method_clears);
            analyze_ts_class(
                file,
                file_idx,
                &line_index,
                class,
                field_defs,
                &ancestor_clears,
                &workspace_non_throwing,
                &file_models[file_idx],
                options,
                report,
            );
        }

        // Also scan top-level closure factories, React Hooks, and Vue composables as first-class `StateUnit`s
        scan_ts_closure_units(
            file,
            src,
            &ret.program.body,
            &workspace_enums,
            &workspace_non_throwing,
            options,
            report,
        );
        // Also scan pure-function discriminated-union reducers for structural cross-variant spread leaks
        scan_ts_pure_fsms(file, src, &ret.program.body, report);
    }
}

fn extract_ts_super_name(class: &Class<'_>) -> Option<String> {
    let heritage = class.heritage.as_ref()?;
    match &heritage.expression {
        Expression::Identifier(sup) => Some(sup.name.as_str().to_string()),
        Expression::StaticMemberExpression(sm) => Some(sm.property.name.as_str().to_string()),
        _ => None,
    }
}

fn collect_ts_class_method_clears(
    class: &Class<'_>,
    known_fields: &BTreeMap<String, &'static str>,
    lines: &LineIndex,
    heuristic_audit: bool,
    v06_frontend: bool,
    file_models: &ActiveFileModels,
) -> BTreeMap<String, MethodClearSummary> {
    let is_react_component = v06_frontend && is_react_component_class(class);
    let mut raw: BTreeMap<String, MethodClearSummary> = BTreeMap::new();
    let mut calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for elem in &class.body.body {
        let ClassElement::MethodDefinition(md) = elem else {
            continue;
        };
        if md.kind == MethodDefinitionKind::Constructor {
            continue;
        }
        let Some(mname) = property_key_name(&md.key) else {
            continue;
        };
        let Some(body) = &md.value.body else {
            continue;
        };
        let empty_bool_true = BTreeSet::new();
        let empty_aliases = BTreeMap::new();
        let empty_set = BTreeSet::new();
        let is_derived_err =
            is_react_component && md.r#static && mname == "getDerivedStateFromError";
        let mut cfg = TsMethodCfg::new(
            known_fields,
            &empty_bool_true,
            &empty_aliases,
            lines,
            &empty_set,
            &empty_set,
            &empty_set,
            heuristic_audit,
            v06_frontend,
            is_react_component,
            is_derived_err,
            file_models,
        );
        cfg.analyze_stmts(&body.statements, false);
        raw.insert(
            mname.clone(),
            MethodClearSummary {
                clears: cfg.clears,
                whole_clears: cfg.whole_clears,
                bulk_clears: cfg.bulk_clears,
            },
        );
        calls.insert(mname, cfg.this_calls);
    }
    let snapshot = raw.clone();
    for (mname, mcalls) in calls {
        if let Some(entry) = raw.get_mut(&mname) {
            for callee in mcalls {
                if let Some(sub) = snapshot.get(&callee) {
                    entry.clears.extend(sub.clears.iter().cloned());
                    entry.whole_clears.extend(sub.whole_clears.iter().cloned());
                    entry.bulk_clears.extend(sub.bulk_clears.iter().cloned());
                }
            }
        }
    }
    raw
}

/// Collect method clear summaries from strict ancestors `(method_name -> (ancestor_file_idx, summary))`.
fn collect_ts_ancestor_method_clears(
    ckey: &TsClassKey,
    super_key_map: &BTreeMap<TsClassKey, TsClassKey>,
    class_method_clears: &BTreeMap<TsClassKey, BTreeMap<String, MethodClearSummary>>,
) -> BTreeMap<String, (usize, MethodClearSummary)> {
    let mut chain = Vec::new();
    let mut seen = BTreeSet::new();
    let mut cur = ckey.clone();
    seen.insert(cur.clone());
    while let Some(parent) = super_key_map.get(&cur) {
        if !seen.insert(parent.clone()) {
            break;
        }
        chain.push(parent.clone());
        cur = parent.clone();
    }
    let mut merged: BTreeMap<String, (usize, MethodClearSummary)> = BTreeMap::new();
    // Apply from furthest ancestor down to immediate parent so closer overrides win
    for anc in chain.into_iter().rev() {
        if let Some(cmap) = class_method_clears.get(&anc) {
            for (mname, summary) in cmap {
                merged.insert(mname.clone(), (anc.0, summary.clone()));
            }
        }
    }
    merged
}

struct LineIndex {
    line_starts: Vec<u32>,
}

impl LineIndex {
    fn new(src: &str) -> Self {
        let mut starts = vec![0u32];
        for (idx, b) in src.bytes().enumerate() {
            if b == b'\n' {
                starts.push((idx + 1) as u32);
            }
        }
        Self {
            line_starts: starts,
        }
    }

    fn line_of(&self, offset: u32) -> usize {
        match self.line_starts.binary_search(&offset) {
            Ok(i) => i + 1,
            Err(i) => i.max(1),
        }
    }
}

fn collect_classes<'a>(stmts: &'a [Statement<'a>], out: &mut Vec<&'a Class<'a>>) {
    for stmt in stmts {
        match stmt {
            Statement::ClassDeclaration(c) => out.push(c),
            Statement::ExportDeclaration(exp) => {
                if let Declaration::ClassDeclaration(c) = &exp.declaration {
                    out.push(c);
                }
            }
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::ClassDeclaration(c) = &exp.declaration {
                    out.push(c);
                }
            }
            _ => {}
        }
    }
}

fn collect_ts_class_fields_with_raw(
    src: &str,
    class: &Class<'_>,
    heuristic_audit: bool,
    v06_frontend: bool,
    file_models: &ActiveFileModels,
) -> (TsFieldMap, BTreeMap<String, String>) {
    let mut field_defs: BTreeMap<String, (String, &'static str)> = BTreeMap::new();
    let mut raw_props: BTreeMap<String, String> = BTreeMap::new();
    let is_react_component = v06_frontend && is_react_component_class(class);
    for elem in &class.body.body {
        if let ClassElement::PropertyDefinition(prop) = elem
            && let Some(prop_name) = property_key_name(&prop.key)
        {
            // Official React.Component `state = { ... }` flattening (zero user-identifier wordlists)
            if is_react_component
                && prop_name == "state"
                && let Some(val) = &prop.value
            {
                for (k, vexpr) in extract_react_state_object_entries(val) {
                    let ty_str = infer_ts_expr_type(vexpr);
                    raw_props.entry(k.clone()).or_insert_with(|| ty_str.clone());
                    if parse_inline_string_union_from_str(&ty_str).is_some() {
                        field_defs.entry(k).or_insert((ty_str, "enum"));
                    } else if let Some(kind) = classify_ts_type_with_audit(&ty_str, heuristic_audit)
                    {
                        field_defs.entry(k).or_insert((ty_str, kind));
                    }
                }
                continue;
            }
            let ty_str = prop
                .type_annotation
                .as_ref()
                .map(|ann| summarize_ts_type(&ann.type_annotation, src))
                .unwrap_or_else(|| {
                    prop.value
                        .as_ref()
                        .map(infer_ts_expr_type)
                        .unwrap_or_else(|| "unknown".to_string())
                });
            raw_props.insert(prop_name.clone(), ty_str.clone());
            if parse_inline_string_union_from_str(&ty_str).is_some() {
                field_defs.insert(prop_name, (ty_str, "enum"));
            } else {
                let modeled = file_models.classify_type(&ty_str);
                let classified = classify_ts_type_with_audit(&ty_str, heuristic_audit);
                let final_kind = match (modeled, classified) {
                    (Some("handle"), None | Some("option")) => Some("handle"),
                    (_, k) => k,
                };
                if let Some(kind) = final_kind {
                    field_defs.insert(prop_name, (ty_str, kind));
                }
            }
        }
    }
    for elem in &class.body.body {
        if let ClassElement::MethodDefinition(md) = elem
            && md.kind == MethodDefinitionKind::Constructor
            && let Some(body) = &md.value.body
        {
            collect_ctor_this_fields(
                &body.statements,
                &mut field_defs,
                heuristic_audit,
                is_react_component,
            );
        }
    }
    (field_defs, raw_props)
}

/// Official React `Component` / `PureComponent` / `ErrorBoundary` class recognizer
/// (100% zero user-identifier wordlists — only official React framework APIs).
pub(crate) fn is_react_component_class(class: &Class<'_>) -> bool {
    if let Some(sup) = extract_ts_super_name(class)
        && matches!(sup.as_str(), "Component" | "PureComponent")
    {
        return true;
    }
    for elem in &class.body.body {
        if let ClassElement::MethodDefinition(md) = elem
            && let Some(mname) = property_key_name(&md.key)
            && matches!(
                mname.as_str(),
                "getDerivedStateFromError"
                    | "componentDidCatch"
                    | "componentWillUnmount"
                    | "componentDidMount"
            )
        {
            return true;
        }
    }
    false
}

/// Extract static `(key, value_expr)` entries from a React `state = { ... }` or `setState({ ... })` object literal.
pub(crate) fn extract_react_state_object_entries<'a>(
    expr: &'a Expression<'a>,
) -> Vec<(String, &'a Expression<'a>)> {
    let mut cur = expr;
    loop {
        match cur {
            Expression::ParenthesizedExpression(p) => cur = &p.expression,
            Expression::TSAsExpression(a) => cur = &a.expression,
            Expression::TSSatisfiesExpression(s) => cur = &s.expression,
            Expression::TSNonNullExpression(n) => cur = &n.expression,
            _ => break,
        }
    }
    let Expression::ObjectExpression(oe) = cur else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for prop in &oe.properties {
        if let ObjectPropertyKind::ObjectProperty(op) = prop
            && let Some(k) = property_key_name(&op.key)
        {
            let mut val = &op.value;
            loop {
                match val {
                    Expression::ParenthesizedExpression(p) => val = &p.expression,
                    Expression::TSAsExpression(a) => val = &a.expression,
                    Expression::TSSatisfiesExpression(s) => val = &s.expression,
                    Expression::TSNonNullExpression(n) => val = &n.expression,
                    _ => break,
                }
            }
            out.push((k, val));
        }
    }
    out
}

/// Extract static `(key, value_expr)` entries from `this.setState({ ... })` or `this.setState(prev => ({ ... }))`.
pub(crate) fn extract_set_state_object_entries<'a>(
    call: &'a oxc_ast::ast::CallExpression<'a>,
) -> Vec<(String, &'a Expression<'a>)> {
    let Some(first) = call.arguments.first().and_then(|a| a.as_expression()) else {
        return Vec::new();
    };
    let direct = extract_react_state_object_entries(first);
    if !direct.is_empty() {
        return direct;
    }
    let mut cur = first;
    loop {
        match cur {
            Expression::ParenthesizedExpression(p) => cur = &p.expression,
            Expression::TSAsExpression(a) => cur = &a.expression,
            _ => break,
        }
    }
    match cur {
        Expression::ArrowFunctionExpression(af) => match &af.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                let mut out = Vec::new();
                for s in &fb.statements {
                    if let Statement::ReturnStatement(r) = s
                        && let Some(arg) = &r.argument
                    {
                        out.extend(extract_react_state_object_entries(arg));
                    }
                }
                out
            }
            other => other
                .as_expression()
                .map(extract_react_state_object_entries)
                .unwrap_or_default(),
        },
        Expression::FunctionExpression(fe) => {
            let mut out = Vec::new();
            if let Some(fb) = &fe.body {
                for s in &fb.statements {
                    if let Statement::ReturnStatement(r) = s
                        && let Some(arg) = &r.argument
                    {
                        out.extend(extract_react_state_object_entries(arg));
                    }
                }
            }
            out
        }
        _ => Vec::new(),
    }
}

fn resolve_ts_inherited_fields(
    class_key: &TsClassKey,
    class_own_fields: &BTreeMap<TsClassKey, TsFieldMap>,
    super_map: &BTreeMap<TsClassKey, TsClassKey>,
) -> TsFieldMap {
    let mut merged: TsFieldMap = BTreeMap::new();
    let mut chain: Vec<TsClassKey> = Vec::new();
    let mut cur = class_key.clone();
    let mut seen: BTreeSet<TsClassKey> = BTreeSet::new();
    while seen.insert(cur.clone()) {
        chain.push(cur.clone());
        match super_map.get(&cur) {
            Some(parent) => cur = parent.clone(),
            None => break,
        }
    }
    for cname in chain.into_iter().rev() {
        if let Some(fields) = class_own_fields.get(&cname) {
            for (k, v) in fields {
                merged.insert(k.clone(), v.clone());
            }
        }
    }
    merged
}

#[allow(clippy::too_many_arguments)]
fn analyze_ts_class(
    file: &str,
    file_idx: usize,
    lines: &LineIndex,
    class: &Class<'_>,
    field_defs: TsFieldMap,
    ancestor_clears: &BTreeMap<String, (usize, MethodClearSummary)>,
    non_throwing: &WorkspaceNonThrowingAsync,
    file_models: &ActiveFileModels,
    options: ScanOptions,
    report: &mut AstScanReport,
) {
    let Some(id) = &class.id else {
        return;
    };
    let class_name = id.name.as_str().to_string();
    let class_line = lines.line_of(class.span.start);

    // Even if a class has 0 `this.*` state fields, its methods may still host closure / async-generator local FSMs!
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

    // Pure initial-value polarity: bool fields explicitly initialized to `true`
    // (e.g. `private closed = true;`) treat `true` as the idle/closed state and `false` as active.
    let v06_frontend = options.v06_frontend_lifecycle_enabled();
    let is_react_component = v06_frontend && is_react_component_class(class);
    let mut bool_initial_true: BTreeSet<String> = BTreeSet::new();
    for elem in &class.body.body {
        if let ClassElement::PropertyDefinition(pd) = elem
            && let Some(name) = property_key_name(&pd.key)
        {
            if matches!(pd.value, Some(Expression::BooleanLiteral(ref b)) if b.value) {
                bool_initial_true.insert(name);
            } else if is_react_component
                && name == "state"
                && let Some(val) = &pd.value
            {
                for (k, vexpr) in extract_react_state_object_entries(val) {
                    if matches!(vexpr, Expression::BooleanLiteral(b) if b.value) {
                        bool_initial_true.insert(k);
                    }
                }
            }
        }
    }

    // Trivial getter/setter property aliases (`get state() { return this._state; }`, `set state(v) { this._state = v; }`)
    let mut prop_aliases: BTreeMap<String, String> = BTreeMap::new();
    for elem in &class.body.body {
        let ClassElement::MethodDefinition(md) = elem else {
            continue;
        };
        let Some(mname) = property_key_name(&md.key) else {
            continue;
        };
        let Some(body) = &md.value.body else {
            continue;
        };
        if md.kind == MethodDefinitionKind::Get
            && body.statements.len() == 1
            && let Statement::ReturnStatement(ret) = &body.statements[0]
            && let Some(arg) = &ret.argument
            && let Some(backing) = extract_this_prop(arg)
            && known_fields.contains_key(&backing)
            && !known_fields.contains_key(&mname)
        {
            prop_aliases.insert(mname, backing);
        } else if md.kind == MethodDefinitionKind::Set
            && body.statements.len() == 1
            && let Statement::ExpressionStatement(es) = &body.statements[0]
            && let Expression::AssignmentExpression(ae) = &es.expression
            && let Some(backing) = extract_this_assign_prop(&ae.left)
            && known_fields.contains_key(&backing)
            && !known_fields.contains_key(&mname)
        {
            prop_aliases.insert(mname, backing);
        }
    }

    let mut methods: Vec<MethodFieldSummary> = Vec::new();
    let mut method_super_calls: Vec<BTreeSet<String>> = Vec::new();
    let mut armed_local_timers_in: BTreeSet<String> = BTreeSet::new();
    let mut cleared_timers_anywhere = false;
    let mut effectful_removed_cols: BTreeSet<String> = BTreeSet::new();
    let mut self_clearing_finally_fields: BTreeSet<String> = BTreeSet::new();
    let mut non_self_clearing_populates: BTreeSet<String> = BTreeSet::new();
    let mut nullish_memoized_fields: BTreeSet<String> = BTreeSet::new();
    let mut non_nullish_assigned_fields: BTreeSet<String> = BTreeSet::new();
    let mut closure_fsm_methods: Vec<(usize, String, Vec<String>)> = Vec::new();
    type DeferredEarlyThrow = (
        usize,
        String,
        &'static str,
        Vec<String>,
        BTreeMap<String, BTreeSet<String>>,
    );
    let mut deferred_early_throws: Vec<DeferredEarlyThrow> = Vec::new();

    // 3. Analyze every method with path-sensitive intra-procedural CFG + guard tracking
    for elem in &class.body.body {
        let ClassElement::MethodDefinition(md) = elem else {
            continue;
        };
        let Some(mname) = property_key_name(&md.key) else {
            continue;
        };
        let Some(body) = &md.value.body else {
            continue;
        };
        let mline = lines.line_of(md.span.start);
        let is_async = md.value.r#async;
        let is_private_method = mname.starts_with('#')
            || matches!(
                md.accessibility,
                Some(oxc_ast::ast::TSAccessibility::Private | oxc_ast::ast::TSAccessibility::Protected)
            );
        let method_scope = if is_private_method {
            "internal_only"
        } else {
            "public"
        };
        // Pure AST grammar kind: `constructor`
        let is_ctor = md.kind == MethodDefinitionKind::Constructor;
        let is_fluent = !is_ctor && stmts_end_with_return_this(&body.statements);
        let is_sink_return = !is_ctor && !stmts_return_non_void_value(&body.statements);

        // Closure / Async-Generator Local-Variable Implicit FSM detection (zero wordlists!)
        if !is_ctor {
            let local_flags = analyze_ts_closure_local_fsm(&body.statements);
            if local_flags.len() >= 2 {
                closure_fsm_methods.push((mline, mname.clone(), local_flags));
            }
        }

        let disc_vars = collect_result_discriminated_vars(&body.statements);
        let unrefd_vars = collect_unrefd_timer_vars(&body.statements);
        let is_derived_err =
            is_react_component && md.r#static && mname == "getDerivedStateFromError";
        let mut cfg = TsMethodCfg::new(
            &known_fields,
            &bool_initial_true,
            &prop_aliases,
            lines,
            &non_throwing.total_fns,
            &disc_vars,
            &unrefd_vars,
            options.heuristic_audit,
            v06_frontend,
            is_react_component,
            is_derived_err,
            file_models,
        );
        cfg.analyze_stmts(&body.statements, false);
        effectful_removed_cols.extend(cfg.effectful_removed_fields.iter().cloned());
        if !is_ctor {
            self_clearing_finally_fields.extend(cfg.self_clearing_finally_fields.iter().cloned());
            non_self_clearing_populates.extend(cfg.non_self_clearing_populates.iter().cloned());
            nullish_memoized_fields.extend(cfg.nullish_memoized_fields.iter().cloned());
            non_nullish_assigned_fields.extend(cfg.non_nullish_assigned_fields.iter().cloned());
        }

        if cfg.armed_timer {
            armed_local_timers_in.insert(mname.clone());
        }
        if cfg.cleared_timer {
            cleared_timers_anywhere = true;
        }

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
            is_teardown: false,
            is_drop_teardown: false,
            is_sink_return,
            is_fluent_builder_step: is_fluent,
            reads: cfg.reads.clone(),
            guards: cfg.guards.clone(),
            populates: cfg.populates.clone(),
            clears: cfg.clears.clone(),
            whole_clears: cfg.whole_clears.clone(),
            bulk_clears: cfg.bulk_clears.clone(),
            self_calls: cfg.this_calls.clone(),
            await_points: cfg.await_points,
            early_exits: cfg.early_exits,
        });

        // Defer Pass C until all methods are scanned so class-wide monotonic terminal bool latches
        // (fields written `true` and never reset `false` anywhere in the class) can be filtered out.
        if !cfg.early_throw_torn_fields.is_empty() && !is_ctor {
            let fields: Vec<String> = cfg.early_throw_torn_fields.iter().cloned().collect();
            deferred_early_throws.push((
                cfg.first_throw_line.unwrap_or(mline),
                mname.clone(),
                method_scope,
                fields,
                cfg.early_throw_rollback_callees,
            ));
        }

        // Pass D: Async `await` cancel-safety CFG hazard
        if is_async && !cfg.await_cancel_torn_fields.is_empty() {
            let fields: Vec<String> = cfg.await_cancel_torn_fields.iter().cloned().collect();
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::AsyncAwaitCancelUnsafe,
                patterns: Vec::new(),
                language: Language::TypeScript,
                file: file.to_string(),
                line: cfg.first_await_hazard_line.unwrap_or(mline),
                type_name: class_name.clone(),
                method_name: Some(mname.clone()),
                caller_scope: Some(method_scope.to_string()),
                fields: fields.clone(),
                summary: format!(
                    "async `{class_name}.{mname}()` mutates [{}] before `await` and clears/restores after `await` without `try/finally` — rejection or abort leaves torn/leaked state",
                    fields.join(", ")
                ),
                fix_hint: "Move cleanup into a `finally` block or model pending in-flight state explicitly with idempotent cancellation.".to_string(),
            });
        }
    }

    // 4. 1-hop intra-class call-graph propagation + pure Sink-Teardown discovery
    let helper_clears: HelperClearsMap = methods
        .iter()
        .map(|m| {
            (
                m.method_name.clone(),
                (m.clears.clone(), m.whole_clears.clone(), m.bulk_clears.clone()),
            )
        })
        .collect();
    for (m, super_calls) in methods.iter_mut().zip(method_super_calls.iter()) {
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
                if *anc_file_idx != file_idx {
                    report.workspace_links.cross_file_super_calls += 1;
                }
            }
        }
        for sup_callee in super_calls {
            if let Some((anc_file_idx, sub)) = ancestor_clears.get(sup_callee) {
                m.clears.extend(sub.clears.iter().cloned());
                m.whole_clears.extend(sub.whole_clears.iter().cloned());
                m.bulk_clears.extend(sub.bulk_clears.iter().cloned());
                if *anc_file_idx != file_idx {
                    report.workspace_links.cross_file_super_calls += 1;
                }
            }
        }
        // Pure Sink-Teardown (zero method-name matching):
        // void/Promise<void> method populating 0 resources, releasing ≥1 resource wholly,
        // AND either executing a bulk release (`clear()`, `abort()`, `close()`, `clearInterval`, `= new Map()`)
        // OR releasing/transitioning ≥2 distinct fields.
        if !m.is_constructor && m.is_sink_return {
            let whole_clears_res = m.whole_clears.iter().any(|f| {
                field_tracks.get(f).is_some_and(|sf| {
                    matches!(sf.kind.as_str(), "collection" | "timer" | "handle" | "option")
                })
            });
            let bulk_clears_res = m.bulk_clears.iter().any(|f| {
                field_tracks.get(f).is_some_and(|sf| {
                    matches!(sf.kind.as_str(), "collection" | "timer" | "handle" | "option")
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
                    matches!(sf.kind.as_str(), "collection" | "timer" | "handle" | "option")
                })
            });
            if !populates_res {
                m.is_teardown = true;
            }
        }
    }

    // Pass C (deferred): Path-sensitive early `throw` state tear outside `try/finally`,
    // excluding pure monotonic one-way bool latches (set `true`, never reset `false` in class or ancestors)
    // and fields rolled back via an inter-procedural `this.<helper>()` called inside `catch` before `throw`.
    let cf_fp_refinement = options.cf_fp_refinement_enabled();
    let ts_monotonic_latches: BTreeSet<String> = {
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
    for (tline, mname, method_scope, raw_fields, rollback_callees) in deferred_early_throws {
        let mut rolled_back_on_fault: BTreeSet<String> = BTreeSet::new();
        if cf_fp_refinement {
            for f in &raw_fields {
                if rollback_callees.get(f).is_some_and(|callees| {
                    callees.iter().any(|callee| {
                        methods
                            .iter()
                            .any(|m| m.method_name == *callee && m.clears.contains(f))
                            || ancestor_clears
                                .get(callee)
                                .is_some_and(|(_, sub)| sub.clears.contains(f))
                    })
                }) {
                    rolled_back_on_fault.insert(f.clone());
                }
            }
        }
        let fields = ilvm_core::transition_kernel::evaluate_early_fault_tear(
            &ilvm_core::transition_kernel::EarlyFaultTransitionIr {
                mutated_before_fault: raw_fields.into_iter().collect(),
                rolled_back_on_fault,
                monotonic_latch_fields: ts_monotonic_latches.clone(),
            },
        );
        if !fields.is_empty() {
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::EarlyReturnStateTear,
                patterns: Vec::new(),
                language: Language::TypeScript,
                file: file.to_string(),
                line: tline,
                type_name: class_name.clone(),
                method_name: Some(mname.clone()),
                caller_scope: Some(method_scope.to_string()),
                fields: fields.clone(),
                summary: format!(
                    "`{class_name}.{mname}()` mutates [{}] before an unguarded `throw` without `try/finally` rollback",
                    fields.join(", ")
                ),
                fix_hint: "Wrap state mutation + fallible operations in `try { ... } finally { ... }` or defer state commit until after validation/I/O succeeds.".to_string(),
            });
        }
    }

    // Pure DTO / Fluent Builder suppression (zero class-name lists!)
    let non_ctor_mutating: Vec<&MethodFieldSummary> = methods
        .iter()
        .filter(|m| !m.is_constructor && (!m.populates.is_empty() || !m.clears.is_empty()))
        .collect();
    if !non_ctor_mutating.is_empty()
        && non_ctor_mutating.iter().all(|m| m.is_fluent_builder_step)
    {
        return;
    }

    // 5. Emit Pass A (Pure Data-Flow Implicit FSM: `multi_flag` and/or `closure_flags`) & Pass B
    let active_fields: Vec<AstStateField> = field_tracks
        .values()
        .filter(|sf| sf.is_active_state_var())
        .cloned()
        .collect();
    let has_teardown = methods.iter().any(|m| m.is_teardown);

    if active_fields.len() >= 2 {
        let bits = active_fields.len().min(30) as u32;
        let combo_states = 1u64 << bits;
        let field_names: Vec<String> = active_fields
            .iter()
            .map(|f| format!("{}:{}", f.name, f.kind))
            .collect();

        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::ImplicitFsm,
            patterns: vec!["multi_flag".to_string()],
            language: Language::TypeScript,
            file: file.to_string(),
            line: class_line,
            type_name: class_name.clone(),
            method_name: None,
            caller_scope: None,
            fields: field_names.clone(),
            summary: format!(
                "class `{class_name}` [multi_flag]: ~{combo_states} implicit states across {} active (guarded/toggled) fields [{}]",
                active_fields.len(),
                field_names.join(", ")
            ),
            fix_hint: format!(
                "Extract lifecycle flags/maps/timers into an explicit discriminated-union FSM (run `ilvm fsm-scan --scaffold {class_name}`)."
            ),
        });

        report.matrices.push(TypeStateMatrix {
            file: file.to_string(),
            line: class_line,
            language: Language::TypeScript,
            type_name: class_name.clone(),
            suppressed_clippy_bools: false,
            has_teardown_method: has_teardown,
            state_fields: active_fields.clone(),
            methods: methods.clone(),
            combo_states,
        });
    } else if !closure_fsm_methods.is_empty() {
        // Emit closure / async-generator local-variable FSM at most once per class (when `multi_flag` did not already fire)
        let (mline, mname, local_flags) = &closure_fsm_methods[0];
        let bits = local_flags.len().clamp(2, 30) as u32;
        let combo_states = 1u64 << bits;
        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::ImplicitFsm,
            patterns: vec!["closure_flags".to_string()],
            language: Language::TypeScript,
            file: file.to_string(),
            line: *mline,
            type_name: class_name.clone(),
            method_name: Some(mname.clone()),
            caller_scope: None,
            fields: local_flags.clone(),
            summary: format!(
                "class `{class_name}.{mname}()` [closure_flags]: ~{combo_states} implicit states across {} closure/async-captured local flags [{}]",
                local_flags.len(),
                local_flags.join(", ")
            ),
            fix_hint: "Consolidate closure/generator lifecycle booleans into a single explicit phase enum or state object with single-entry completion.".to_string(),
        });
    } else if options.heuristic_audit {
        // Stage-1 Heuristic Candidate Locator ONLY (never emits raw heuristic alerts!):
        // Pushes reactive Subjects/EventEmitters, AbortController/WeakMap handles, Symbol-keyed
        // `this[k*]` state classes, and single-resource teardown classes into `report.matrices`
        // so Stage-2 formal BFS (`ilvm fsm-check --audit`) decides the verdict cleanly.
        let reactive_or_lifecycle_fields: Vec<&AstStateField> = field_tracks
            .values()
            .filter(|f| {
                let low_ty = f.ty.to_ascii_lowercase();
                low_ty.contains("subject")
                    || low_ty.contains("eventemitter")
                    || low_ty.contains("abortcontroller")
                    || low_ty.contains("weakmap")
                    || low_ty.contains("weakset")
            })
            .collect();
        let mutated_fields: Vec<&AstStateField> =
            field_tracks.values().filter(|f| f.is_mutated()).collect();
        let audit_triggered = reactive_or_lifecycle_fields.len() >= 2
            || (!reactive_or_lifecycle_fields.is_empty() && !mutated_fields.is_empty())
            || (has_teardown && !mutated_fields.is_empty());
        if audit_triggered && !field_tracks.is_empty() {
            let candidate_fields: Vec<AstStateField> = field_tracks.values().cloned().collect();
            let combo_states = 1u64 << (candidate_fields.len().clamp(1, 30) as u32);
            report.matrices.push(TypeStateMatrix {
                file: file.to_string(),
                line: class_line,
                language: Language::TypeScript,
                type_name: class_name.clone(),
                suppressed_clippy_bools: false,
                has_teardown_method: has_teardown,
                state_fields: candidate_fields,
                methods: methods.clone(),
                combo_states,
            });
        }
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
    let has_unarmed_local_timer_only =
        teardown_methods.is_empty() && !armed_local_timers_in.is_empty() && !cleared_timers_anywhere;
    let ir_fields: Vec<ilvm_core::transition_kernel::IrResourceField> = field_tracks
        .values()
        .map(|f| {
            let kind = ilvm_core::transition_kernel::IrFieldKind::from_tag(&f.kind);
            let is_self_clearing_single_flight = self_clearing_finally_fields.contains(&f.name)
                && !non_self_clearing_populates.contains(&f.name);
            let is_once_memoized_promise = f.kind == "handle"
                && f.ty.contains("Promise")
                && f.cleared_in.is_empty()
                && nullish_memoized_fields.contains(&f.name)
                && !non_nullish_assigned_fields.contains(&f.name);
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
                requires_explicit_teardown: !is_self_clearing_single_flight
                    && !is_once_memoized_promise,
            }
        })
        .collect();
    let lifecycle_verdict = ilvm_core::transition_kernel::evaluate_type_lifecycle(
        &ilvm_core::transition_kernel::TypeLifecycleIr {
            fields: ir_fields,
            check_missing_teardown: teardown_methods.is_empty()
                && !has_unarmed_local_timer_only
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
            language: Language::TypeScript,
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
            fix_hint: "Clear all Maps/Sets, abort AbortControllers, and clearInterval/clearTimeout in teardown paths.".to_string(),
        });
    } else if has_unarmed_local_timer_only {
        let armed_in: Vec<String> = armed_local_timers_in.into_iter().collect();
        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::AsymmetricCleanup,
            patterns: Vec::new(),
            language: Language::TypeScript,
            file: file.to_string(),
            line: class_line,
            type_name: class_name.clone(),
            method_name: Some(armed_in.join(",")),
            caller_scope: None,
            fields: vec!["timer".to_string()],
            summary: format!(
                "class `{class_name}` arms `setInterval`/`setTimeout` in [{}] without any `clearInterval`/`clearTimeout` cleanup",
                armed_in.join(", ")
            ),
            fix_hint: "Store timer handles per-stream/session and guarantee `clearInterval`/`clearTimeout` on close and error paths.".to_string(),
        });
    } else if !lifecycle_verdict.missing_teardown_fields.is_empty() {
        let missing_teardown = lifecycle_verdict.missing_teardown_fields;
        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::MissingTeardownCleanup,
            patterns: Vec::new(),
            language: Language::TypeScript,
            file: file.to_string(),
            line: class_line,
            type_name: class_name.clone(),
            method_name: None,
            caller_scope: None,
            fields: missing_teardown.clone(),
            summary: format!(
                "class `{class_name}` stores effectfully-released resources in [{}] without any bulk `.clear()` teardown method",
                missing_teardown.join(", ")
            ),
            fix_hint: "Add a `close()`/`dispose()` teardown method that releases every remaining resource and clears the Map/Set.".to_string(),
        });
    }

    // Pass E: Synchronous Re-entrant State Tear Before Resource Arming (`sync_reentrant_arm_after_stop`)
    // Zero-wordlist, callback-aware intra-class call graph check (e.g. `this.sampleRecording()`
    // triggering `onStateChange -> stopRecordingActivity()` before unconditional `this.meteringTimer = setInterval(...)`).
    detect_ts_sync_reentrant_arm_after_stop(
        file,
        &class_name,
        lines,
        class,
        &known_fields,
        &prop_aliases,
        report,
    );
}

fn collect_ctor_this_fields(
    stmts: &[Statement<'_>],
    field_defs: &mut BTreeMap<String, (String, &'static str)>,
    heuristic_audit: bool,
    is_react_component: bool,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(ae) = &es.expression
                    && let Some(prop_name) = extract_this_assign_prop(&ae.left)
                {
                    if is_react_component && prop_name == "state" {
                        for (k, vexpr) in extract_react_state_object_entries(&ae.right) {
                            if let std::collections::btree_map::Entry::Vacant(e) =
                                field_defs.entry(k)
                            {
                                let ty_str = infer_ts_expr_type(vexpr);
                                if let Some(kind) =
                                    classify_ts_type_with_audit(&ty_str, heuristic_audit)
                                {
                                    e.insert((ty_str, kind));
                                }
                            }
                        }
                        continue;
                    }
                    let is_symbol_key = prop_name.starts_with('[') && prop_name.ends_with(']');
                    if let std::collections::btree_map::Entry::Vacant(e) =
                        field_defs.entry(prop_name)
                    {
                        let ty_str = infer_ts_expr_type(&ae.right);
                        if let Some(kind) = classify_ts_type_with_audit(&ty_str, heuristic_audit) {
                            e.insert((ty_str, kind));
                        } else if heuristic_audit && is_symbol_key {
                            // Symbol-keyed private property (`this[kClients]`, `this[kClosed]`, etc.)
                            e.insert((ty_str, "option"));
                        }
                    }
                }
            }
            Statement::BlockStatement(b) => {
                collect_ctor_this_fields(&b.body, field_defs, heuristic_audit, is_react_component)
            }
            Statement::IfStatement(ifs) => {
                collect_ctor_this_fields(
                    std::slice::from_ref(&ifs.consequent),
                    field_defs,
                    heuristic_audit,
                    is_react_component,
                );
                if let Some(alt) = &ifs.alternate {
                    collect_ctor_this_fields(
                        std::slice::from_ref(alt),
                        field_defs,
                        heuristic_audit,
                        is_react_component,
                    );
                }
            }
            _ => {}
        }
    }
}

fn stmts_return_non_void_value(stmts: &[Statement<'_>]) -> bool {
    stmts.iter().any(stmt_returns_non_void)
}

fn stmt_returns_non_void(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(ret) => match &ret.argument {
            None => false,
            Some(Expression::Identifier(id)) if id.name.as_str() == "undefined" => false,
            Some(_) => true,
        },
        Statement::BlockStatement(b) => stmts_return_non_void_value(&b.body),
        Statement::IfStatement(ifs) => {
            stmt_returns_non_void(&ifs.consequent)
                || ifs.alternate.as_ref().is_some_and(|a| stmt_returns_non_void(a))
        }
        Statement::TryStatement(ts) => {
            stmts_return_non_void_value(&ts.block.body)
                || ts
                    .handler
                    .as_ref()
                    .is_some_and(|h| stmts_return_non_void_value(&h.body.body))
        }
        _ => false,
    }
}

fn stmts_end_with_return_this(stmts: &[Statement<'_>]) -> bool {
    matches!(
        stmts.last(),
        Some(Statement::ReturnStatement(ret))
            if matches!(ret.argument, Some(Expression::ThisExpression(_)))
    )
}

fn stmts_definitely_diverge(stmts: &[Statement<'_>]) -> bool {
    let Some(last) = stmts.last() else {
        return false;
    };
    stmt_definitely_diverges(last)
}

fn stmt_definitely_diverges(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_)
        | Statement::ThrowStatement(_)
        | Statement::BreakStatement(_)
        | Statement::ContinueStatement(_) => true,
        Statement::BlockStatement(b) => stmts_definitely_diverge(&b.body),
        Statement::IfStatement(ifs) => {
            stmt_definitely_diverges(&ifs.consequent)
                && ifs
                    .alternate
                    .as_ref()
                    .is_some_and(|alt| stmt_definitely_diverges(alt))
        }
        _ => false,
    }
}

struct TsMethodCfg<'a> {
    known_fields: &'a BTreeMap<String, &'static str>,
    bool_initial_true: &'a BTreeSet<String>,
    prop_aliases: &'a BTreeMap<String, String>,
    lines: &'a LineIndex,
    workspace_total_fns: &'a BTreeSet<String>,
    result_discrim_vars: &'a BTreeSet<String>,
    unrefd_timer_vars: &'a BTreeSet<String>,
    suppress_await_throw: bool,
    reads: BTreeSet<String>,
    guards: BTreeSet<String>,
    populates: BTreeSet<String>,
    clears: BTreeSet<String>,
    whole_clears: BTreeSet<String>,
    bulk_clears: BTreeSet<String>,
    this_calls: BTreeSet<String>,
    super_calls: BTreeSet<String>,
    local_aliases: BTreeMap<String, String>,
    fetched_col_vars: BTreeMap<String, String>,
    effectful_removed_fields: BTreeSet<String>,
    self_clearing_finally_fields: BTreeSet<String>,
    non_self_clearing_populates: BTreeSet<String>,
    nullish_memoized_fields: BTreeSet<String>,
    non_nullish_assigned_fields: BTreeSet<String>,
    await_points: usize,
    early_exits: usize,
    armed_timer: bool,
    cleared_timer: bool,

    in_guard: bool,
    in_catch_handler: bool,
    active_catch_this_calls: BTreeSet<String>,
    currently_mutated: BTreeSet<String>,
    mutated_before_await: BTreeSet<String>,
    early_throw_torn_fields: BTreeSet<String>,
    early_throw_rollback_callees: BTreeMap<String, BTreeSet<String>>,
    first_throw_line: Option<usize>,
    await_cancel_torn_fields: BTreeSet<String>,
    first_await_hazard_line: Option<usize>,
    audit: bool,
    v06_frontend: bool,
    is_react_component: bool,
    is_derived_state_from_error: bool,
    file_models: &'a ActiveFileModels,
}

impl<'a> TsMethodCfg<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        known_fields: &'a BTreeMap<String, &'static str>,
        bool_initial_true: &'a BTreeSet<String>,
        prop_aliases: &'a BTreeMap<String, String>,
        lines: &'a LineIndex,
        workspace_total_fns: &'a BTreeSet<String>,
        result_discrim_vars: &'a BTreeSet<String>,
        unrefd_timer_vars: &'a BTreeSet<String>,
        audit: bool,
        v06_frontend: bool,
        is_react_component: bool,
        is_derived_state_from_error: bool,
        file_models: &'a ActiveFileModels,
    ) -> Self {
        Self {
            known_fields,
            bool_initial_true,
            prop_aliases,
            lines,
            workspace_total_fns,
            result_discrim_vars,
            unrefd_timer_vars,
            suppress_await_throw: false,
            reads: BTreeSet::new(),
            guards: BTreeSet::new(),
            populates: BTreeSet::new(),
            clears: BTreeSet::new(),
            whole_clears: BTreeSet::new(),
            bulk_clears: BTreeSet::new(),
            this_calls: BTreeSet::new(),
            super_calls: BTreeSet::new(),
            local_aliases: BTreeMap::new(),
            fetched_col_vars: BTreeMap::new(),
            effectful_removed_fields: BTreeSet::new(),
            self_clearing_finally_fields: BTreeSet::new(),
            non_self_clearing_populates: BTreeSet::new(),
            nullish_memoized_fields: BTreeSet::new(),
            non_nullish_assigned_fields: BTreeSet::new(),
            await_points: 0,
            early_exits: 0,
            armed_timer: false,
            cleared_timer: false,
            in_guard: false,
            in_catch_handler: false,
            active_catch_this_calls: BTreeSet::new(),
            currently_mutated: BTreeSet::new(),
            mutated_before_await: BTreeSet::new(),
            early_throw_torn_fields: BTreeSet::new(),
            early_throw_rollback_callees: BTreeMap::new(),
            first_throw_line: None,
            await_cancel_torn_fields: BTreeSet::new(),
            first_await_hazard_line: None,
            audit,
            v06_frontend,
            is_react_component,
            is_derived_state_from_error,
            file_models,
        }
    }

    fn analyze_stmts(&mut self, stmts: &[Statement<'_>], in_try_finally: bool) {
        for stmt in stmts {
            self.analyze_stmt(stmt, in_try_finally);
        }
    }

    fn analyze_stmt(&mut self, stmt: &Statement<'_>, in_try_finally: bool) {
        match stmt {
            Statement::BlockStatement(b) => self.analyze_stmts(&b.body, in_try_finally),
            Statement::ExpressionStatement(es) => self.analyze_expr(&es.expression, in_try_finally),
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init {
                        let mut skip_unrefd_timeout = false;
                        let mut suppress_res_await = false;
                        if let oxc_ast::ast::BindingPattern::BindingIdentifier(bi) = &decl.id {
                            let vname = bi.name.as_str().to_string();
                            if let Some(prop) = extract_this_prop(init) {
                                self.local_aliases.insert(vname.clone(), prop);
                            }
                            if let Some(col) = extract_ts_col_get(init)
                                && self.known_fields.get(&col) == Some(&"collection")
                            {
                                self.fetched_col_vars.insert(vname.clone(), col);
                            }
                            if self.result_discrim_vars.contains(&vname) {
                                suppress_res_await = true;
                            }
                            if self.unrefd_timer_vars.contains(&vname)
                                && is_direct_set_timeout_expr(init)
                            {
                                skip_unrefd_timeout = true;
                            }
                        }
                        if !skip_unrefd_timeout {
                            let prev_sup = self.suppress_await_throw;
                            if suppress_res_await {
                                self.suppress_await_throw = true;
                            }
                            self.analyze_expr(init, in_try_finally);
                            self.suppress_await_throw = prev_sup;
                        }
                    }
                }
            }
            Statement::ReturnStatement(ret) => {
                self.early_exits += 1;
                if let Some(arg) = &ret.argument {
                    self.analyze_expr(arg, in_try_finally);
                    if self.is_derived_state_from_error {
                        let line = self.lines.line_of(ret.span.start);
                        for (k, vexpr) in extract_react_state_object_entries(arg) {
                            self.record_react_state_entry_write(&k, vexpr, line, in_try_finally);
                        }
                    }
                }
            }
            Statement::ThrowStatement(th) => {
                self.early_exits += 1;
                self.analyze_expr(&th.argument, in_try_finally);
                if !in_try_finally && !self.currently_mutated.is_empty() {
                    let line = self.lines.line_of(th.span.start);
                    for f in &self.currently_mutated {
                        self.early_throw_torn_fields.insert(f.clone());
                        let callees = if self.in_catch_handler {
                            self.active_catch_this_calls.clone()
                        } else {
                            BTreeSet::new()
                        };
                        self.early_throw_rollback_callees
                            .entry(f.clone())
                            .and_modify(|existing| existing.retain(|c| callees.contains(c)))
                            .or_insert(callees);
                    }
                    if self.first_throw_line.is_none() {
                        self.first_throw_line = Some(line);
                    }
                }
            }
            Statement::IfStatement(ifs) => {
                let prev = self.in_guard;
                self.in_guard = true;
                self.analyze_expr(&ifs.test, in_try_finally);
                self.in_guard = prev;

                // Path-sensitive CFG join across consequent / alternate branches
                let before = self.currently_mutated.clone();
                self.analyze_stmt(&ifs.consequent, in_try_finally);
                let then_after = self.currently_mutated.clone();
                let then_div = stmt_definitely_diverges(&ifs.consequent);

                let (else_after, else_div) = if let Some(alt) = &ifs.alternate {
                    self.currently_mutated = before.clone();
                    self.analyze_stmt(alt, in_try_finally);
                    (
                        self.currently_mutated.clone(),
                        stmt_definitely_diverges(alt),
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
            Statement::TryStatement(ts) => {
                let has_finally = ts.finalizer.is_some();
                let has_catch = ts.handler.is_some();
                let mut catch_clears = BTreeSet::new();
                if let Some(handler) = &ts.handler {
                    let mut sub = TsMethodCfg::new(
                        self.known_fields,
                        self.bool_initial_true,
                        self.prop_aliases,
                        self.lines,
                        self.workspace_total_fns,
                        self.result_discrim_vars,
                        self.unrefd_timer_vars,
                        self.audit,
                        self.v06_frontend,
                        self.is_react_component,
                        self.is_derived_state_from_error,
                        self.file_models,
                    );
                    sub.analyze_stmts(&handler.body.body, true);
                    catch_clears = sub.clears;
                }
                let before_try = self.currently_mutated.clone();
                let mut catch_entry_mutated = before_try;
                let try_guard = in_try_finally || has_finally || has_catch;
                for s in &ts.block.body {
                    let can_throw = stmt_can_throw_ts(s);
                    let is_this_assign = stmt_is_this_field_assignment(s);
                    if can_throw {
                        catch_entry_mutated.extend(self.currently_mutated.iter().cloned());
                    }
                    self.analyze_stmt(s, try_guard);
                    // For compound statements (if/for/while/try/block) that can throw after an inner
                    // mutation, include post-statement mutated state in catch entry too; skip pure
                    // tail assignments (`this.x = val` or `this.x = await rpc()`) where RHS throws
                    // before LHS is written.
                    if can_throw && !is_this_assign && stmt_is_compound_ts(s) {
                        catch_entry_mutated.extend(self.currently_mutated.iter().cloned());
                    }
                }
                let try_after = self.currently_mutated.clone();
                let try_div = stmts_definitely_diverge(&ts.block.body);
                if let Some(handler) = &ts.handler {
                    self.currently_mutated = catch_entry_mutated;
                    for f in &catch_clears {
                        self.mutated_before_await.remove(f);
                        self.currently_mutated.remove(f);
                    }
                    let prev_in_catch = self.in_catch_handler;
                    let prev_catch_calls = std::mem::take(&mut self.active_catch_this_calls);
                    self.in_catch_handler = true;
                    self.analyze_stmts(&handler.body.body, in_try_finally || has_finally);
                    self.in_catch_handler = prev_in_catch;
                    self.active_catch_this_calls = prev_catch_calls;
                    let catch_after = self.currently_mutated.clone();
                    let catch_div = stmts_definitely_diverge(&handler.body.body);
                    self.currently_mutated = match (try_div, catch_div) {
                        (true, true) => BTreeSet::new(),
                        (true, false) => catch_after,
                        (false, true) => try_after,
                        (false, false) => try_after.union(&catch_after).cloned().collect(),
                    };
                }
                if let Some(fin) = &ts.finalizer {
                    self.analyze_stmts(&fin.body, true);
                }
            }
            Statement::ForStatement(fs) => {
                if let Some(test) = &fs.test {
                    let prev = self.in_guard;
                    self.in_guard = true;
                    self.analyze_expr(test, in_try_finally);
                    self.in_guard = prev;
                }
                self.analyze_stmt(&fs.body, in_try_finally);
            }
            Statement::ForOfStatement(fo) => {
                self.analyze_expr(&fo.right, in_try_finally);
                self.analyze_stmt(&fo.body, in_try_finally);
            }
            Statement::ForInStatement(fi) => {
                self.analyze_expr(&fi.right, in_try_finally);
                self.analyze_stmt(&fi.body, in_try_finally);
            }
            Statement::WhileStatement(ws) => {
                let prev = self.in_guard;
                self.in_guard = true;
                self.analyze_expr(&ws.test, in_try_finally);
                self.in_guard = prev;
                self.analyze_stmt(&ws.body, in_try_finally);
            }
            Statement::SwitchStatement(sw) => {
                let prev = self.in_guard;
                self.in_guard = true;
                self.analyze_expr(&sw.discriminant, in_try_finally);
                self.in_guard = prev;
                for case in &sw.cases {
                    self.analyze_stmts(&case.consequent, in_try_finally);
                }
            }
            _ => {}
        }
    }

    fn analyze_expr(&mut self, expr: &Expression<'_>, in_try_finally: bool) {
        match expr {
            Expression::AssignmentExpression(ae) => {
                let suppress_res_await = matches!(
                    &ae.left,
                    AssignmentTarget::AssignmentTargetIdentifier(id)
                        if self.result_discrim_vars.contains(id.name.as_str())
                );
                let prev_sup = self.suppress_await_throw;
                if suppress_res_await {
                    self.suppress_await_throw = true;
                }
                self.analyze_expr(&ae.right, in_try_finally);
                self.suppress_await_throw = prev_sup;
                if let Some(prop) = extract_this_assign_prop(&ae.left) {
                    let line = self.lines.line_of(ae.span.start);
                    let is_clear = match &ae.right {
                        Expression::BooleanLiteral(b) => {
                            if self.bool_initial_true.contains(&prop) {
                                b.value
                            } else {
                                !b.value
                            }
                        }
                        _ => expr_is_ts_clear(&ae.right),
                    };
                    if is_clear {
                        let is_bulk = matches!(&ae.right, Expression::NewExpression(_));
                        self.record_clear(&prop, line, in_try_finally, true, is_bulk);
                    } else {
                        if ae.operator == oxc_ast::ast::AssignmentOperator::LogicalNullish {
                            self.nullish_memoized_fields.insert(prop.clone());
                        } else {
                            self.non_nullish_assigned_fields.insert(prop.clone());
                        }
                        let is_swallowed = expr_is_swallowed_promise_chain(&ae.right);
                        if is_swallowed || expr_has_finally_self_clear(&ae.right, &prop) {
                            self.self_clearing_finally_fields.insert(prop.clone());
                        } else {
                            self.non_self_clearing_populates.insert(prop.clone());
                        }
                        if is_swallowed {
                            if self.known_fields.contains_key(&prop) {
                                self.populates.insert(prop);
                            }
                        } else {
                            self.record_populate(&prop);
                        }
                    }
                }
            }
            Expression::AwaitExpression(aw) => {
                let empty_locals = BTreeSet::new();
                let suppress_this = self.suppress_await_throw
                    || expr_is_swallowed_promise_chain(&aw.argument)
                    || expr_is_non_throwing_await_ts(
                        &aw.argument,
                        &empty_locals,
                        self.workspace_total_fns,
                    );
                let prev_sup = self.suppress_await_throw;
                self.suppress_await_throw = false;
                self.analyze_expr(&aw.argument, in_try_finally);
                self.suppress_await_throw = prev_sup;
                self.await_points += 1;
                let line = self.lines.line_of(aw.span.start);
                // `await this.handlePromise` joins/drains a tracked Promise handle (analogous to Rust `handle.await`).
                if let Some(prop) = extract_this_prop(&aw.argument)
                    && self.known_fields.get(&prop) == Some(&"handle")
                {
                    self.record_clear(&prop, line, in_try_finally, true, false);
                }
                // In JS/TS, `await` cannot be silently drop-cancelled mid-flight like Rust `select!`;
                // a `.catch(...)`-swallowed promise or Result/Exit wrapper cannot reject and skip cleanup.
                if !in_try_finally && !suppress_this && !self.currently_mutated.is_empty() {
                    for f in &self.currently_mutated {
                        self.mutated_before_await.insert(f.clone());
                    }
                    if self.first_await_hazard_line.is_none() {
                        self.first_await_hazard_line = Some(line);
                    }
                }
            }
            Expression::CallExpression(call) => {
                // Node.js `setTimeout(fn, delay).unref()` — non-ref'd one-shot timer
                if is_unrefd_set_timeout_call(&call.callee) {
                    return;
                }
                // JS runtime timer builtins
                if let Expression::Identifier(id) = &call.callee {
                    let name = id.name.as_str();
                    let line = self.lines.line_of(call.span.start);
                    if is_persistent_or_deferred_timer_call(name, call) {
                        self.armed_timer = true;
                    } else if matches!(name, "clearInterval" | "clearTimeout" | "cancelAnimationFrame") {
                        self.cleared_timer = true;
                        for arg in &call.arguments {
                            if let Some(expr_arg) = arg.as_expression() {
                                if let Some(prop) = self.extract_this_prop_v06(expr_arg) {
                                    self.record_clear(&prop, line, in_try_finally, true, true);
                                } else if let Some(vname) = extract_ts_root_ident(expr_arg)
                                    && let Some(col) = self.fetched_col_vars.get(&vname).cloned()
                                {
                                    self.effectful_removed_fields.insert(col);
                                }
                            }
                        }
                    }
                }

                // Direct `this.helper(...)` and `super.helper(...)` calls for 1-hop teardown propagation
                if let Some((obj, method)) = extract_member_call(&call.callee) {
                    let line = self.lines.line_of(call.span.start);
                    if self.v06_frontend {
                        if is_persistent_or_deferred_timer_call(method.as_str(), call) {
                            self.armed_timer = true;
                        } else if matches!(
                            method.as_str(),
                            "clearInterval" | "clearTimeout" | "cancelAnimationFrame"
                        ) {
                            self.cleared_timer = true;
                            for arg in &call.arguments {
                                if let Some(expr_arg) = arg.as_expression() {
                                    if let Some(prop) = self.extract_this_prop_v06(expr_arg) {
                                        self.record_clear(&prop, line, in_try_finally, true, true);
                                    } else if let Some(vname) = extract_ts_root_ident(expr_arg)
                                        && let Some(col) = self.fetched_col_vars.get(&vname).cloned()
                                    {
                                        self.effectful_removed_fields.insert(col);
                                    }
                                }
                            }
                        }
                    }
                    if matches!(obj, Expression::ThisExpression(_)) {
                        if self.is_react_component && method == "setState" {
                            for (k, vexpr) in extract_set_state_object_entries(call) {
                                self.analyze_expr(vexpr, in_try_finally);
                                self.record_react_state_entry_write(&k, vexpr, line, in_try_finally);
                            }
                            return;
                        }
                        self.this_calls.insert(method.clone());
                        if self.in_catch_handler {
                            self.active_catch_this_calls.insert(method.clone());
                        }
                    } else if matches!(obj, Expression::Super(_)) {
                        self.super_calls.insert(method.clone());
                    }
                    if let Some(vname) = extract_ts_root_ident(obj)
                        && let Some(col) = self.fetched_col_vars.get(&vname).cloned()
                        && (matches!(
                            method.as_str(),
                            "close" | "abort" | "destroy" | "cancel" | "dispose" | "terminate" | "kill"
                        ) || self.file_models.is_release_method(method.as_str()))
                    {
                        self.effectful_removed_fields.insert(col);
                    }
                    // Modeled module/static release call (e.g. `Fiber.interrupt(this.fiber)`, `Scope.close(this.scope, Exit.void)`)
                    if let Some(recv_ident) = extract_ts_root_ident(obj)
                        && self.file_models.is_static_release_call(&recv_ident, method.as_str())
                        && let Some(arg0) = call.arguments.first()
                        && let Some(arg_expr) = arg0.as_expression()
                        && let Some(prop) = self.extract_this_prop_v06(arg_expr)
                    {
                        self.record_clear(&prop, line, in_try_finally, true, true);
                    }
                    if let Some(prop) = self.extract_this_prop_v06(obj) {
                        for arg in &call.arguments {
                            self.analyze_arg(arg, in_try_finally);
                        }
                        match method.as_str() {
                            "set" | "add" | "push" | "unshift" => {
                                self.record_populate(&prop);
                                return;
                            }
                            "next" | "emit" if self.audit => {
                                self.record_populate(&prop);
                                return;
                            }
                            "clear" | "abort" | "close" | "cancel" | "dispose" => {
                                self.record_clear(&prop, line, in_try_finally, true, true);
                                return;
                            }
                            "complete" | "unsubscribe" | "removeAllListeners" | "destroy"
                                if self.audit =>
                            {
                                self.record_clear(&prop, line, in_try_finally, true, true);
                                return;
                            }
                            "delete" => {
                                self.record_clear(&prop, line, in_try_finally, false, false);
                                return;
                            }
                            m if self.file_models.is_release_method(m) => {
                                self.record_clear(&prop, line, in_try_finally, true, true);
                                return;
                            }
                            m if self.file_models.is_populate_method(m) => {
                                self.record_populate(&prop);
                                return;
                            }
                            _ => {
                                self.record_read(&prop);
                            }
                        }
                    }
                }

                self.analyze_expr(&call.callee, in_try_finally);
                for arg in &call.arguments {
                    self.analyze_arg(arg, in_try_finally);
                }
            }
            Expression::ChainExpression(ch) => {
                if let oxc_ast::ast::ChainElement::CallExpression(call) = &ch.expression {
                    if is_unrefd_set_timeout_call(&call.callee) {
                        return;
                    }
                    let line = self.lines.line_of(call.span.start);
                    if let Some((obj, method)) = extract_member_call(&call.callee) {
                        if matches!(obj, Expression::ThisExpression(_)) {
                            self.this_calls.insert(method.clone());
                            if self.in_catch_handler {
                                self.active_catch_this_calls.insert(method.clone());
                            }
                        } else if matches!(obj, Expression::Super(_)) {
                            self.super_calls.insert(method.clone());
                        }
                        if let Some(prop) = extract_this_prop(obj) {
                            match method.as_str() {
                                "clear" | "abort" | "close" | "cancel" | "dispose" => {
                                    self.record_clear(&prop, line, in_try_finally, true, true);
                                    return;
                                }
                                "delete" => {
                                    self.record_clear(&prop, line, in_try_finally, false, false);
                                    return;
                                }
                                m if self.file_models.is_release_method(m) => {
                                    self.record_clear(&prop, line, in_try_finally, true, true);
                                    return;
                                }
                                m if self.file_models.is_populate_method(m) => {
                                    self.record_populate(&prop);
                                    return;
                                }
                                _ => {}
                            }
                        }
                    }
                    self.analyze_expr(&call.callee, in_try_finally);
                    for arg in &call.arguments {
                        self.analyze_arg(arg, in_try_finally);
                    }
                }
            }
            Expression::StaticMemberExpression(sm) => {
                if let Some(prop) = self.extract_this_prop_v06(expr) {
                    self.record_read(&prop);
                } else {
                    self.analyze_expr(&sm.object, in_try_finally);
                }
            }
            Expression::PrivateFieldExpression(_) | Expression::ComputedMemberExpression(_) => {
                if let Some(prop) = extract_this_prop(expr) {
                    self.record_read(&prop);
                }
            }
            Expression::Identifier(id) => {
                if self.in_guard
                    && let Some(prop) = self.local_aliases.get(id.name.as_str()).cloned()
                {
                    self.record_read(&prop);
                }
            }
            Expression::LogicalExpression(le) => {
                let prev = self.in_guard;
                self.in_guard = true;
                self.analyze_expr(&le.left, in_try_finally);
                self.analyze_expr(&le.right, in_try_finally);
                self.in_guard = prev;
            }
            Expression::BinaryExpression(be) => {
                let prev = self.in_guard;
                self.in_guard = true;
                self.analyze_expr(&be.left, in_try_finally);
                self.analyze_expr(&be.right, in_try_finally);
                self.in_guard = prev;
            }
            Expression::ConditionalExpression(ce) => {
                let prev = self.in_guard;
                self.in_guard = true;
                self.analyze_expr(&ce.test, in_try_finally);
                self.in_guard = prev;
                self.analyze_expr(&ce.consequent, in_try_finally);
                self.analyze_expr(&ce.alternate, in_try_finally);
            }
            Expression::UnaryExpression(ue) => self.analyze_expr(&ue.argument, in_try_finally),
            Expression::ParenthesizedExpression(pe) => {
                self.analyze_expr(&pe.expression, in_try_finally);
            }
            Expression::SequenceExpression(se) => {
                for e in &se.expressions {
                    self.analyze_expr(e, in_try_finally);
                }
            }
            Expression::NewExpression(ne) => {
                for arg in &ne.arguments {
                    self.analyze_arg(arg, in_try_finally);
                }
                if self.v06_frontend
                    && is_sync_throwing_browser_ctor(expr)
                    && !in_try_finally
                    && !self.currently_mutated.is_empty()
                {
                    let line = self.lines.line_of(ne.span.start);
                    for f in &self.currently_mutated {
                        self.early_throw_torn_fields.insert(f.clone());
                    }
                    if self.first_throw_line.is_none() {
                        self.first_throw_line = Some(line);
                    }
                }
            }
            Expression::TSAsExpression(t) => self.analyze_expr(&t.expression, in_try_finally),
            Expression::TSNonNullExpression(t) => self.analyze_expr(&t.expression, in_try_finally),
            _ => {}
        }
    }

    fn analyze_arg(&mut self, arg: &Argument<'_>, in_try_finally: bool) {
        if let Some(e) = arg.as_expression() {
            self.analyze_expr(e, in_try_finally);
        }
    }

    fn resolve_prop<'b>(&'b self, field: &'b str) -> &'b str {
        self.prop_aliases
            .get(field)
            .map(String::as_str)
            .unwrap_or(field)
    }

    fn record_populate(&mut self, field: &str) {
        let field = self.resolve_prop(field).to_string();
        if self.known_fields.contains_key(&field) {
            self.populates.insert(field.clone());
            self.currently_mutated.insert(field);
        }
    }

    fn record_clear(
        &mut self,
        field: &str,
        line: usize,
        in_try_finally: bool,
        is_whole_release: bool,
        is_bulk_release: bool,
    ) {
        let field = self.resolve_prop(field).to_string();
        if self.known_fields.contains_key(&field) {
            self.clears.insert(field.clone());
            if is_whole_release {
                self.whole_clears.insert(field.clone());
            }
            if is_bulk_release {
                self.bulk_clears.insert(field.clone());
            }
            self.currently_mutated.remove(&field);
            if !in_try_finally && self.mutated_before_await.contains(&field) {
                self.await_cancel_torn_fields.insert(field);
                if self.first_await_hazard_line.is_none() {
                    self.first_await_hazard_line = Some(line);
                }
            }
        }
    }

    fn extract_this_prop_v06(&self, expr: &Expression<'_>) -> Option<String> {
        if self.is_react_component
            && let Some(p) = extract_react_this_state_prop(expr)
        {
            return Some(p);
        }
        extract_this_prop(expr)
    }

    fn record_react_state_entry_write(
        &mut self,
        prop: &str,
        val_expr: &Expression<'_>,
        line: usize,
        in_try_finally: bool,
    ) {
        let is_clear = match val_expr {
            Expression::BooleanLiteral(b) => {
                if self.bool_initial_true.contains(prop) {
                    b.value
                } else {
                    !b.value
                }
            }
            _ => expr_is_ts_clear(val_expr),
        };
        if is_clear {
            let is_bulk = matches!(val_expr, Expression::NewExpression(_));
            self.record_clear(prop, line, in_try_finally, true, is_bulk);
        } else {
            self.record_populate(prop);
        }
    }

    fn record_read(&mut self, field: &str) {
        let field = self.resolve_prop(field).to_string();
        if self.known_fields.contains_key(&field) {
            self.reads.insert(field.clone());
            if self.in_guard {
                self.guards.insert(field);
            }
        }
    }
}

pub(crate) fn extract_react_this_state_prop(expr: &Expression<'_>) -> Option<String> {
    match expr {
        Expression::StaticMemberExpression(sm) => {
            if let Expression::StaticMemberExpression(inner) = &sm.object
                && matches!(inner.object, Expression::ThisExpression(_))
                && inner.property.name == "state"
            {
                return Some(sm.property.name.as_str().to_string());
            }
            None
        }
        Expression::TSNonNullExpression(t) => extract_react_this_state_prop(&t.expression),
        Expression::ParenthesizedExpression(p) => extract_react_this_state_prop(&p.expression),
        _ => None,
    }
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name.as_str())),
        PropertyKey::StaticMemberExpression(sm) => {
            if let Expression::Identifier(obj) = &sm.object {
                Some(format!("[{}.{}]", obj.name.as_str(), sm.property.name.as_str()))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn extract_ts_col_get(expr: &Expression<'_>) -> Option<String> {
    if let Expression::CallExpression(call) = expr
        && let Some((obj, method)) = extract_member_call(&call.callee)
        && method == "get"
    {
        return extract_this_prop(obj);
    }
    None
}

fn extract_ts_root_ident(expr: &Expression<'_>) -> Option<String> {
    match expr {
        Expression::Identifier(id) => Some(id.name.as_str().to_string()),
        Expression::StaticMemberExpression(sm) => extract_ts_root_ident(&sm.object),
        Expression::TSNonNullExpression(t) => extract_ts_root_ident(&t.expression),
        Expression::ParenthesizedExpression(p) => extract_ts_root_ident(&p.expression),
        _ => None,
    }
}

/// Pure data-flow analyzer for JS/TS closure & async-generator local-variable implicit FSMs
/// (zero wordlists!): finds ≥2 local `let` boolean/nullable/collection flags that are both
/// mutated after declaration AND used in a control-flow guard, where at least one is mutated
/// inside a nested callback/closure OR across an `await`/`yield` suspension point.
fn analyze_ts_closure_local_fsm(stmts: &[Statement<'_>]) -> Vec<String> {
    let mut analyzer = TsClosureFsmAnalyzer::default();
    analyzer.collect_top_locals(stmts);
    if analyzer.locals.len() < 2 {
        return Vec::new();
    }
    analyzer.walk_stmts(stmts, false, false);
    let active: Vec<String> = analyzer
        .locals
        .iter()
        .filter(|(name, _)| analyzer.mutated.contains(*name) && analyzer.guarded.contains(*name))
        .map(|(name, kind)| format!("{name}:{kind}"))
        .collect();
    let has_async_or_closure_mutation = analyzer.locals.keys().any(|name| {
        analyzer.mutated.contains(name)
            && analyzer.guarded.contains(name)
            && analyzer.async_or_closure_mutated.contains(name)
    });
    if active.len() >= 2 && has_async_or_closure_mutation {
        active
    } else {
        Vec::new()
    }
}

#[derive(Default)]
struct TsClosureFsmAnalyzer {
    locals: BTreeMap<String, &'static str>,
    mutated: BTreeSet<String>,
    guarded: BTreeSet<String>,
    async_or_closure_mutated: BTreeSet<String>,
    seen_suspend: bool,
}

impl TsClosureFsmAnalyzer {
    fn collect_top_locals(&mut self, stmts: &[Statement<'_>]) {
        for stmt in stmts {
            match stmt {
                Statement::VariableDeclaration(vd)
                    if vd.kind == oxc_ast::ast::VariableDeclarationKind::Let =>
                {
                    for decl in &vd.declarations {
                        if let oxc_ast::ast::BindingPattern::BindingIdentifier(bi) = &decl.id
                            && let Some(init) = &decl.init
                        {
                            let ty = infer_ts_expr_type(init);
                            if let Some(kind) = classify_ts_type(&ty)
                                && matches!(kind, "bool" | "option" | "collection" | "handle")
                            {
                                self.locals.insert(bi.name.as_str().to_string(), kind);
                            }
                        }
                    }
                }
                Statement::BlockStatement(b) => self.collect_top_locals(&b.body),
                Statement::TryStatement(ts) => self.collect_top_locals(&ts.block.body),
                _ => {}
            }
        }
    }

    fn walk_stmts(&mut self, stmts: &[Statement<'_>], in_closure: bool, in_guard: bool) {
        for stmt in stmts {
            self.walk_stmt(stmt, in_closure, in_guard);
        }
    }

    fn walk_stmt(&mut self, stmt: &Statement<'_>, in_closure: bool, in_guard: bool) {
        match stmt {
            Statement::BlockStatement(b) => self.walk_stmts(&b.body, in_closure, in_guard),
            Statement::ExpressionStatement(es) => {
                self.walk_expr(&es.expression, in_closure, in_guard)
            }
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init {
                        self.walk_expr(init, in_closure, in_guard);
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    self.walk_stmts(&body.statements, true, false);
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    self.walk_expr(arg, in_closure, false);
                }
            }
            Statement::ThrowStatement(t) => self.walk_expr(&t.argument, in_closure, false),
            Statement::IfStatement(ifs) => {
                self.walk_expr(&ifs.test, in_closure, true);
                self.walk_stmt(&ifs.consequent, in_closure, false);
                if let Some(alt) = &ifs.alternate {
                    self.walk_stmt(alt, in_closure, false);
                }
            }
            Statement::WhileStatement(ws) => {
                self.walk_expr(&ws.test, in_closure, true);
                self.walk_stmt(&ws.body, in_closure, false);
            }
            Statement::ForStatement(fs) => {
                if let Some(test) = &fs.test {
                    self.walk_expr(test, in_closure, true);
                }
                self.walk_stmt(&fs.body, in_closure, false);
            }
            Statement::ForOfStatement(fo) => {
                if fo.r#await {
                    self.seen_suspend = true;
                }
                self.walk_expr(&fo.right, in_closure, false);
                self.walk_stmt(&fo.body, in_closure, false);
            }
            Statement::ForInStatement(fi) => {
                self.walk_expr(&fi.right, in_closure, false);
                self.walk_stmt(&fi.body, in_closure, false);
            }
            Statement::TryStatement(ts) => {
                self.walk_stmts(&ts.block.body, in_closure, false);
                if let Some(h) = &ts.handler {
                    self.walk_stmts(&h.body.body, in_closure, false);
                }
                if let Some(f) = &ts.finalizer {
                    self.walk_stmts(&f.body, in_closure, false);
                }
            }
            Statement::SwitchStatement(sw) => {
                self.walk_expr(&sw.discriminant, in_closure, true);
                for c in &sw.cases {
                    self.walk_stmts(&c.consequent, in_closure, false);
                }
            }
            _ => {}
        }
    }

    fn walk_expr(&mut self, expr: &Expression<'_>, in_closure: bool, in_guard: bool) {
        match expr {
            Expression::AssignmentExpression(ae) => {
                self.walk_expr(&ae.right, in_closure, false);
                if let AssignmentTarget::AssignmentTargetIdentifier(id) = &ae.left {
                    let name = id.name.as_str();
                    if self.locals.contains_key(name) {
                        self.mutated.insert(name.to_string());
                        if in_closure || self.seen_suspend {
                            self.async_or_closure_mutated.insert(name.to_string());
                        }
                    }
                }
            }
            Expression::AwaitExpression(aw) => {
                self.walk_expr(&aw.argument, in_closure, false);
                self.seen_suspend = true;
            }
            Expression::YieldExpression(y) => {
                if let Some(arg) = &y.argument {
                    self.walk_expr(arg, in_closure, false);
                }
                self.seen_suspend = true;
            }
            Expression::ArrowFunctionExpression(af) => match &af.body {
                oxc_ast::ast::ArrowFunctionBody::FunctionBody(fb) => {
                    self.walk_stmts(&fb.statements, true, false);
                }
                other => {
                    if let Some(expr) = other.as_expression() {
                        self.walk_expr(expr, true, false);
                    }
                }
            },
            Expression::FunctionExpression(fe) => {
                if let Some(body) = &fe.body {
                    self.walk_stmts(&body.statements, true, false);
                }
            }
            Expression::Identifier(id) => {
                let name = id.name.as_str();
                if in_guard && self.locals.contains_key(name) {
                    self.guarded.insert(name.to_string());
                }
            }
            Expression::CallExpression(call) => {
                if let Some((obj, method)) = extract_member_call(&call.callee)
                    && let Expression::Identifier(id) = obj
                    && self.locals.contains_key(id.name.as_str())
                    && matches!(method.as_str(), "set" | "add" | "delete" | "clear" | "push")
                {
                    let name = id.name.as_str().to_string();
                    self.mutated.insert(name.clone());
                    if in_closure || self.seen_suspend {
                        self.async_or_closure_mutated.insert(name);
                    }
                }
                self.walk_expr(&call.callee, in_closure, false);
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.walk_expr(e, in_closure, false);
                    }
                }
            }
            Expression::LogicalExpression(le) => {
                self.walk_expr(&le.left, in_closure, true);
                self.walk_expr(&le.right, in_closure, true);
            }
            Expression::BinaryExpression(be) => {
                self.walk_expr(&be.left, in_closure, true);
                self.walk_expr(&be.right, in_closure, true);
            }
            Expression::ConditionalExpression(ce) => {
                self.walk_expr(&ce.test, in_closure, true);
                self.walk_expr(&ce.consequent, in_closure, false);
                self.walk_expr(&ce.alternate, in_closure, false);
            }
            Expression::UnaryExpression(ue) => self.walk_expr(&ue.argument, in_closure, in_guard),
            Expression::ParenthesizedExpression(pe) => {
                self.walk_expr(&pe.expression, in_closure, in_guard)
            }
            Expression::SequenceExpression(se) => {
                for e in &se.expressions {
                    self.walk_expr(e, in_closure, in_guard);
                }
            }
            Expression::NewExpression(ne) => {
                for arg in &ne.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.walk_expr(e, in_closure, false);
                    }
                }
            }
            Expression::TSAsExpression(t) => self.walk_expr(&t.expression, in_closure, in_guard),
            Expression::TSNonNullExpression(t) => {
                self.walk_expr(&t.expression, in_closure, in_guard)
            }
            _ => {}
        }
    }
}

fn extract_this_assign_prop(target: &AssignmentTarget<'_>) -> Option<String> {
    match target {
        AssignmentTarget::StaticMemberExpression(sm) => {
            if matches!(sm.object, Expression::ThisExpression(_)) {
                Some(sm.property.name.as_str().to_string())
            } else {
                None
            }
        }
        AssignmentTarget::PrivateFieldExpression(pf) => {
            if matches!(pf.object, Expression::ThisExpression(_)) {
                Some(format!("#{}", pf.field.name.as_str()))
            } else {
                None
            }
        }
        AssignmentTarget::ComputedMemberExpression(cm) => {
            if matches!(cm.object, Expression::ThisExpression(_))
                && let Expression::Identifier(id) = &cm.expression
            {
                Some(format!("[{}]", id.name.as_str()))
            } else {
                None
            }
        }
        AssignmentTarget::TSAsExpression(t) => match &t.expression {
            Expression::StaticMemberExpression(sm)
                if matches!(sm.object, Expression::ThisExpression(_)) =>
            {
                Some(sm.property.name.as_str().to_string())
            }
            _ => None,
        },
        _ => None,
    }
}

fn extract_this_prop(expr: &Expression<'_>) -> Option<String> {
    match expr {
        Expression::StaticMemberExpression(sm)
            if matches!(sm.object, Expression::ThisExpression(_)) =>
        {
            Some(sm.property.name.as_str().to_string())
        }
        Expression::PrivateFieldExpression(pf)
            if matches!(pf.object, Expression::ThisExpression(_)) =>
        {
            Some(format!("#{}", pf.field.name.as_str()))
        }
        Expression::ComputedMemberExpression(cm)
            if matches!(cm.object, Expression::ThisExpression(_)) =>
        {
            if let Expression::Identifier(id) = &cm.expression {
                Some(format!("[{}]", id.name.as_str()))
            } else {
                None
            }
        }
        Expression::TSNonNullExpression(t) => extract_this_prop(&t.expression),
        Expression::ParenthesizedExpression(p) => extract_this_prop(&p.expression),
        _ => None,
    }
}

fn extract_member_call<'a>(callee: &'a Expression<'a>) -> Option<(&'a Expression<'a>, String)> {
    match callee {
        Expression::StaticMemberExpression(sm) => {
            Some((&sm.object, sm.property.name.as_str().to_string()))
        }
        Expression::PrivateFieldExpression(pf) => {
            Some((&pf.object, format!("#{}", pf.field.name.as_str())))
        }
        Expression::ChainExpression(ch) => match &ch.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(sm) => {
                Some((&sm.object, sm.property.name.as_str().to_string()))
            }
            oxc_ast::ast::ChainElement::PrivateFieldExpression(pf) => {
                Some((&pf.object, format!("#{}", pf.field.name.as_str())))
            }
            _ => None,
        },
        _ => None,
    }
}

fn stmt_is_compound_ts(stmt: &Statement<'_>) -> bool {
    matches!(
        stmt,
        Statement::BlockStatement(_)
            | Statement::IfStatement(_)
            | Statement::ForStatement(_)
            | Statement::ForOfStatement(_)
            | Statement::ForInStatement(_)
            | Statement::WhileStatement(_)
            | Statement::DoWhileStatement(_)
            | Statement::SwitchStatement(_)
            | Statement::TryStatement(_)
    )
}

fn stmt_is_this_field_assignment(stmt: &Statement<'_>) -> bool {
    let Statement::ExpressionStatement(es) = stmt else {
        return false;
    };
    let Expression::AssignmentExpression(ae) = &es.expression else {
        return false;
    };
    extract_this_assign_prop(&ae.left).is_some()
}

fn stmt_can_throw_ts(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ThrowStatement(_) => true,
        Statement::ExpressionStatement(es) => expr_can_throw_ts(&es.expression),
        Statement::VariableDeclaration(vd) => vd
            .declarations
            .iter()
            .any(|d| d.init.as_ref().is_some_and(expr_can_throw_ts)),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(expr_can_throw_ts),
        Statement::BlockStatement(b) => b.body.iter().any(stmt_can_throw_ts),
        Statement::IfStatement(ifs) => {
            expr_can_throw_ts(&ifs.test)
                || stmt_can_throw_ts(&ifs.consequent)
                || ifs.alternate.as_ref().is_some_and(stmt_can_throw_ts)
        }
        Statement::ForStatement(fs) => {
            fs.test.as_ref().is_some_and(expr_can_throw_ts) || stmt_can_throw_ts(&fs.body)
        }
        Statement::ForOfStatement(fo) => {
            expr_can_throw_ts(&fo.right) || stmt_can_throw_ts(&fo.body)
        }
        Statement::ForInStatement(fi) => {
            expr_can_throw_ts(&fi.right) || stmt_can_throw_ts(&fi.body)
        }
        Statement::WhileStatement(ws) => {
            expr_can_throw_ts(&ws.test) || stmt_can_throw_ts(&ws.body)
        }
        Statement::DoWhileStatement(dw) => {
            expr_can_throw_ts(&dw.test) || stmt_can_throw_ts(&dw.body)
        }
        Statement::SwitchStatement(sw) => {
            expr_can_throw_ts(&sw.discriminant)
                || sw
                    .cases
                    .iter()
                    .any(|c| c.consequent.iter().any(stmt_can_throw_ts))
        }
        Statement::TryStatement(ts) => {
            ts.block.body.iter().any(stmt_can_throw_ts)
                || ts
                    .handler
                    .as_ref()
                    .is_some_and(|h| h.body.body.iter().any(stmt_can_throw_ts))
                || ts
                    .finalizer
                    .as_ref()
                    .is_some_and(|f| f.body.iter().any(stmt_can_throw_ts))
        }
        _ => false,
    }
}

fn expr_can_throw_ts(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::CallExpression(_)
        | Expression::NewExpression(_)
        | Expression::AwaitExpression(_)
        | Expression::TaggedTemplateExpression(_)
        | Expression::ChainExpression(_) => true,
        Expression::AssignmentExpression(ae) => expr_can_throw_ts(&ae.right),
        Expression::BinaryExpression(be) => {
            expr_can_throw_ts(&be.left) || expr_can_throw_ts(&be.right)
        }
        Expression::LogicalExpression(le) => {
            expr_can_throw_ts(&le.left) || expr_can_throw_ts(&le.right)
        }
        Expression::ConditionalExpression(ce) => {
            expr_can_throw_ts(&ce.test)
                || expr_can_throw_ts(&ce.consequent)
                || expr_can_throw_ts(&ce.alternate)
        }
        Expression::UnaryExpression(ue) => expr_can_throw_ts(&ue.argument),
        Expression::ParenthesizedExpression(pe) => expr_can_throw_ts(&pe.expression),
        Expression::SequenceExpression(se) => se.expressions.iter().any(expr_can_throw_ts),
        Expression::TSAsExpression(t) => expr_can_throw_ts(&t.expression),
        Expression::TSNonNullExpression(t) => expr_can_throw_ts(&t.expression),
        _ => false,
    }
}

/// Pure AST check: RHS is a `.catch(...)`-swallowed promise chain (e.g. `promise.catch(() => undefined)`).
fn expr_is_swallowed_promise_chain(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::ParenthesizedExpression(pe) => expr_is_swallowed_promise_chain(&pe.expression),
        Expression::TSAsExpression(t) => expr_is_swallowed_promise_chain(&t.expression),
        Expression::CallExpression(call) => {
            extract_member_call(&call.callee).is_some_and(|(_, m)| m == "catch")
        }
        _ => false,
    }
}

/// Pure AST check: RHS is a single-flight Promise chain ending in `.finally(() => { this.<prop> = undefined | null })`.
fn expr_has_finally_self_clear(expr: &Expression<'_>, prop: &str) -> bool {
    match expr {
        Expression::ParenthesizedExpression(pe) => expr_has_finally_self_clear(&pe.expression, prop),
        Expression::TSAsExpression(t) => expr_has_finally_self_clear(&t.expression, prop),
        Expression::CallExpression(call) => {
            if let Some((obj, method)) = extract_member_call(&call.callee) {
                if method == "finally"
                    && call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|cb| {
                        callback_clears_this_prop(cb, prop)
                    })
                {
                    return true;
                }
                return expr_has_finally_self_clear(obj, prop);
            }
            false
        }
        _ => false,
    }
}

fn callback_clears_this_prop(expr: &Expression<'_>, prop: &str) -> bool {
    match expr {
        Expression::ArrowFunctionExpression(af) => match &af.body {
            oxc_ast::ast::ArrowFunctionBody::FunctionBody(fb) => {
                fb.statements.iter().any(|s| stmt_clears_this_prop(s, prop))
            }
            other => other
                .as_expression()
                .is_some_and(|e| expr_clears_this_prop(e, prop)),
        },
        Expression::FunctionExpression(fe) => fe
            .body
            .as_ref()
            .is_some_and(|b| b.statements.iter().any(|s| stmt_clears_this_prop(s, prop))),
        Expression::ParenthesizedExpression(pe) => callback_clears_this_prop(&pe.expression, prop),
        _ => false,
    }
}

fn stmt_clears_this_prop(stmt: &Statement<'_>, prop: &str) -> bool {
    match stmt {
        Statement::ExpressionStatement(es) => expr_clears_this_prop(&es.expression, prop),
        Statement::ReturnStatement(r) => r
            .argument
            .as_ref()
            .is_some_and(|e| expr_clears_this_prop(e, prop)),
        Statement::BlockStatement(b) => b.body.iter().any(|s| stmt_clears_this_prop(s, prop)),
        Statement::IfStatement(ifs) => {
            stmt_clears_this_prop(&ifs.consequent, prop)
                || ifs
                    .alternate
                    .as_ref()
                    .is_some_and(|a| stmt_clears_this_prop(a, prop))
        }
        _ => false,
    }
}

fn expr_clears_this_prop(expr: &Expression<'_>, prop: &str) -> bool {
    match expr {
        Expression::AssignmentExpression(ae) => {
            extract_this_assign_prop(&ae.left).as_deref() == Some(prop)
                && expr_is_ts_clear(&ae.right)
        }
        Expression::ParenthesizedExpression(pe) => expr_clears_this_prop(&pe.expression, prop),
        Expression::SequenceExpression(se) => {
            se.expressions.iter().any(|e| expr_clears_this_prop(e, prop))
        }
        _ => false,
    }
}

fn expr_is_ts_clear(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::BooleanLiteral(b) => !b.value,
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name.as_str() == "undefined",
        Expression::NewExpression(ne) => {
            if let Expression::Identifier(id) = &ne.callee {
                matches!(id.name.as_str(), "Map" | "Set") && ne.arguments.is_empty()
            } else {
                false
            }
        }
        _ => false,
    }
}

fn summarize_ts_type(ty: &TSType<'_>, src: &str) -> String {
    let sp = ty.span();
    let start = sp.start as usize;
    let end = (sp.end as usize).min(src.len());
    if start < end {
        src[start..end]
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
    } else {
        "unknown".to_string()
    }
}

fn infer_ts_expr_type(expr: &Expression<'_>) -> String {
    match expr {
        Expression::BooleanLiteral(_) => "boolean".to_string(),
        Expression::NewExpression(ne) => {
            if let Expression::Identifier(id) = &ne.callee {
                id.name.as_str().to_string()
            } else {
                "object".to_string()
            }
        }
        Expression::NullLiteral(_) => "null".to_string(),
        Expression::Identifier(id) if id.name.as_str() == "undefined" => "undefined".to_string(),
        _ => "unknown".to_string(),
    }
}

/// Pure TypeScript/JS type-constructor classifier (zero field-name inspection!).
fn classify_ts_type(ty: &str) -> Option<&'static str> {
    classify_ts_type_with_audit(ty, false)
}

fn classify_ts_type_with_audit(ty: &str, audit: bool) -> Option<&'static str> {
    let lower_ty = ty.to_ascii_lowercase();
    if lower_ty.contains("=>")
        || lower_ty == "number"
        || lower_ty == "string"
        || lower_ty == "number | undefined"
        || lower_ty == "number | null"
        || lower_ty == "string | undefined"
        || lower_ty == "string | null"
    {
        return None;
    }

    if lower_ty == "boolean" || lower_ty == "boolean | undefined" {
        return Some("bool");
    }
    if lower_ty.contains("setinterval")
        || lower_ty.contains("settimeout")
        || lower_ty.contains("nodejs.timeout")
        || lower_ty.contains("timeout")
        || lower_ty.contains("timer")
    {
        return Some("timer");
    }
    if lower_ty.starts_with("map<")
        || lower_ty == "map"
        || lower_ty.starts_with("set<")
        || lower_ty == "set"
        || (audit
            && (lower_ty.starts_with("weakmap")
                || lower_ty.starts_with("weakset")))
    {
        return Some("collection");
    }
    if lower_ty.contains("abortcontroller")
        || lower_ty.contains("websocket")
        || lower_ty.contains("eventsource")
        || lower_ty.contains("stream")
        || lower_ty.contains("socket")
        || lower_ty.contains("childprocess")
        || lower_ty.contains("transport")
        || lower_ty.contains("watcher")
        || lower_ty.contains("subscription")
        || lower_ty.contains("disposable")
        || lower_ty.contains("promise<")
        || (audit
            && (lower_ty.contains("subject") || lower_ty.contains("eventemitter")))
    {
        return Some("handle");
    }
    if lower_ty.contains("| undefined")
        || lower_ty.contains("| null")
        || lower_ty == "null"
        || lower_ty == "undefined"
    {
        return Some("option");
    }
    None
}

// ---------------------------------------------------------------------------
// Pass E: Synchronous Re-entrant State Tear Before Resource Arming
// (`sync_reentrant_arm_after_stop`) — 100% zero-wordlist & alpha-invariant
// ---------------------------------------------------------------------------

#[derive(Default)]
struct TsMethodReentrantInfo {
    direct_this_calls: BTreeSet<String>,
    conditional_this_calls: BTreeSet<String>,
    prop_calls: BTreeSet<String>,
    direct_resource_clears: BTreeSet<String>,
}

fn detect_ts_sync_reentrant_arm_after_stop(
    file: &str,
    class_name: &str,
    lines: &LineIndex,
    class: &Class<'_>,
    known_fields: &BTreeMap<String, &'static str>,
    prop_aliases: &BTreeMap<String, String>,
    report: &mut AstScanReport,
) {
    let mut wired_callbacks: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut method_infos: BTreeMap<String, TsMethodReentrantInfo> = BTreeMap::new();

    for elem in &class.body.body {
        match elem {
            ClassElement::PropertyDefinition(pd) => {
                if let Some(prop_name) = property_key_name(&pd.key)
                    && let Some(val) = &pd.value
                {
                    let mut cbs = BTreeSet::new();
                    collect_ts_nested_this_calls_in_expr(val, false, &mut cbs);
                    if !cbs.is_empty() {
                        wired_callbacks.entry(prop_name).or_default().extend(cbs);
                    }
                }
            }
            ClassElement::MethodDefinition(md) => {
                let Some(body) = &md.value.body else {
                    continue;
                };
                collect_ts_wired_callbacks_stmts(&body.statements, &mut wired_callbacks);
                if md.kind == MethodDefinitionKind::Constructor {
                    continue;
                }
                let Some(mname) = property_key_name(&md.key) else {
                    continue;
                };
                let mut info = TsMethodReentrantInfo::default();
                collect_ts_reentrant_info_stmts(
                    &body.statements,
                    false,
                    known_fields,
                    prop_aliases,
                    &mut info,
                );
                method_infos.insert(mname, info);
            }
            _ => {}
        }
    }

    // Compute per-method re-entrant resource clears via callback or conditional branch edges.
    // Unconditional direct cleanup helpers (e.g. `this.cancel()` directly clearing `this._handle`)
    // are intentionally excluded so benign `this.cancel(); this._handle = setInterval(...)` stays silent.
    let mut reentrant_method_clears: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (mname, start_info) in &method_infos {
        let mut reachable_clears = BTreeSet::new();
        let mut visited: BTreeSet<(String, bool)> = BTreeSet::new();
        let mut queue: std::collections::VecDeque<(String, bool)> = std::collections::VecDeque::new();
        queue.push_back((mname.clone(), false));
        visited.insert((mname.clone(), false));

        while let Some((cur, crossed_reentrant)) = queue.pop_front() {
            let Some(info) = method_infos.get(&cur) else {
                continue;
            };
            if crossed_reentrant {
                for f in &info.direct_resource_clears {
                    if !start_info.direct_resource_clears.contains(f) {
                        reachable_clears.insert(f.clone());
                    }
                }
                for callee in &info.direct_this_calls {
                    if visited.insert((callee.clone(), true)) {
                        queue.push_back((callee.clone(), true));
                    }
                }
            }
            // Callback edge: `this.<prop>.<any>()` invokes callbacks wired onto `this.<prop>`
            for prop in &info.prop_calls {
                if let Some(cbs) = wired_callbacks.get(prop) {
                    for cb in cbs {
                        if visited.insert((cb.clone(), true)) {
                            queue.push_back((cb.clone(), true));
                        }
                    }
                }
            }
            // Conditional intra-class teardown call edge: `if (...) { this.stop(); }`
            for callee in &info.conditional_this_calls {
                if callee != &cur && visited.insert((callee.clone(), true)) {
                    queue.push_back((callee.clone(), true));
                }
            }
        }
        if !reachable_clears.is_empty() {
            reentrant_method_clears.insert(mname.clone(), reachable_clears);
        }
    }

    // Also compute direct `this.<prop>.<any>()` callback clears
    let mut reentrant_prop_clears: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (prop, cbs) in &wired_callbacks {
        let mut reachable_clears = BTreeSet::new();
        let mut visited: BTreeSet<String> = BTreeSet::new();
        let mut queue: std::collections::VecDeque<String> = std::collections::VecDeque::new();
        for cb in cbs {
            if visited.insert(cb.clone()) {
                queue.push_back(cb.clone());
            }
        }
        while let Some(cur) = queue.pop_front() {
            let Some(info) = method_infos.get(&cur) else {
                continue;
            };
            reachable_clears.extend(info.direct_resource_clears.iter().cloned());
            for callee in &info.direct_this_calls {
                if visited.insert(callee.clone()) {
                    queue.push_back(callee.clone());
                }
            }
            for callee in &info.conditional_this_calls {
                if visited.insert(callee.clone()) {
                    queue.push_back(callee.clone());
                }
            }
        }
        if !reachable_clears.is_empty() {
            reentrant_prop_clears.insert(prop.clone(), reachable_clears);
        }
    }

    if reentrant_method_clears.is_empty() && reentrant_prop_clears.is_empty() {
        return;
    }

    for elem in &class.body.body {
        let ClassElement::MethodDefinition(md) = elem else {
            continue;
        };
        if md.kind == MethodDefinitionKind::Constructor {
            continue;
        }
        let Some(mname) = property_key_name(&md.key) else {
            continue;
        };
        let Some(body) = &md.value.body else {
            continue;
        };
        let is_private_method = mname.starts_with('#')
            || matches!(
                md.accessibility,
                Some(oxc_ast::ast::TSAccessibility::Private | oxc_ast::ast::TSAccessibility::Protected)
            );
        let method_scope = if is_private_method {
            "internal_only"
        } else {
            "public"
        };
        let mut emitted: BTreeSet<(usize, String)> = BTreeSet::new();
        scan_ts_block_reentrant_arm(
            &body.statements,
            file,
            class_name,
            &mname,
            method_scope,
            lines,
            prop_aliases,
            &reentrant_method_clears,
            &reentrant_prop_clears,
            &mut emitted,
            report,
        );
    }
}

fn collect_ts_wired_callbacks_stmts(
    stmts: &[Statement<'_>],
    wired: &mut BTreeMap<String, BTreeSet<String>>,
) {
    for stmt in stmts {
        match stmt {
            Statement::BlockStatement(b) => collect_ts_wired_callbacks_stmts(&b.body, wired),
            Statement::ExpressionStatement(es) => {
                collect_ts_wired_callbacks_expr(&es.expression, wired)
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        collect_ts_wired_callbacks_expr(init, wired);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    collect_ts_wired_callbacks_expr(arg, wired);
                }
            }
            Statement::IfStatement(ifs) => {
                collect_ts_wired_callbacks_stmts(std::slice::from_ref(&ifs.consequent), wired);
                if let Some(alt) = &ifs.alternate {
                    collect_ts_wired_callbacks_stmts(std::slice::from_ref(alt), wired);
                }
            }
            Statement::TryStatement(ts) => {
                collect_ts_wired_callbacks_stmts(&ts.block.body, wired);
                if let Some(h) = &ts.handler {
                    collect_ts_wired_callbacks_stmts(&h.body.body, wired);
                }
                if let Some(f) = &ts.finalizer {
                    collect_ts_wired_callbacks_stmts(&f.body, wired);
                }
            }
            _ => {}
        }
    }
}

fn collect_ts_wired_callbacks_expr(
    expr: &Expression<'_>,
    wired: &mut BTreeMap<String, BTreeSet<String>>,
) {
    match expr {
        Expression::AssignmentExpression(ae) => {
            if let Some(prop) = extract_this_assign_prop(&ae.left) {
                let mut cbs = BTreeSet::new();
                collect_ts_nested_this_calls_in_expr(&ae.right, false, &mut cbs);
                if !cbs.is_empty() {
                    wired.entry(prop).or_default().extend(cbs);
                }
            }
            collect_ts_wired_callbacks_expr(&ae.right, wired);
        }
        Expression::CallExpression(call) => {
            if let Some((obj, _)) = extract_member_call(&call.callee)
                && let Some(prop) = extract_this_prop(obj)
            {
                let mut cbs = BTreeSet::new();
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        collect_ts_nested_this_calls_in_expr(e, false, &mut cbs);
                    }
                }
                if !cbs.is_empty() {
                    wired.entry(prop).or_default().extend(cbs);
                }
            }
        }
        Expression::ParenthesizedExpression(p) => {
            collect_ts_wired_callbacks_expr(&p.expression, wired)
        }
        Expression::UnaryExpression(u) => collect_ts_wired_callbacks_expr(&u.argument, wired),
        Expression::AwaitExpression(a) => collect_ts_wired_callbacks_expr(&a.argument, wired),
        _ => {}
    }
}

fn collect_ts_nested_this_calls_in_expr(
    expr: &Expression<'_>,
    in_closure: bool,
    out: &mut BTreeSet<String>,
) {
    match expr {
        Expression::ArrowFunctionExpression(af) => match &af.body {
            oxc_ast::ast::ArrowFunctionBody::FunctionBody(fb) => {
                collect_ts_nested_this_calls_stmts(&fb.statements, out);
            }
            other => {
                if let Some(e) = other.as_expression() {
                    collect_ts_nested_this_calls_in_expr(e, true, out);
                }
            }
        },
        Expression::FunctionExpression(fe) => {
            if let Some(b) = &fe.body {
                collect_ts_nested_this_calls_stmts(&b.statements, out);
            }
        }
        Expression::CallExpression(call) => {
            if in_closure
                && let Some((obj, method)) = extract_member_call(&call.callee)
                && matches!(obj, Expression::ThisExpression(_))
            {
                out.insert(method);
            }
            collect_ts_nested_this_calls_in_expr(&call.callee, in_closure, out);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_ts_nested_this_calls_in_expr(e, in_closure, out);
                }
            }
        }
        Expression::ChainExpression(ch) => {
            if let oxc_ast::ast::ChainElement::CallExpression(call) = &ch.expression {
                if in_closure
                    && let Some((obj, method)) = extract_member_call(&call.callee)
                    && matches!(obj, Expression::ThisExpression(_))
                {
                    out.insert(method);
                }
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        collect_ts_nested_this_calls_in_expr(e, in_closure, out);
                    }
                }
            }
        }
        Expression::NewExpression(ne) => {
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_ts_nested_this_calls_in_expr(e, in_closure, out);
                }
            }
        }
        Expression::ObjectExpression(oe) => {
            for prop in &oe.properties {
                if let oxc_ast::ast::ObjectPropertyKind::ObjectProperty(op) = prop {
                    collect_ts_nested_this_calls_in_expr(&op.value, in_closure, out);
                }
            }
        }
        Expression::ArrayExpression(ae) => {
            for elem in &ae.elements {
                if let Some(e) = elem.as_expression() {
                    collect_ts_nested_this_calls_in_expr(e, in_closure, out);
                }
            }
        }
        Expression::ParenthesizedExpression(p) => {
            collect_ts_nested_this_calls_in_expr(&p.expression, in_closure, out)
        }
        Expression::UnaryExpression(u) => {
            collect_ts_nested_this_calls_in_expr(&u.argument, in_closure, out)
        }
        Expression::AwaitExpression(a) => {
            collect_ts_nested_this_calls_in_expr(&a.argument, in_closure, out)
        }
        Expression::ConditionalExpression(c) => {
            collect_ts_nested_this_calls_in_expr(&c.consequent, in_closure, out);
            collect_ts_nested_this_calls_in_expr(&c.alternate, in_closure, out);
        }
        Expression::LogicalExpression(l) => {
            collect_ts_nested_this_calls_in_expr(&l.left, in_closure, out);
            collect_ts_nested_this_calls_in_expr(&l.right, in_closure, out);
        }
        Expression::TSAsExpression(a) => {
            collect_ts_nested_this_calls_in_expr(&a.expression, in_closure, out)
        }
        _ => {}
    }
}

fn collect_ts_nested_this_calls_stmts(stmts: &[Statement<'_>], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            Statement::BlockStatement(b) => collect_ts_nested_this_calls_stmts(&b.body, out),
            Statement::ExpressionStatement(es) => {
                collect_ts_nested_this_calls_in_expr(&es.expression, true, out)
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    collect_ts_nested_this_calls_in_expr(arg, true, out);
                }
            }
            Statement::IfStatement(ifs) => {
                collect_ts_nested_this_calls_stmts(std::slice::from_ref(&ifs.consequent), out);
                if let Some(alt) = &ifs.alternate {
                    collect_ts_nested_this_calls_stmts(std::slice::from_ref(alt), out);
                }
            }
            Statement::TryStatement(ts) => {
                collect_ts_nested_this_calls_stmts(&ts.block.body, out);
                if let Some(h) = &ts.handler {
                    collect_ts_nested_this_calls_stmts(&h.body.body, out);
                }
                if let Some(f) = &ts.finalizer {
                    collect_ts_nested_this_calls_stmts(&f.body, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_ts_reentrant_info_stmts(
    stmts: &[Statement<'_>],
    in_cond: bool,
    known_fields: &BTreeMap<String, &'static str>,
    prop_aliases: &BTreeMap<String, String>,
    info: &mut TsMethodReentrantInfo,
) {
    for stmt in stmts {
        match stmt {
            Statement::BlockStatement(b) => {
                collect_ts_reentrant_info_stmts(&b.body, in_cond, known_fields, prop_aliases, info)
            }
            Statement::ExpressionStatement(es) => collect_ts_reentrant_info_expr(
                &es.expression,
                in_cond,
                known_fields,
                prop_aliases,
                info,
            ),
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        collect_ts_reentrant_info_expr(
                            init,
                            in_cond,
                            known_fields,
                            prop_aliases,
                            info,
                        );
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    collect_ts_reentrant_info_expr(arg, in_cond, known_fields, prop_aliases, info);
                }
            }
            Statement::IfStatement(ifs) => {
                collect_ts_reentrant_info_stmts(
                    std::slice::from_ref(&ifs.consequent),
                    true,
                    known_fields,
                    prop_aliases,
                    info,
                );
                if let Some(alt) = &ifs.alternate {
                    collect_ts_reentrant_info_stmts(
                        std::slice::from_ref(alt),
                        true,
                        known_fields,
                        prop_aliases,
                        info,
                    );
                }
            }
            Statement::SwitchStatement(sw) => {
                for c in &sw.cases {
                    collect_ts_reentrant_info_stmts(
                        &c.consequent,
                        true,
                        known_fields,
                        prop_aliases,
                        info,
                    );
                }
            }
            Statement::TryStatement(ts) => {
                collect_ts_reentrant_info_stmts(
                    &ts.block.body,
                    in_cond,
                    known_fields,
                    prop_aliases,
                    info,
                );
                if let Some(h) = &ts.handler {
                    collect_ts_reentrant_info_stmts(
                        &h.body.body,
                        true,
                        known_fields,
                        prop_aliases,
                        info,
                    );
                }
                if let Some(f) = &ts.finalizer {
                    collect_ts_reentrant_info_stmts(
                        &f.body,
                        in_cond,
                        known_fields,
                        prop_aliases,
                        info,
                    );
                }
            }
            _ => {}
        }
    }
}

fn is_resource_field_kind(kind: &str) -> bool {
    matches!(kind, "timer" | "handle" | "collection" | "option")
}

fn collect_ts_reentrant_info_expr(
    expr: &Expression<'_>,
    in_cond: bool,
    known_fields: &BTreeMap<String, &'static str>,
    prop_aliases: &BTreeMap<String, String>,
    info: &mut TsMethodReentrantInfo,
) {
    match expr {
        Expression::AssignmentExpression(ae) => {
            if let Some(raw_prop) = extract_this_assign_prop(&ae.left) {
                let prop = prop_aliases
                    .get(&raw_prop)
                    .cloned()
                    .unwrap_or(raw_prop);
                if expr_is_ts_clear(&ae.right)
                    && known_fields
                        .get(&prop)
                        .is_some_and(|k| is_resource_field_kind(k))
                {
                    info.direct_resource_clears.insert(prop);
                }
            }
            collect_ts_reentrant_info_expr(&ae.right, in_cond, known_fields, prop_aliases, info);
        }
        Expression::CallExpression(call) => {
            if let Expression::Identifier(id) = &call.callee
                && matches!(
                    id.name.as_str(),
                    "clearInterval" | "clearTimeout" | "cancelAnimationFrame"
                )
            {
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression()
                        && let Some(raw_prop) = extract_this_prop(e)
                    {
                        let prop = prop_aliases
                            .get(&raw_prop)
                            .cloned()
                            .unwrap_or(raw_prop);
                        info.direct_resource_clears.insert(prop);
                    }
                }
            }
            if let Some((obj, method)) = extract_member_call(&call.callee) {
                if matches!(obj, Expression::ThisExpression(_)) {
                    if in_cond {
                        info.conditional_this_calls.insert(method);
                    } else {
                        info.direct_this_calls.insert(method);
                    }
                } else if let Some(raw_prop) = extract_this_prop(obj) {
                    let prop = prop_aliases
                        .get(&raw_prop)
                        .cloned()
                        .unwrap_or(raw_prop);
                    if matches!(method.as_str(), "clear" | "abort" | "close" | "cancel" | "dispose")
                    {
                        info.direct_resource_clears.insert(prop.clone());
                    }
                    info.prop_calls.insert(prop);
                }
            }
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_ts_reentrant_info_expr(e, in_cond, known_fields, prop_aliases, info);
                }
            }
        }
        Expression::ChainExpression(ch) => {
            if let oxc_ast::ast::ChainElement::CallExpression(call) = &ch.expression
                && let Some((obj, method)) = extract_member_call(&call.callee)
            {
                if matches!(obj, Expression::ThisExpression(_)) {
                    if in_cond {
                        info.conditional_this_calls.insert(method);
                    } else {
                        info.direct_this_calls.insert(method);
                    }
                } else if let Some(raw_prop) = extract_this_prop(obj) {
                    let prop = prop_aliases
                        .get(&raw_prop)
                        .cloned()
                        .unwrap_or(raw_prop);
                    if matches!(method.as_str(), "clear" | "abort" | "close" | "cancel" | "dispose")
                    {
                        info.direct_resource_clears.insert(prop.clone());
                    }
                    info.prop_calls.insert(prop);
                }
            }
        }
        Expression::UnaryExpression(u) => {
            collect_ts_reentrant_info_expr(&u.argument, in_cond, known_fields, prop_aliases, info)
        }
        Expression::AwaitExpression(a) => {
            collect_ts_reentrant_info_expr(&a.argument, in_cond, known_fields, prop_aliases, info)
        }
        Expression::ParenthesizedExpression(p) => {
            collect_ts_reentrant_info_expr(&p.expression, in_cond, known_fields, prop_aliases, info)
        }
        Expression::ConditionalExpression(c) => {
            collect_ts_reentrant_info_expr(&c.consequent, true, known_fields, prop_aliases, info);
            collect_ts_reentrant_info_expr(&c.alternate, true, known_fields, prop_aliases, info);
        }
        Expression::LogicalExpression(l) => {
            collect_ts_reentrant_info_expr(&l.left, in_cond, known_fields, prop_aliases, info);
            collect_ts_reentrant_info_expr(&l.right, true, known_fields, prop_aliases, info);
        }
        _ => {}
    }
}

fn is_ts_resource_arm_expr(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::ParenthesizedExpression(p) => is_ts_resource_arm_expr(&p.expression),
        Expression::TSAsExpression(a) => is_ts_resource_arm_expr(&a.expression),
        Expression::CallExpression(call) => match &call.callee {
            Expression::Identifier(id) => {
                is_persistent_or_deferred_timer_call(id.name.as_str(), call)
                    || id.name == "requestAnimationFrame"
            }
            Expression::StaticMemberExpression(sm) => {
                is_persistent_or_deferred_timer_call(sm.property.name.as_str(), call)
                    || matches!(sm.property.name.as_str(), "subscribe" | "addEventListener")
            }
            _ => false,
        },
        Expression::NewExpression(ne) => matches!(
            &ne.callee,
            Expression::Identifier(id)
                if matches!(
                    id.name.as_str(),
                    "WebSocket" | "EventSource" | "AbortController" | "Worker"
                )
        ),
        _ => false,
    }
}

fn extract_ts_stmt_arm_assignment(
    stmt: &Statement<'_>,
    prop_aliases: &BTreeMap<String, String>,
) -> Option<(String, u32)> {
    let Statement::ExpressionStatement(es) = stmt else {
        return None;
    };
    let Expression::AssignmentExpression(ae) = &es.expression else {
        return None;
    };
    let raw_prop = extract_this_assign_prop(&ae.left)?;
    if !is_ts_resource_arm_expr(&ae.right) {
        return None;
    }
    let prop = prop_aliases
        .get(&raw_prop)
        .cloned()
        .unwrap_or(raw_prop);
    Some((prop, ae.span.start))
}

fn collect_ts_stmt_reentrant_triggers(
    stmt: &Statement<'_>,
    prop_aliases: &BTreeMap<String, String>,
    reentrant_method_clears: &BTreeMap<String, BTreeSet<String>>,
    reentrant_prop_clears: &BTreeMap<String, BTreeSet<String>>,
    out: &mut Vec<(String, String)>,
) {
    fn walk_expr(
        expr: &Expression<'_>,
        prop_aliases: &BTreeMap<String, String>,
        reentrant_method_clears: &BTreeMap<String, BTreeSet<String>>,
        reentrant_prop_clears: &BTreeMap<String, BTreeSet<String>>,
        out: &mut Vec<(String, String)>,
    ) {
        match expr {
            Expression::CallExpression(call) => {
                if let Some((obj, method)) = extract_member_call(&call.callee) {
                    if matches!(obj, Expression::ThisExpression(_))
                        && let Some(clears) = reentrant_method_clears.get(&method)
                    {
                        for f in clears {
                            out.push((f.clone(), format!("this.{method}()")));
                        }
                    } else if let Some(raw_prop) = extract_this_prop(obj) {
                        let prop = prop_aliases
                            .get(&raw_prop)
                            .cloned()
                            .unwrap_or(raw_prop);
                        if let Some(clears) = reentrant_prop_clears.get(&prop) {
                            for f in clears {
                                out.push((f.clone(), format!("this.{prop}.{method}()")));
                            }
                        }
                    }
                }
            }
            Expression::ChainExpression(ch) => {
                if let oxc_ast::ast::ChainElement::CallExpression(call) = &ch.expression
                    && let Some((obj, method)) = extract_member_call(&call.callee)
                {
                    if matches!(obj, Expression::ThisExpression(_))
                        && let Some(clears) = reentrant_method_clears.get(&method)
                    {
                        for f in clears {
                            out.push((f.clone(), format!("this.{method}()")));
                        }
                    } else if let Some(raw_prop) = extract_this_prop(obj) {
                        let prop = prop_aliases
                            .get(&raw_prop)
                            .cloned()
                            .unwrap_or(raw_prop);
                        if let Some(clears) = reentrant_prop_clears.get(&prop) {
                            for f in clears {
                                out.push((f.clone(), format!("this.{prop}?.{method}()")));
                            }
                        }
                    }
                }
            }
            Expression::UnaryExpression(u) => walk_expr(
                &u.argument,
                prop_aliases,
                reentrant_method_clears,
                reentrant_prop_clears,
                out,
            ),
            Expression::AwaitExpression(a) => walk_expr(
                &a.argument,
                prop_aliases,
                reentrant_method_clears,
                reentrant_prop_clears,
                out,
            ),
            Expression::ParenthesizedExpression(p) => walk_expr(
                &p.expression,
                prop_aliases,
                reentrant_method_clears,
                reentrant_prop_clears,
                out,
            ),
            _ => {}
        }
    }

    match stmt {
        Statement::ExpressionStatement(es) => walk_expr(
            &es.expression,
            prop_aliases,
            reentrant_method_clears,
            reentrant_prop_clears,
            out,
        ),
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    walk_expr(
                        init,
                        prop_aliases,
                        reentrant_method_clears,
                        reentrant_prop_clears,
                        out,
                    );
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_ts_block_reentrant_arm(
    stmts: &[Statement<'_>],
    file: &str,
    class_name: &str,
    method_name: &str,
    method_scope: &str,
    lines: &LineIndex,
    prop_aliases: &BTreeMap<String, String>,
    reentrant_method_clears: &BTreeMap<String, BTreeSet<String>>,
    reentrant_prop_clears: &BTreeMap<String, BTreeSet<String>>,
    emitted: &mut BTreeSet<(usize, String)>,
    report: &mut AstScanReport,
) {
    let mut pending_clears: BTreeMap<String, String> = BTreeMap::new();
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(ifs) => {
                // Any intervening conditional guard re-checks state before subsequent arming
                pending_clears.clear();
                scan_ts_block_reentrant_arm(
                    std::slice::from_ref(&ifs.consequent),
                    file,
                    class_name,
                    method_name,
                    method_scope,
                    lines,
                    prop_aliases,
                    reentrant_method_clears,
                    reentrant_prop_clears,
                    emitted,
                    report,
                );
                if let Some(alt) = &ifs.alternate {
                    scan_ts_block_reentrant_arm(
                        std::slice::from_ref(alt),
                        file,
                        class_name,
                        method_name,
                        method_scope,
                        lines,
                        prop_aliases,
                        reentrant_method_clears,
                        reentrant_prop_clears,
                        emitted,
                        report,
                    );
                }
                continue;
            }
            Statement::SwitchStatement(sw) => {
                pending_clears.clear();
                for c in &sw.cases {
                    scan_ts_block_reentrant_arm(
                        &c.consequent,
                        file,
                        class_name,
                        method_name,
                        method_scope,
                        lines,
                        prop_aliases,
                        reentrant_method_clears,
                        reentrant_prop_clears,
                        emitted,
                        report,
                    );
                }
                continue;
            }
            Statement::BlockStatement(b) => {
                scan_ts_block_reentrant_arm(
                    &b.body,
                    file,
                    class_name,
                    method_name,
                    method_scope,
                    lines,
                    prop_aliases,
                    reentrant_method_clears,
                    reentrant_prop_clears,
                    emitted,
                    report,
                );
                continue;
            }
            Statement::TryStatement(ts) => {
                scan_ts_block_reentrant_arm(
                    &ts.block.body,
                    file,
                    class_name,
                    method_name,
                    method_scope,
                    lines,
                    prop_aliases,
                    reentrant_method_clears,
                    reentrant_prop_clears,
                    emitted,
                    report,
                );
                continue;
            }
            _ => {}
        }

        if let Some((armed_field, offset)) = extract_ts_stmt_arm_assignment(stmt, prop_aliases) {
            if let Some(trigger) = pending_clears.remove(&armed_field) {
                let line = lines.line_of(offset);
                if emitted.insert((line, armed_field.clone())) {
                    report.findings.push(AstFinding {
                        severity: Severity::High,
                        kind: FindingKind::AsymmetricCleanup,
                        patterns: vec!["sync_reentrant_arm_after_stop".to_string()],
                        language: Language::TypeScript,
                        file: file.to_string(),
                        line,
                        type_name: class_name.to_string(),
                        method_name: Some(method_name.to_string()),
                        caller_scope: Some(method_scope.to_string()),
                        fields: vec![armed_field.clone()],
                        summary: format!(
                            "`{class_name}.{method_name}()` invokes `{trigger}` (which can synchronously trigger teardown of `{armed_field}`) and then unconditionally arms `{armed_field}` without re-checking state — leaked timer/resource if teardown ran synchronously"
                        ),
                        fix_hint: "Arm the timer/resource before calling the re-entrant helper, or re-check the active lifecycle state guard immediately before assigning it.".to_string(),
                    });
                }
            }
            continue;
        }

        let mut triggers = Vec::new();
        collect_ts_stmt_reentrant_triggers(
            stmt,
            prop_aliases,
            reentrant_method_clears,
            reentrant_prop_clears,
            &mut triggers,
        );
        for (field, trigger) in triggers {
            pending_clears.entry(field).or_insert(trigger);
        }
    }
}
