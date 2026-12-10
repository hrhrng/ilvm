//! Unified TypeScript/JavaScript Enum Collector & Closure / Reactive Function `StateUnit` Analyzer.
//!
//! Objects ≅ Closures (100% zero-wordlist, alpha-invariant):
//! - Extracts finite-domain TS enums from all 3 standard TS idioms:
//!   1. `enum Foo { A, B }` / `const enum`
//!   2. `type Status = 'idle' | 'loading' | 'stopped'` (string-literal union)
//!   3. `const State = { STOPPED: 'STOPPED', IDLE: 'IDLE' } as const` (const object enum)
//! - Treats top-level functions, closure factories (`createRouter`, middleware closures),
//!   React Hooks (`useState` / `useRef` / `useEffect` / `useCallback`), and Vue Composables
//!   (`ref` / `shallowRef` / `watchEffect` / `onScopeDispose`) as first-class `StateUnit`s
//!   sharing the exact same CFG & data-flow checks as classes.

use std::collections::{BTreeMap, BTreeSet};

use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BindingPattern, Declaration,
    ExportDefaultDeclarationKind, Expression, FunctionBody, ObjectPropertyKind, PropertyKey,
    Statement, TSEnumMemberName, TSLiteral, TSType, VariableDeclarationKind,
};
use oxc_span::GetSpan;

use crate::model::{
    AstFinding, AstScanReport, AstStateField, FindingKind, Language, MethodFieldSummary,
    ScanOptions, Severity, TypeStateMatrix, is_audit_teardown_name,
};

// ---------------------------------------------------------------------------
// 1. Unified TypeScript Enum / Union / `as const` Object Collector
// ---------------------------------------------------------------------------

/// Sanitize a raw TS enum member or string literal into a valid ILVM PascalCase variant ident.
pub(crate) fn sanitize_ts_enum_variant(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    let mut out = String::new();
    let mut cap_next = true;
    for ch in trimmed.chars() {
        if ch.is_ascii_alphanumeric() {
            if cap_next {
                out.push(ch.to_ascii_uppercase());
                cap_next = false;
            } else {
                out.push(ch);
            }
        } else {
            cap_next = true;
        }
    }
    if out.is_empty() {
        return None;
    }
    if out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        out.insert(0, 'V');
    }
    if matches!(
        out.as_str(),
        "None" | "Some" | "Ok" | "Err" | "Rejected" | "Ambiguous"
    ) {
        out.insert(0, 'V');
    }
    if out.len() > 48 {
        out.truncate(48);
    }
    Some(out)
}

/// Collect all finite-domain TS enum declarations (`enum`, string-literal `type` unions,
/// and `const Name = { ... } as const` object maps) from a parsed program body.
/// Returns `enum_name -> Vec<(ilvm_variant_name, Vec<raw_aliases>)>` and simplified `BTreeMap<String, Vec<String>>`.
pub(crate) fn collect_ts_enums_from_program(
    stmts: &[Statement<'_>],
) -> BTreeMap<String, Vec<String>> {
    let mut enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for stmt in stmts {
        match stmt {
            Statement::TSEnumDeclaration(ed) => {
                let name = ed.id.name.as_str().to_string();
                let mut vars = Vec::new();
                let mut seen = BTreeSet::new();
                for m in &ed.body.members {
                    let raw = match &m.id {
                        TSEnumMemberName::Identifier(id) => id.name.as_str(),
                        TSEnumMemberName::String(s) | TSEnumMemberName::ComputedString(s) => {
                            let Some(raw) = s.value.as_str() else {
                                continue;
                            };
                            raw
                        }
                        _ => continue,
                    };
                    if let Some(v) = sanitize_ts_enum_variant(raw)
                        && seen.insert(v.clone())
                    {
                        vars.push(v);
                    }
                }
                if vars.len() >= 2 && vars.len() <= 32 {
                    enums.insert(name, vars);
                }
            }
            Statement::TSTypeAliasDeclaration(ta) => {
                if let Some(vars) = extract_string_union_variants(&ta.type_annotation) {
                    enums.insert(ta.id.name.as_str().to_string(), vars);
                }
            }
            Statement::VariableDeclaration(vd) => {
                collect_const_object_enums(vd, &mut enums);
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::TSEnumDeclaration(ed) => {
                    let name = ed.id.name.as_str().to_string();
                    let mut vars = Vec::new();
                    let mut seen = BTreeSet::new();
                    for m in &ed.body.members {
                        let raw = match &m.id {
                            TSEnumMemberName::Identifier(id) => id.name.as_str(),
                            TSEnumMemberName::String(s) | TSEnumMemberName::ComputedString(s) => {
                                let Some(raw) = s.value.as_str() else {
                                    continue;
                                };
                                raw
                            }
                            _ => continue,
                        };
                        if let Some(v) = sanitize_ts_enum_variant(raw)
                            && seen.insert(v.clone())
                        {
                            vars.push(v);
                        }
                    }
                    if vars.len() >= 2 && vars.len() <= 32 {
                        enums.insert(name, vars);
                    }
                }
                Declaration::TSTypeAliasDeclaration(ta) => {
                    if let Some(vars) = extract_string_union_variants(&ta.type_annotation) {
                        enums.insert(ta.id.name.as_str().to_string(), vars);
                    }
                }
                Declaration::VariableDeclaration(vd) => {
                    collect_const_object_enums(vd, &mut enums);
                }
                _ => {}
            },
            _ => {}
        }
    }

    // Second pass: resolve type aliases referencing const-object enums, e.g.
    // `type PlayerStateValue = (typeof PlayerState)[keyof typeof PlayerState]`
    // or `type MyPhase = ExistingEnum`
    let mut deferred_aliases: Vec<(String, String)> = Vec::new();
    for stmt in stmts {
        let ta_opt = match stmt {
            Statement::TSTypeAliasDeclaration(ta) => Some(ta.as_ref()),
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::TSTypeAliasDeclaration(ta) => Some(ta.as_ref()),
                _ => None,
            },
            _ => None,
        };
        if let Some(ta) = ta_opt
            && !enums.contains_key(ta.id.name.as_str())
            && let Some(target) = extract_ts_enum_alias_target(&ta.type_annotation)
        {
            deferred_aliases.push((ta.id.name.as_str().to_string(), target));
        }
    }
    for (alias_name, target_name) in deferred_aliases {
        if let Some(vars) = enums.get(&target_name).cloned() {
            enums.insert(alias_name, vars);
        }
    }
    enums
}

fn extract_ts_enum_alias_target(ty: &TSType<'_>) -> Option<String> {
    match ty {
        TSType::TSParenthesizedType(p) => extract_ts_enum_alias_target(&p.type_annotation),
        TSType::TSIndexedAccessType(ia) => extract_ts_enum_alias_target(&ia.object_type),
        TSType::TSTypeQuery(tq) => match &tq.expr_name {
            oxc_ast::ast::TSTypeQueryExprName::IdentifierReference(id) => {
                Some(id.name.as_str().to_string())
            }
            oxc_ast::ast::TSTypeQueryExprName::QualifiedName(qn) => {
                Some(qn.right.name.as_str().to_string())
            }
            _ => None,
        },
        TSType::TSTypeOperatorType(op) => extract_ts_enum_alias_target(&op.type_annotation),
        TSType::TSTypeReference(tr) => match &tr.type_name {
            oxc_ast::ast::TSTypeName::IdentifierReference(id) => Some(id.name.as_str().to_string()),
            oxc_ast::ast::TSTypeName::QualifiedName(qn) => Some(qn.right.name.as_str().to_string()),
            _ => None,
        },
        _ => None,
    }
}

fn collect_const_object_enums(
    vd: &oxc_ast::ast::VariableDeclaration<'_>,
    enums: &mut BTreeMap<String, Vec<String>>,
) {
    if vd.kind != VariableDeclarationKind::Const {
        return;
    }
    for decl in &vd.declarations {
        let BindingPattern::BindingIdentifier(bi) = &decl.id else {
            continue;
        };
        let Some(init) = &decl.init else {
            continue;
        };
        let obj = unwrap_const_obj_expr(init);
        let Some(Expression::ObjectExpression(oe)) = obj else {
            continue;
        };
        if oe.properties.len() < 2 || oe.properties.len() > 32 {
            continue;
        }
        let mut vars = Vec::new();
        let mut seen = BTreeSet::new();
        let mut all_literals = true;
        for prop in &oe.properties {
            let ObjectPropertyKind::ObjectProperty(op) = prop else {
                all_literals = false;
                break;
            };
            let is_lit = matches!(
                &op.value,
                Expression::StringLiteral(_) | Expression::NumericLiteral(_)
            );
            if !is_lit {
                all_literals = false;
                break;
            }
            let key_raw = match &op.key {
                PropertyKey::StaticIdentifier(id) => id.name.as_str(),
                PropertyKey::StringLiteral(s) => {
                    let Some(raw) = s.value.as_str() else {
                        all_literals = false;
                        break;
                    };
                    raw
                }
                _ => {
                    all_literals = false;
                    break;
                }
            };
            if let Some(v) = sanitize_ts_enum_variant(key_raw)
                && seen.insert(v.clone())
            {
                vars.push(v);
            }
        }
        if all_literals && vars.len() >= 2 {
            enums.insert(bi.name.as_str().to_string(), vars);
        }
    }
}

fn unwrap_const_obj_expr<'a>(mut expr: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            Expression::CallExpression(call) => {
                // Handle `Object.freeze({ ... })`
                if let Expression::StaticMemberExpression(sm) = &call.callee
                    && let Expression::Identifier(obj) = &sm.object
                    && obj.name == "Object"
                    && sm.property.name == "freeze"
                    && let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
                {
                    expr = arg;
                } else {
                    return Some(expr);
                }
            }
            _ => return Some(expr),
        }
    }
}

/// Extract variants from a TS string-literal union type (`'idle' | 'loading' | 'error'`).
pub(crate) fn extract_string_union_variants(ty: &TSType<'_>) -> Option<Vec<String>> {
    let TSType::TSUnionType(u) = ty else {
        return None;
    };
    let mut vars = Vec::new();
    let mut seen = BTreeSet::new();
    for member in &u.types {
        match member {
            TSType::TSLiteralType(lit) => match &lit.literal {
                TSLiteral::StringLiteral(s) => {
                    if let Some(raw) = s.value.as_str()
                        && let Some(v) = sanitize_ts_enum_variant(raw)
                        && seen.insert(v.clone())
                    {
                        vars.push(v);
                    }
                }
                _ => return None,
            },
            TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_) => {
                // Allow nullable string union `'idle' | 'loading' | null` -> keep string variants
            }
            _ => return None,
        }
    }
    if vars.len() >= 2 && vars.len() <= 32 {
        Some(vars)
    } else {
        None
    }
}

/// Extract variants from a summarized type string like `'idle' | 'loading' | 'error'`.
pub(crate) fn parse_inline_string_union_from_str(ty_str: &str) -> Option<Vec<String>> {
    if !ty_str.contains('|') || (!ty_str.contains('\'') && !ty_str.contains('"')) {
        return None;
    }
    let mut vars = Vec::new();
    let mut seen = BTreeSet::new();
    for raw_part in ty_str.split('|') {
        let p = raw_part.trim();
        if p == "null" || p == "undefined" {
            continue;
        }
        let unquoted = if (p.starts_with('\'') && p.ends_with('\'') && p.len() >= 2)
            || (p.starts_with('"') && p.ends_with('"') && p.len() >= 2)
        {
            &p[1..p.len() - 1]
        } else {
            return None;
        };
        if let Some(v) = sanitize_ts_enum_variant(unquoted)
            && seen.insert(v.clone())
        {
            vars.push(v);
        }
    }
    if vars.len() >= 2 && vars.len() <= 32 {
        Some(vars)
    } else {
        None
    }
}

/// Resolve a TS field type string against workspace enums, supporting:
/// - `State` or `State | undefined`
/// - `(typeof State)[keyof typeof State]` (hls.js / const-object enum pattern)
/// - `keyof typeof State` / `ValueOf<typeof State>`
pub(crate) fn resolve_ts_enum_type_name(
    ty_str: &str,
    enums: &BTreeMap<String, Vec<String>>,
) -> Option<String> {
    if enums.is_empty() {
        return None;
    }
    // Check `(typeof State)[keyof typeof State]` or `typeof State`
    if let Some(idx) = ty_str.find("typeof ") {
        let rest = ty_str[idx + 7..].trim_start();
        let ident: String = rest
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '$')
            .collect();
        if enums.contains_key(&ident) {
            return Some(ident);
        }
    }
    for part in ty_str.split('|') {
        let clean = part.trim();
        if matches!(clean, "null" | "undefined" | "") {
            continue;
        }
        let base = clean.split('<').next().unwrap_or(clean).trim();
        if enums.contains_key(base) {
            return Some(base.to_string());
        }
    }
    None
}

/// Resolve an expression (`State.STOPPED` or `'stopped'`) to a declared variant of `variants`.
pub(crate) fn match_ts_enum_expr_variant(
    expr: &Expression<'_>,
    enum_name: &str,
    variants: &[String],
) -> Option<String> {
    match expr {
        Expression::ParenthesizedExpression(p) => {
            match_ts_enum_expr_variant(&p.expression, enum_name, variants)
        }
        Expression::TSAsExpression(a) => {
            match_ts_enum_expr_variant(&a.expression, enum_name, variants)
        }
        Expression::StaticMemberExpression(sm) => {
            // `State.STOPPED` or `PlayerState.STOPPED` (when field type is an alias like `PlayerStateValue`)
            let obj_matches = match &sm.object {
                Expression::Identifier(id) => {
                    let s = id.name.as_str();
                    s == enum_name
                        || enum_name.starts_with(s)
                        || s.starts_with(enum_name)
                        || s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                }
                Expression::StaticMemberExpression(inner) => {
                    let s = inner.property.name.as_str();
                    s == enum_name
                        || s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                }
                _ => false,
            };
            if obj_matches
                && let Some(cand) = sanitize_ts_enum_variant(sm.property.name.as_str())
                && let Some(found) = variants.iter().find(|v| v.eq_ignore_ascii_case(&cand))
            {
                return Some(found.clone());
            }
            None
        }
        Expression::StringLiteral(s) => {
            let cand = sanitize_ts_enum_variant(s.value.as_str()?)?;
            variants
                .iter()
                .find(|v| v.eq_ignore_ascii_case(&cand))
                .cloned()
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// 2. Unified Closure / Reactive Function `StateUnit` Scanner
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub(crate) struct ClosureSlot {
    pub name: String,
    pub ty: String,
    pub kind: &'static str,
    /// Optional React `useState` setter identifier (e.g. `setLoading` for `loading`).
    pub setter_name: Option<String>,
    /// True for React `useRef` (`.current`) or Vue `ref`/`shallowRef` (`.value`).
    pub box_prop: Option<&'static str>,
    pub bool_initial_true: bool,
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
        Self { line_starts: starts }
    }

    fn line_of(&self, offset: u32) -> usize {
        match self.line_starts.binary_search(&offset) {
            Ok(i) => i + 1,
            Err(i) => i.max(1),
        }
    }
}

/// Top-level function/component/factory handle discovered from a JS/TS/JSX/TSX module.
pub(crate) struct TopLevelUnit<'a> {
    pub name: String,
    pub start_offset: u32,
    pub end_offset: u32,
    pub stmts: &'a [Statement<'a>],
}

/// Collect top-level functions, arrow factories, curried middleware functions, and
/// `React.forwardRef((...) => { ... })` / `React.memo((...) => { ... })` components.
pub(crate) fn collect_top_level_units<'a>(
    stmts: &'a [Statement<'a>],
    out: &mut Vec<TopLevelUnit<'a>>,
) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(body) = &f.body
                {
                    out.push(TopLevelUnit {
                        name: id.name.as_str().to_string(),
                        start_offset: f.span.start,
                        end_offset: f.span.end,
                        stmts: &body.statements,
                    });
                }
            }
            Statement::VariableDeclaration(vd) => collect_var_decl_units(vd, out),
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id
                        && let Some(body) = &f.body
                    {
                        out.push(TopLevelUnit {
                            name: id.name.as_str().to_string(),
                            start_offset: f.span.start,
                            end_offset: f.span.end,
                            stmts: &body.statements,
                        });
                    }
                }
                Declaration::VariableDeclaration(vd) => collect_var_decl_units(vd, out),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &exp.declaration
                    && let Some(body) = &f.body
                {
                    let name = f
                        .id
                        .as_ref()
                        .map(|id| id.name.as_str().to_string())
                        .unwrap_or_else(|| "default_export".to_string());
                    out.push(TopLevelUnit {
                        name,
                        start_offset: f.span.start,
                        end_offset: f.span.end,
                        stmts: &body.statements,
                    });
                }
            }
            _ => {}
        }
    }
}

fn collect_var_decl_units<'a>(
    vd: &'a oxc_ast::ast::VariableDeclaration<'a>,
    out: &mut Vec<TopLevelUnit<'a>>,
) {
    for decl in &vd.declarations {
        let BindingPattern::BindingIdentifier(bi) = &decl.id else {
            continue;
        };
        let Some(init) = &decl.init else {
            continue;
        };
        if let Some((start, end, body_stmts)) = unwrap_unit_function_body(init) {
            out.push(TopLevelUnit {
                name: bi.name.as_str().to_string(),
                start_offset: start,
                end_offset: end,
                stmts: body_stmts,
            });
        }
    }
}

/// Unwrap `(args) => { ... }`, curried `(a) => (b) => { ... }`, `React.forwardRef((...) => { ... })`,
/// `memo((...) => { ... })`, and `(expr) as T` to obtain the inner stateful function body.
fn unwrap_unit_function_body<'a>(
    expr: &'a Expression<'a>,
) -> Option<(u32, u32, &'a [Statement<'a>])> {
    match expr {
        Expression::ParenthesizedExpression(p) => unwrap_unit_function_body(&p.expression),
        Expression::TSAsExpression(a) => unwrap_unit_function_body(&a.expression),
        Expression::TSSatisfiesExpression(s) => unwrap_unit_function_body(&s.expression),
        Expression::ArrowFunctionExpression(af) => match &af.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                // If body is a single `return (...) => { ... }` curried factory, unwrap inner
                if fb.statements.len() == 1
                    && let Statement::ReturnStatement(ret) = &fb.statements[0]
                    && let Some(arg) = &ret.argument
                    && let Some(inner) = unwrap_unit_function_body(arg)
                {
                    return Some(inner);
                }
                Some((af.span.start, af.span.end, &fb.statements))
            }
            other => other.as_expression().and_then(unwrap_unit_function_body),
        },
        Expression::FunctionExpression(fe) => fe
            .body
            .as_ref()
            .map(|fb| (fe.span.start, fe.span.end, fb.statements.as_slice())),
        Expression::CallExpression(call) => {
            // Unwrap HOC wrappers: `React.forwardRef(fn)`, `forwardRef(fn)`, `memo(fn)`, `create(fn)`
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression()
                    && let Some(inner) = unwrap_unit_function_body(e)
                {
                    return Some(inner);
                }
            }
            None
        }
        _ => None,
    }
}

/// Workspace-level alpha-invariant non-throwing async wrapper knowledge:
/// - `total_fns`: async functions proven never to reject (top-level no-throw `try/catch` body,
///   or observed returning Effect/Either/Result discriminated values across the workspace).
/// - `total_factories`: hooks/factories returning a `total_fns` callable (e.g. `useAtomCommand`).
#[derive(Debug, Default, Clone)]
pub(crate) struct WorkspaceNonThrowingAsync {
    pub total_fns: BTreeSet<String>,
    pub total_factories: BTreeSet<String>,
}

#[derive(Debug, Default)]
pub(crate) struct NonThrowingWorkspaceAcc {
    defined_total_fns: BTreeSet<String>,
    defined_throwing_fns: BTreeSet<String>,
    factory_delegates: BTreeMap<String, String>,
    observed_result_fns: BTreeSet<String>,
    observed_result_factories: BTreeSet<String>,
}

impl NonThrowingWorkspaceAcc {
    pub(crate) fn finalize(self) -> WorkspaceNonThrowingAsync {
        let mut total_fns = self.defined_total_fns;
        for name in self.observed_result_fns {
            if !self.defined_throwing_fns.contains(&name)
                && !matches!(name.as_str(), "fetch" | "eval" | "Promise" | "import")
            {
                total_fns.insert(name);
            }
        }
        let mut total_factories = self.observed_result_factories;
        for (factory, delegate) in self.factory_delegates {
            if total_fns.contains(&delegate) {
                total_factories.insert(factory);
            }
        }
        WorkspaceNonThrowingAsync {
            total_fns,
            total_factories,
        }
    }
}

/// Collect workspace-level non-throwing async wrappers & Result-returning hooks from one TS/JS module
/// (100% zero-wordlist & alpha-invariant).
pub(crate) fn collect_ts_non_throwing_signals(
    stmts: &[Statement<'_>],
    acc: &mut NonThrowingWorkspaceAcc,
) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => record_top_level_fn_totality(f, acc),
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => record_top_level_fn_totality(f, acc),
                Declaration::VariableDeclaration(vd) => record_top_level_var_totality(vd, acc),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &exp.declaration {
                    record_top_level_fn_totality(f, acc);
                }
            }
            Statement::VariableDeclaration(vd) => record_top_level_var_totality(vd, acc),
            _ => {}
        }
    }

    // Observe Result/Exit-discriminated `const r = await fn(...)` sites across functions/classes
    observe_result_returning_calls_stmts(stmts, &BTreeMap::new(), acc);
}

fn record_top_level_fn_totality(
    f: &oxc_ast::ast::Function<'_>,
    acc: &mut NonThrowingWorkspaceAcc,
) {
    let Some(id) = &f.id else {
        return;
    };
    let Some(body) = &f.body else {
        return;
    };
    let name = id.name.as_str().to_string();
    if f.r#async {
        if stmts_are_total_no_throw(&body.statements) {
            acc.defined_total_fns.insert(name);
        } else if stmts_have_unguarded_throw(&body.statements) {
            acc.defined_throwing_fns.insert(name);
        }
    } else if let Some(delegate) = extract_factory_delegate_callee(&body.statements) {
        acc.factory_delegates.insert(name, delegate);
    }
}

fn record_top_level_var_totality(
    vd: &oxc_ast::ast::VariableDeclaration<'_>,
    acc: &mut NonThrowingWorkspaceAcc,
) {
    for decl in &vd.declarations {
        let BindingPattern::BindingIdentifier(bi) = &decl.id else {
            continue;
        };
        let Some(init) = &decl.init else {
            continue;
        };
        let name = bi.name.as_str().to_string();
        let unwrapped = unwrap_ts_expr(init);
        match unwrapped {
            Expression::ArrowFunctionExpression(af) => {
                if af.r#async {
                    if let ArrowFunctionBody::FunctionBody(fb) = &af.body {
                        if stmts_are_total_no_throw(&fb.statements) {
                            acc.defined_total_fns.insert(name);
                        } else if stmts_have_unguarded_throw(&fb.statements) {
                            acc.defined_throwing_fns.insert(name);
                        }
                    }
                } else if let ArrowFunctionBody::FunctionBody(fb) = &af.body
                    && let Some(delegate) = extract_factory_delegate_callee(&fb.statements)
                {
                    acc.factory_delegates.insert(name, delegate);
                }
            }
            Expression::FunctionExpression(fe) => {
                if let Some(body) = &fe.body {
                    if fe.r#async {
                        if stmts_are_total_no_throw(&body.statements) {
                            acc.defined_total_fns.insert(name);
                        } else if stmts_have_unguarded_throw(&body.statements) {
                            acc.defined_throwing_fns.insert(name);
                        }
                    } else if let Some(delegate) = extract_factory_delegate_callee(&body.statements)
                    {
                        acc.factory_delegates.insert(name, delegate);
                    }
                }
            }
            _ => {}
        }
    }
}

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

/// True iff an async function body wraps all potentially throwing logic in `try { ... } catch { ... }`
/// whose `catch` handler never throws or returns `Promise.reject(...)`.
fn stmts_are_total_no_throw(stmts: &[Statement<'_>]) -> bool {
    let mut saw_total_try = false;
    for stmt in stmts {
        match stmt {
            Statement::TryStatement(ts) => {
                let Some(handler) = &ts.handler else {
                    return false;
                };
                if stmts_have_unguarded_throw(&handler.body.body) {
                    return false;
                }
                if let Some(fin) = &ts.finalizer
                    && stmts_have_unguarded_throw(&fin.body)
                {
                    return false;
                }
                saw_total_try = true;
            }
            Statement::VariableDeclaration(vd) => {
                // Pure local setup bindings before `try` without `await` are ok; any `await` outside `try` is not total.
                for d in &vd.declarations {
                    if let Some(init) = &d.init
                        && expr_contains_await_or_reject(init)
                    {
                        return false;
                    }
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && expr_contains_await_or_reject(arg)
                {
                    return false;
                }
            }
            Statement::ThrowStatement(_) => return false,
            _ => {
                if stmts_have_unguarded_throw(std::slice::from_ref(stmt)) {
                    return false;
                }
            }
        }
    }
    saw_total_try
}

fn stmts_have_unguarded_throw(stmts: &[Statement<'_>]) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ThrowStatement(_) => return true,
            Statement::BlockStatement(b) => {
                if stmts_have_unguarded_throw(&b.body) {
                    return true;
                }
            }
            Statement::IfStatement(ifs) => {
                if stmts_have_unguarded_throw(std::slice::from_ref(&ifs.consequent))
                    || ifs
                        .alternate
                        .as_ref()
                        .is_some_and(|a| stmts_have_unguarded_throw(std::slice::from_ref(a)))
                {
                    return true;
                }
            }
            Statement::TryStatement(ts) => {
                if let Some(h) = &ts.handler
                    && stmts_have_unguarded_throw(&h.body.body)
                {
                    return true;
                }
                if let Some(f) = &ts.finalizer
                    && stmts_have_unguarded_throw(&f.body)
                {
                    return true;
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument
                    && expr_is_promise_reject(arg)
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn expr_is_promise_reject(expr: &Expression<'_>) -> bool {
    let Expression::CallExpression(call) = unwrap_ts_expr(expr) else {
        return false;
    };
    let Expression::StaticMemberExpression(sm) = &call.callee else {
        return false;
    };
    matches!(&sm.object, Expression::Identifier(id) if id.name == "Promise")
        && sm.property.name == "reject"
}

fn expr_contains_await_or_reject(expr: &Expression<'_>) -> bool {
    match unwrap_ts_expr(expr) {
        Expression::AwaitExpression(_) => true,
        Expression::CallExpression(call) => {
            if expr_is_promise_reject(expr) {
                return true;
            }
            expr_contains_await_or_reject(&call.callee)
                || call
                    .arguments
                    .iter()
                    .any(|a| a.as_expression().is_some_and(expr_contains_await_or_reject))
        }
        Expression::ConditionalExpression(c) => {
            expr_contains_await_or_reject(&c.test)
                || expr_contains_await_or_reject(&c.consequent)
                || expr_contains_await_or_reject(&c.alternate)
        }
        Expression::LogicalExpression(l) => {
            expr_contains_await_or_reject(&l.left) || expr_contains_await_or_reject(&l.right)
        }
        _ => false,
    }
}

/// Detect `function useHook(...) { ... return (...) => delegate(...); }` factories.
fn extract_factory_delegate_callee(stmts: &[Statement<'_>]) -> Option<String> {
    let Some(Statement::ReturnStatement(ret)) = stmts.last() else {
        return None;
    };
    let arg = ret.argument.as_ref()?;
    match unwrap_ts_expr(arg) {
        Expression::ArrowFunctionExpression(af) => match &af.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                if let Some(Statement::ReturnStatement(inner_ret)) = fb.statements.last()
                    && let Some(inner_arg) = &inner_ret.argument
                {
                    return extract_direct_call_ident(inner_arg);
                }
                None
            }
            other => other.as_expression().and_then(extract_direct_call_ident),
        },
        _ => None,
    }
}

fn extract_direct_call_ident(expr: &Expression<'_>) -> Option<String> {
    let Expression::CallExpression(call) = unwrap_ts_expr(expr) else {
        return None;
    };
    if let Expression::Identifier(id) = unwrap_ts_expr(&call.callee) {
        Some(id.name.as_str().to_string())
    } else {
        None
    }
}

/// Observe `const r = await fn(...)` where `r` is discriminated as an Effect/Either/Result union.
fn observe_result_returning_calls_stmts(
    stmts: &[Statement<'_>],
    outer_var_factories: &BTreeMap<String, String>,
    acc: &mut NonThrowingWorkspaceAcc,
) {
    let mut local_var_factories = outer_var_factories.clone();
    let disc_vars = collect_result_discriminated_vars(stmts);

    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let BindingPattern::BindingIdentifier(bi) = &decl.id
                        && let Some(init) = &decl.init
                    {
                        let vname = bi.name.as_str().to_string();
                        if let Some(factory_ident) = extract_direct_call_ident(init) {
                            local_var_factories.insert(vname.clone(), factory_ident);
                        }
                        if disc_vars.contains(&vname)
                            && let Expression::AwaitExpression(aw) = unwrap_ts_expr(init)
                            && let Some(callee_name) = extract_direct_call_ident(&aw.argument)
                        {
                            if let Some(factory) = local_var_factories.get(&callee_name) {
                                acc.observed_result_factories.insert(factory.clone());
                            } else {
                                acc.observed_result_fns.insert(callee_name);
                            }
                        }
                        observe_nested_fns_in_expr(init, &local_var_factories, acc);
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    observe_result_returning_calls_stmts(&body.statements, &local_var_factories, acc);
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        observe_result_returning_calls_stmts(
                            &body.statements,
                            &local_var_factories,
                            acc,
                        );
                    }
                }
                Declaration::VariableDeclaration(vd) => {
                    for decl in &vd.declarations {
                        if let Some(init) = &decl.init {
                            observe_nested_fns_in_expr(init, &local_var_factories, acc);
                        }
                    }
                }
                Declaration::ClassDeclaration(c) => {
                    for elem in &c.body.body {
                        if let oxc_ast::ast::ClassElement::MethodDefinition(md) = elem
                            && let Some(body) = &md.value.body
                        {
                            observe_result_returning_calls_stmts(
                                &body.statements,
                                &local_var_factories,
                                acc,
                            );
                        }
                    }
                }
                _ => {}
            },
            Statement::ClassDeclaration(c) => {
                for elem in &c.body.body {
                    if let oxc_ast::ast::ClassElement::MethodDefinition(md) = elem
                        && let Some(body) = &md.value.body
                    {
                        observe_result_returning_calls_stmts(
                            &body.statements,
                            &local_var_factories,
                            acc,
                        );
                    }
                }
            }
            Statement::BlockStatement(b) => {
                observe_result_returning_calls_stmts(&b.body, &local_var_factories, acc);
            }
            Statement::IfStatement(ifs) => {
                observe_result_returning_calls_stmts(
                    std::slice::from_ref(&ifs.consequent),
                    &local_var_factories,
                    acc,
                );
                if let Some(alt) = &ifs.alternate {
                    observe_result_returning_calls_stmts(
                        std::slice::from_ref(alt),
                        &local_var_factories,
                        acc,
                    );
                }
            }
            Statement::TryStatement(ts) => {
                observe_result_returning_calls_stmts(&ts.block.body, &local_var_factories, acc);
                if let Some(h) = &ts.handler {
                    observe_result_returning_calls_stmts(&h.body.body, &local_var_factories, acc);
                }
                if let Some(f) = &ts.finalizer {
                    observe_result_returning_calls_stmts(&f.body, &local_var_factories, acc);
                }
            }
            Statement::ExpressionStatement(es) => {
                observe_nested_fns_in_expr(&es.expression, &local_var_factories, acc);
            }
            _ => {}
        }
    }
}

fn observe_nested_fns_in_expr(
    expr: &Expression<'_>,
    var_factories: &BTreeMap<String, String>,
    acc: &mut NonThrowingWorkspaceAcc,
) {
    match unwrap_ts_expr(expr) {
        Expression::ArrowFunctionExpression(af) => match &af.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                observe_result_returning_calls_stmts(&fb.statements, var_factories, acc);
            }
            other => {
                if let Some(e) = other.as_expression() {
                    observe_nested_fns_in_expr(e, var_factories, acc);
                }
            }
        },
        Expression::FunctionExpression(fe) => {
            if let Some(body) = &fe.body {
                observe_result_returning_calls_stmts(&body.statements, var_factories, acc);
            }
        }
        Expression::CallExpression(call) => {
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    observe_nested_fns_in_expr(e, var_factories, acc);
                }
            }
        }
        _ => {}
    }
}

/// Pre-collect local variable names in a function/method body that are explicitly discriminated
/// as functional Result / Exit / Either tagged unions (`x._tag === "Failure" | "Success" | ...`,
/// `Exit.isFailure(x)`, `AsyncResult.isSuccess(x)`, `Either.isLeft(x)`, `Result.isErr(x)`, etc.).
/// Pure structural AST check — 100% zero-wordlist on user identifiers!
pub(crate) fn collect_result_discriminated_vars(stmts: &[Statement<'_>]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for s in stmts {
        scan_result_discrim_stmt(s, &mut out);
    }
    out
}

fn scan_result_discrim_stmt(stmt: &Statement<'_>, out: &mut BTreeSet<String>) {
    match stmt {
        Statement::BlockStatement(b) => {
            for s in &b.body {
                scan_result_discrim_stmt(s, out);
            }
        }
        Statement::ExpressionStatement(es) => scan_result_discrim_expr(&es.expression, out),
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    scan_result_discrim_expr(init, out);
                }
            }
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                scan_result_discrim_expr(arg, out);
            }
        }
        Statement::IfStatement(ifs) => {
            scan_result_discrim_expr(&ifs.test, out);
            scan_result_discrim_stmt(&ifs.consequent, out);
            if let Some(alt) = &ifs.alternate {
                scan_result_discrim_stmt(alt, out);
            }
        }
        Statement::SwitchStatement(sw) => {
            if let Expression::StaticMemberExpression(sm) = unwrap_ts_expr(&sw.discriminant)
                && sm.property.name == "_tag"
                && let Expression::Identifier(id) = unwrap_ts_expr(&sm.object)
            {
                out.insert(id.name.as_str().to_string());
            }
            for c in &sw.cases {
                for s in &c.consequent {
                    scan_result_discrim_stmt(s, out);
                }
            }
        }
        Statement::TryStatement(ts) => {
            for s in &ts.block.body {
                scan_result_discrim_stmt(s, out);
            }
            if let Some(h) = &ts.handler {
                for s in &h.body.body {
                    scan_result_discrim_stmt(s, out);
                }
            }
            if let Some(f) = &ts.finalizer {
                for s in &f.body {
                    scan_result_discrim_stmt(s, out);
                }
            }
        }
        Statement::WhileStatement(w) => {
            scan_result_discrim_expr(&w.test, out);
            scan_result_discrim_stmt(&w.body, out);
        }
        Statement::ForStatement(f) => {
            if let Some(t) = &f.test {
                scan_result_discrim_expr(t, out);
            }
            scan_result_discrim_stmt(&f.body, out);
        }
        Statement::ForOfStatement(fo) => scan_result_discrim_stmt(&fo.body, out),
        Statement::ForInStatement(fi) => scan_result_discrim_stmt(&fi.body, out),
        _ => {}
    }
}

fn scan_result_discrim_expr(expr: &Expression<'_>, out: &mut BTreeSet<String>) {
    match unwrap_ts_expr(expr) {
        Expression::BinaryExpression(be) => {
            if let Some(v) = extract_tag_comparison_var(&be.left, &be.right)
                .or_else(|| extract_tag_comparison_var(&be.right, &be.left))
            {
                out.insert(v);
            }
            scan_result_discrim_expr(&be.left, out);
            scan_result_discrim_expr(&be.right, out);
        }
        Expression::LogicalExpression(le) => {
            scan_result_discrim_expr(&le.left, out);
            scan_result_discrim_expr(&le.right, out);
        }
        Expression::ConditionalExpression(ce) => {
            scan_result_discrim_expr(&ce.test, out);
            scan_result_discrim_expr(&ce.consequent, out);
            scan_result_discrim_expr(&ce.alternate, out);
        }
        Expression::UnaryExpression(ue) => scan_result_discrim_expr(&ue.argument, out),
        Expression::CallExpression(call) => {
            if let Some((obj, method)) = extract_member_callee(&call.callee) {
                // `Exit.isFailure(r)` / `AsyncResult.isSuccess(r)` / `Either.isLeft(r)` / `Result.isErr(r)`
                if let Expression::Identifier(ns) = unwrap_ts_expr(obj)
                    && matches!(ns.name.as_str(), "Exit" | "AsyncResult" | "Either" | "Result")
                    && matches!(
                        method.as_str(),
                        "isFailure" | "isSuccess" | "isLeft" | "isRight" | "isErr" | "isOk" | "match"
                    )
                    && let Some(first) = call.arguments.first().and_then(|a| a.as_expression())
                    && let Expression::Identifier(arg_id) = unwrap_ts_expr(first)
                {
                    out.insert(arg_id.name.as_str().to_string());
                }
                // `r.isErr()` / `r.isOk()`
                if matches!(method.as_str(), "isErr" | "isOk")
                    && let Expression::Identifier(recv_id) = unwrap_ts_expr(obj)
                {
                    out.insert(recv_id.name.as_str().to_string());
                }
            }
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_result_discrim_expr(e, out);
                }
            }
        }
        _ => {}
    }
}

fn extract_tag_comparison_var(lhs: &Expression<'_>, rhs: &Expression<'_>) -> Option<String> {
    let Expression::StaticMemberExpression(sm) = unwrap_ts_expr(lhs) else {
        return None;
    };
    if sm.property.name != "_tag" {
        return None;
    }
    let Expression::Identifier(id) = unwrap_ts_expr(&sm.object) else {
        return None;
    };
    let Expression::StringLiteral(lit) = unwrap_ts_expr(rhs) else {
        return None;
    };
    let tag = lit.value.as_str()?;
    if matches!(tag, "Failure" | "Success" | "Left" | "Right" | "Err" | "Ok") {
        Some(id.name.as_str().to_string())
    } else {
        None
    }
}

/// Pre-collect local identifiers on which Node.js `Timeout.unref()` (`t.unref()` / `t.unref?.()`) is called.
pub(crate) fn collect_unrefd_timer_vars(stmts: &[Statement<'_>]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for s in stmts {
        scan_unref_stmt(s, &mut out);
    }
    out
}

fn scan_unref_stmt(stmt: &Statement<'_>, out: &mut BTreeSet<String>) {
    match stmt {
        Statement::BlockStatement(b) => {
            for s in &b.body {
                scan_unref_stmt(s, out);
            }
        }
        Statement::ExpressionStatement(es) => scan_unref_expr(&es.expression, out),
        Statement::IfStatement(ifs) => {
            scan_unref_stmt(&ifs.consequent, out);
            if let Some(alt) = &ifs.alternate {
                scan_unref_stmt(alt, out);
            }
        }
        Statement::TryStatement(ts) => {
            for s in &ts.block.body {
                scan_unref_stmt(s, out);
            }
            if let Some(h) = &ts.handler {
                for s in &h.body.body {
                    scan_unref_stmt(s, out);
                }
            }
            if let Some(f) = &ts.finalizer {
                for s in &f.body {
                    scan_unref_stmt(s, out);
                }
            }
        }
        _ => {}
    }
}

fn scan_unref_expr(expr: &Expression<'_>, out: &mut BTreeSet<String>) {
    match unwrap_ts_expr(expr) {
        Expression::CallExpression(call) => {
            if let Some((obj, method)) = extract_member_callee(&call.callee)
                && method == "unref"
                && let Expression::Identifier(id) = unwrap_ts_expr(obj)
            {
                out.insert(id.name.as_str().to_string());
            }
        }
        Expression::ChainExpression(ch) => {
            if let oxc_ast::ast::ChainElement::CallExpression(call) = &ch.expression
                && let Some((obj, method)) = extract_member_callee(&call.callee)
                && method == "unref"
                && let Expression::Identifier(id) = unwrap_ts_expr(obj)
            {
                out.insert(id.name.as_str().to_string());
            }
        }
        _ => {}
    }
}

/// True iff `expr` is a direct `setTimeout(...).unref()` or `setTimeout(...).unref?.()` chain
/// (Node.js non-ref'd one-shot timer; intentionally excludes `setInterval(...).unref()`).
pub(crate) fn is_unrefd_set_timeout_call(callee: &Expression<'_>) -> bool {
    let Some((obj, method)) = extract_member_callee(callee) else {
        return false;
    };
    if method != "unref" {
        return false;
    }
    let Expression::CallExpression(inner) = unwrap_ts_expr(obj) else {
        return false;
    };
    match unwrap_ts_expr(&inner.callee) {
        Expression::Identifier(id) => id.name == "setTimeout",
        Expression::StaticMemberExpression(sm) => sm.property.name == "setTimeout",
        _ => false,
    }
}

/// True iff `expr` is a direct `setTimeout(...)` call (excluding `setInterval`).
pub(crate) fn is_direct_set_timeout_expr(expr: &Expression<'_>) -> bool {
    let Expression::CallExpression(call) = unwrap_ts_expr(expr) else {
        return false;
    };
    match unwrap_ts_expr(&call.callee) {
        Expression::Identifier(id) => id.name == "setTimeout",
        Expression::StaticMemberExpression(sm) => sm.property.name == "setTimeout",
        _ => false,
    }
}

/// Standard JS/TS & workspace-inferred non-throwing `await` expression check (zero user wordlists!):
/// - `.catch(...)`-swallowed promise chain
/// - `Promise.allSettled(...)`
/// - `*.runPromiseExit(...)` (standard Effect-TS Exit runtime API)
/// - Workspace-proven total async wrappers (`local_total_fns` / `workspace_total_fns`)
pub(crate) fn expr_is_non_throwing_await_ts(
    expr: &Expression<'_>,
    local_total_fns: &BTreeSet<String>,
    workspace_total_fns: &BTreeSet<String>,
) -> bool {
    let Expression::CallExpression(call) = unwrap_ts_expr(expr) else {
        return false;
    };
    if let Some((obj, method)) = extract_member_callee(&call.callee) {
        if method == "catch" {
            return true;
        }
        if method == "allSettled"
            && matches!(unwrap_ts_expr(obj), Expression::Identifier(id) if id.name == "Promise")
        {
            return true;
        }
        if method == "runPromiseExit" {
            return true;
        }
    }
    if let Expression::Identifier(id) = unwrap_ts_expr(&call.callee) {
        let name = id.name.as_str();
        if local_total_fns.contains(name) || workspace_total_fns.contains(name) {
            return true;
        }
    }
    false
}

/// Scan all top-level functions / closure factories / React Hooks / Vue composables in a file.
pub(crate) fn scan_ts_closure_units(
    file: &str,
    src: &str,
    program_body: &[Statement<'_>],
    ts_enums: &BTreeMap<String, Vec<String>>,
    non_throwing: &WorkspaceNonThrowingAsync,
    options: ScanOptions,
    report: &mut AstScanReport,
) {
    let mut units = Vec::new();
    collect_top_level_units(program_body, &mut units);
    if units.is_empty() {
        return;
    }
    let lines = LineIndex::new(src);
    for unit in units {
        analyze_ts_closure_unit(
            file,
            src,
            &lines,
            &unit,
            ts_enums,
            non_throwing,
            options,
            report,
        );
    }
}

/// Discover all closure/hook/reactive state slots declared at the top level of a `StateUnit`.
pub(crate) fn collect_closure_slots(
    stmts: &[Statement<'_>],
    src: &str,
    ts_enums: &BTreeMap<String, Vec<String>>,
    audit: bool,
) -> BTreeMap<String, ClosureSlot> {
    let mut slots: BTreeMap<String, ClosureSlot> = BTreeMap::new();
    let mut candidate_const_bindings: BTreeSet<String> = BTreeSet::new();

    for stmt in stmts {
        let Statement::VariableDeclaration(vd) = stmt else {
            continue;
        };
        for decl in &vd.declarations {
            // Pattern A: `const [val, setVal] = useState(init)` or `const [a, b] = ...`
            if let BindingPattern::ArrayPattern(ap) = &decl.id
                && let Some(init) = &decl.init
            {
                if let Some((hook_name, first_arg)) = extract_hook_call(init)
                    && hook_name == "useState"
                    && ap.elements.len() >= 2
                    && let Some(BindingPattern::BindingIdentifier(val_id)) = &ap.elements[0]
                    && let Some(BindingPattern::BindingIdentifier(set_id)) = &ap.elements[1]
                {
                    let vname = val_id.name.as_str().to_string();
                    let sname = set_id.name.as_str().to_string();
                    let ty = first_arg
                        .map(|a| infer_slot_expr_type(a, src, ts_enums))
                        .unwrap_or_else(|| "option".to_string());
                    let enum_name = resolve_ts_enum_type_name(&ty, ts_enums);
                    let kind = if enum_name.is_some() {
                        "enum"
                    } else {
                        classify_slot_type(&ty, audit).unwrap_or("option")
                    };
                    let bool_init_true = matches!(
                        first_arg,
                        Some(Expression::BooleanLiteral(b)) if b.value
                    );
                    slots.insert(
                        vname.clone(),
                        ClosureSlot {
                            name: vname,
                            ty,
                            kind,
                            setter_name: Some(sname),
                            box_prop: None,
                            bool_initial_true: bool_init_true,
                        },
                    );
                    continue;
                }
                // Destructured tuple of collections/handles (e.g. `const [subscriptions, disposers] = storage.get(cache)!`)
                for elem in ap.elements.iter().flatten() {
                    if let BindingPattern::BindingIdentifier(bi) = elem {
                        candidate_const_bindings.insert(bi.name.as_str().to_string());
                    }
                }
                continue;
            }

            let BindingPattern::BindingIdentifier(bi) = &decl.id else {
                continue;
            };
            let vname = bi.name.as_str().to_string();

            // Pattern B: `const r = useRef(init)` / `const x = ref(init)` / `shallowRef(init)`
            if let Some(init) = &decl.init
                && let Some((hook_name, first_arg)) = extract_hook_call(init)
            {
                if hook_name == "useRef" {
                    let ty = first_arg
                        .map(|a| infer_slot_expr_type(a, src, ts_enums))
                        .unwrap_or_else(|| "null".to_string());
                    let enum_name = resolve_ts_enum_type_name(&ty, ts_enums);
                    let kind = if enum_name.is_some() {
                        "enum"
                    } else {
                        classify_slot_type(&ty, audit).unwrap_or("option")
                    };
                    let bool_init_true = matches!(
                        first_arg,
                        Some(Expression::BooleanLiteral(b)) if b.value
                    );
                    slots.insert(
                        vname.clone(),
                        ClosureSlot {
                            name: vname,
                            ty,
                            kind,
                            setter_name: None,
                            box_prop: Some("current"),
                            bool_initial_true: bool_init_true,
                        },
                    );
                    continue;
                }
                if matches!(hook_name, "ref" | "shallowRef") {
                    let ty = first_arg
                        .map(|a| infer_slot_expr_type(a, src, ts_enums))
                        .unwrap_or_else(|| "null".to_string());
                    let enum_name = resolve_ts_enum_type_name(&ty, ts_enums);
                    let kind = if enum_name.is_some() {
                        "enum"
                    } else {
                        classify_slot_type(&ty, audit).unwrap_or("option")
                    };
                    let bool_init_true = matches!(
                        first_arg,
                        Some(Expression::BooleanLiteral(b)) if b.value
                    );
                    slots.insert(
                        vname.clone(),
                        ClosureSlot {
                            name: vname,
                            ty,
                            kind,
                            setter_name: None,
                            box_prop: Some("value"),
                            bool_initial_true: bool_init_true,
                        },
                    );
                    continue;
                }
            }

            // Pattern C: `let x: Type = init` or `const m = new Map() / new Set() / new AbortController()`
            let ann_ty = decl
                .type_annotation
                .as_ref()
                .map(|ta| summarize_span(ta.type_annotation.span(), src));
            let init_ty = decl
                .init
                .as_ref()
                .map(|e| infer_slot_expr_type(e, src, ts_enums));
            let ty = ann_ty
                .clone()
                .or(init_ty)
                .unwrap_or_else(|| "unknown".to_string());
            let enum_name = resolve_ts_enum_type_name(&ty, ts_enums);

            if vd.kind == VariableDeclarationKind::Let {
                let kind = if enum_name.is_some() {
                    Some("enum")
                } else {
                    classify_slot_type(&ty, audit).or_else(|| {
                        // Uninitialized `let timer;` or `let controller;`
                        if decl.init.is_none() {
                            Some("option")
                        } else {
                            None
                        }
                    })
                };
                if let Some(k) = kind {
                    let bool_init_true = matches!(
                        &decl.init,
                        Some(Expression::BooleanLiteral(b)) if b.value
                    );
                    slots.insert(
                        vname.clone(),
                        ClosureSlot {
                            name: vname,
                            ty,
                            kind: k,
                            setter_name: None,
                            box_prop: None,
                            bool_initial_true: bool_init_true,
                        },
                    );
                }
            } else if vd.kind == VariableDeclarationKind::Const {
                // `const` Map / Set / WeakMap / WeakSet / AbortController / Timer
                if let Some(k) = classify_slot_type(&ty, audit)
                    && matches!(k, "collection" | "handle" | "timer")
                {
                    slots.insert(
                        vname.clone(),
                        ClosureSlot {
                            name: vname,
                            ty,
                            kind: k,
                            setter_name: None,
                            box_prop: None,
                            bool_initial_true: false,
                        },
                    );
                } else {
                    candidate_const_bindings.insert(vname);
                }
            }
        }
    }

    // Infer collection slots for destructured/fetched `const` bindings used with `.set`/`.add`/`.delete`/`.clear`
    if !candidate_const_bindings.is_empty() {
        let mut used_as_col = BTreeSet::new();
        detect_collection_usage_stmts(stmts, &candidate_const_bindings, &mut used_as_col);
        for name in used_as_col {
            slots.entry(name.clone()).or_insert(ClosureSlot {
                name,
                ty: "Map".to_string(),
                kind: "collection",
                setter_name: None,
                box_prop: None,
                bool_initial_true: false,
            });
        }
    }

    slots
}

fn detect_collection_usage_stmts(
    stmts: &[Statement<'_>],
    cands: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    for s in stmts {
        detect_collection_usage_stmt(s, cands, out);
    }
}

fn detect_collection_usage_stmt(
    stmt: &Statement<'_>,
    cands: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match stmt {
        Statement::BlockStatement(b) => detect_collection_usage_stmts(&b.body, cands, out),
        Statement::ExpressionStatement(es) => {
            detect_collection_usage_expr(&es.expression, cands, out)
        }
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    detect_collection_usage_expr(init, cands, out);
                }
            }
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                detect_collection_usage_expr(arg, cands, out);
            }
        }
        Statement::IfStatement(ifs) => {
            detect_collection_usage_expr(&ifs.test, cands, out);
            detect_collection_usage_stmt(&ifs.consequent, cands, out);
            if let Some(alt) = &ifs.alternate {
                detect_collection_usage_stmt(alt, cands, out);
            }
        }
        Statement::TryStatement(ts) => {
            detect_collection_usage_stmts(&ts.block.body, cands, out);
            if let Some(h) = &ts.handler {
                detect_collection_usage_stmts(&h.body.body, cands, out);
            }
            if let Some(f) = &ts.finalizer {
                detect_collection_usage_stmts(&f.body, cands, out);
            }
        }
        Statement::FunctionDeclaration(f) => {
            if let Some(b) = &f.body {
                detect_collection_usage_stmts(&b.statements, cands, out);
            }
        }
        _ => {}
    }
}

fn detect_collection_usage_expr(
    expr: &Expression<'_>,
    cands: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(sm) = &call.callee
                && let Expression::Identifier(id) = &sm.object
                && cands.contains(id.name.as_str())
                && matches!(sm.property.name.as_str(), "set" | "add" | "delete" | "clear")
            {
                out.insert(id.name.as_str().to_string());
            }
            detect_collection_usage_expr(&call.callee, cands, out);
            for a in &call.arguments {
                if let Some(e) = a.as_expression() {
                    detect_collection_usage_expr(e, cands, out);
                }
            }
        }
        Expression::ArrowFunctionExpression(af) => match &af.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                detect_collection_usage_stmts(&fb.statements, cands, out)
            }
            other => {
                if let Some(e) = other.as_expression() {
                    detect_collection_usage_expr(e, cands, out);
                }
            }
        },
        Expression::FunctionExpression(fe) => {
            if let Some(b) = &fe.body {
                detect_collection_usage_stmts(&b.statements, cands, out);
            }
        }
        Expression::ParenthesizedExpression(p) => {
            detect_collection_usage_expr(&p.expression, cands, out)
        }
        Expression::AssignmentExpression(ae) => {
            detect_collection_usage_expr(&ae.right, cands, out)
        }
        Expression::ObjectExpression(oe) => {
            for prop in &oe.properties {
                if let ObjectPropertyKind::ObjectProperty(op) = prop {
                    detect_collection_usage_expr(&op.value, cands, out);
                }
            }
        }
        _ => {}
    }
}

/// Nested transition extracted from a `StateUnit` (nested fn, callback, returned method, or effect setup/cleanup).
struct ClosureTransition<'a> {
    name: String,
    line: usize,
    is_async: bool,
    is_effect_cleanup: bool,
    /// When `Some`, this transition is an effect setup callback (`useEffect`, `watchEffect`, etc.).
    effect_kind: Option<&'static str>,
    /// True if this effect registered a local cleanup (`return () => ...`, `onCleanup`, `onWatcherCleanup`).
    effect_has_local_cleanup: bool,
    /// Local cleanup bodies attached directly to this effect (used for inner-async stale-closure checks).
    effect_cleanup_stmts: Vec<&'a [Statement<'a>]>,
    /// Optional 1-hop sibling function name when registered directly (e.g. `onScopeDispose(stop)`).
    delegates_to: Option<String>,
    body: &'a [Statement<'a>],
}

fn collect_closure_transitions<'a>(
    stmts: &'a [Statement<'a>],
    lines: &LineIndex,
    v06_frontend: bool,
    out: &mut Vec<ClosureTransition<'a>>,
) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(body) = &f.body
                {
                    out.push(ClosureTransition {
                        name: id.name.as_str().to_string(),
                        line: lines.line_of(f.span.start),
                        is_async: f.r#async,
                        is_effect_cleanup: false,
                        effect_kind: None,
                        effect_has_local_cleanup: false,
                        effect_cleanup_stmts: Vec::new(),
                        delegates_to: None,
                        body: &body.statements,
                    });
                }
            }
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let BindingPattern::BindingIdentifier(bi) = &decl.id
                        && let Some(init) = &decl.init
                        && let Some((is_async, span_start, fb)) =
                            extract_fn_or_callback_body(init)
                    {
                        out.push(ClosureTransition {
                            name: bi.name.as_str().to_string(),
                            line: lines.line_of(span_start),
                            is_async,
                            is_effect_cleanup: false,
                            effect_kind: None,
                            effect_has_local_cleanup: false,
                            effect_cleanup_stmts: Vec::new(),
                            delegates_to: None,
                            body: &fb.statements,
                        });
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = &es.expression
                    && let Some(hook_name) = callee_base_name(&call.callee)
                {
                    if matches!(
                        hook_name,
                        "useEffect"
                            | "useLayoutEffect"
                            | "useIsomorphicLayoutEffect"
                            | "watch"
                            | "watchEffect"
                    ) {
                        // Effect callback is first (or second for `watch(src, cb)`) argument
                        let cb_arg = if hook_name == "watch" {
                            call.arguments.get(1)
                        } else {
                            call.arguments.first()
                        };
                        if let Some(cb_expr) = cb_arg.and_then(|a| a.as_expression())
                            && let Some((is_async, span_start, fb)) =
                                extract_fn_or_callback_body(cb_expr)
                        {
                            let line = lines.line_of(span_start);
                            let mut effect_cleanups: Vec<ClosureTransition<'a>> = Vec::new();
                            // Extract any `return () => { ... }` cleanup closure inside effect
                            collect_returned_cleanups(
                                &fb.statements,
                                hook_name,
                                lines,
                                v06_frontend,
                                &mut effect_cleanups,
                            );
                            if v06_frontend {
                                // Vue 3 `watchEffect((onCleanup) => { onCleanup(cb); })`,
                                // `watch(src, (v, o, onCleanup) => { onCleanup(cb); })`,
                                // and Vue 3.5+ `onWatcherCleanup(cb)`.
                                let on_cleanup_param = extract_effect_on_cleanup_param(cb_expr, hook_name);
                                collect_vue_watcher_cleanups(
                                    &fb.statements,
                                    hook_name,
                                    on_cleanup_param,
                                    lines,
                                    &mut effect_cleanups,
                                );
                            }
                            let cleanup_bodies: Vec<&'a [Statement<'a>]> = effect_cleanups
                                .iter()
                                .filter(|c| !c.body.is_empty())
                                .map(|c| c.body)
                                .collect();
                            let has_local_cleanup = !effect_cleanups.is_empty();
                            let effect_tag: &'static str = match hook_name {
                                "useEffect" => "useEffect",
                                "useLayoutEffect" => "useLayoutEffect",
                                "useIsomorphicLayoutEffect" => "useIsomorphicLayoutEffect",
                                "watch" => "watch",
                                _ => "watchEffect",
                            };
                            out.push(ClosureTransition {
                                name: format!("{hook_name}_L{line}"),
                                line,
                                is_async,
                                is_effect_cleanup: false,
                                effect_kind: Some(effect_tag),
                                effect_has_local_cleanup: has_local_cleanup,
                                effect_cleanup_stmts: cleanup_bodies,
                                delegates_to: None,
                                body: &fb.statements,
                            });
                            out.extend(effect_cleanups);
                        }
                    } else if matches!(hook_name, "onScopeDispose" | "onUnmounted" | "onBeforeUnmount")
                        && let Some(cb_expr) = call.arguments.first().and_then(|a| a.as_expression())
                    {
                        if let Some((is_async, span_start, fb)) = extract_fn_or_callback_body(cb_expr) {
                            let line = lines.line_of(span_start);
                            out.push(ClosureTransition {
                                name: format!("{hook_name}_cleanup_L{line}"),
                                line,
                                is_async,
                                is_effect_cleanup: true,
                                effect_kind: None,
                                effect_has_local_cleanup: false,
                                effect_cleanup_stmts: Vec::new(),
                                delegates_to: None,
                                body: &fb.statements,
                            });
                        } else if v06_frontend
                            && let Some(target_fn) = extract_direct_ident_or_expr_fn(cb_expr)
                        {
                            let line = lines.line_of(cb_expr.span().start);
                            out.push(ClosureTransition {
                                name: format!("{hook_name}_cleanup_L{line}"),
                                line,
                                is_async: false,
                                is_effect_cleanup: true,
                                effect_kind: None,
                                effect_has_local_cleanup: false,
                                effect_cleanup_stmts: Vec::new(),
                                delegates_to: Some(target_fn),
                                body: &[],
                            });
                        }
                    }
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(Expression::ObjectExpression(oe)) = &ret.argument {
                    for prop in &oe.properties {
                        if let ObjectPropertyKind::ObjectProperty(op) = prop
                            && let PropertyKey::StaticIdentifier(id) = &op.key
                            && let Some((is_async, span_start, fb)) =
                                extract_fn_or_callback_body(&op.value)
                        {
                            out.push(ClosureTransition {
                                name: id.name.as_str().to_string(),
                                line: lines.line_of(span_start),
                                is_async,
                                is_effect_cleanup: false,
                                effect_kind: None,
                                effect_has_local_cleanup: false,
                                effect_cleanup_stmts: Vec::new(),
                                delegates_to: None,
                                body: &fb.statements,
                            });
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_returned_cleanups<'a>(
    stmts: &'a [Statement<'a>],
    hook_name: &str,
    lines: &LineIndex,
    v06_frontend: bool,
    out: &mut Vec<ClosureTransition<'a>>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    if let Some((is_async, span_start, fb)) = extract_fn_or_callback_body(arg) {
                        let line = lines.line_of(span_start);
                        out.push(ClosureTransition {
                            name: format!("{hook_name}_cleanup_L{line}"),
                            line,
                            is_async,
                            is_effect_cleanup: true,
                            effect_kind: None,
                            effect_has_local_cleanup: false,
                            effect_cleanup_stmts: Vec::new(),
                            delegates_to: None,
                            body: &fb.statements,
                        });
                    } else if v06_frontend
                        && let Some(target_fn) = extract_direct_ident_or_expr_fn(arg)
                    {
                        let line = lines.line_of(arg.span().start);
                        out.push(ClosureTransition {
                            name: format!("{hook_name}_cleanup_L{line}"),
                            line,
                            is_async: false,
                            is_effect_cleanup: true,
                            effect_kind: None,
                            effect_has_local_cleanup: false,
                            effect_cleanup_stmts: Vec::new(),
                            delegates_to: Some(target_fn),
                            body: &[],
                        });
                    }
                }
            }
            Statement::IfStatement(ifs) => {
                if let Statement::BlockStatement(b) = &ifs.consequent {
                    collect_returned_cleanups(&b.body, hook_name, lines, v06_frontend, out);
                }
                if let Some(Statement::BlockStatement(b)) = &ifs.alternate {
                    collect_returned_cleanups(&b.body, hook_name, lines, v06_frontend, out);
                }
            }
            Statement::BlockStatement(b) => {
                collect_returned_cleanups(&b.body, hook_name, lines, v06_frontend, out);
            }
            _ => {}
        }
    }
}

fn extract_direct_ident_or_expr_fn(expr: &Expression<'_>) -> Option<String> {
    match expr {
        Expression::Identifier(id) => Some(id.name.as_str().to_string()),
        Expression::ParenthesizedExpression(p) => extract_direct_ident_or_expr_fn(&p.expression),
        Expression::TSAsExpression(a) => extract_direct_ident_or_expr_fn(&a.expression),
        Expression::ArrowFunctionExpression(af) => {
            if let Some(e) = af.body.as_expression()
                && let Expression::CallExpression(call) = e
                && let Expression::Identifier(id) = &call.callee
            {
                return Some(id.name.as_str().to_string());
            }
            None
        }
        _ => None,
    }
}

pub(crate) fn extract_effect_on_cleanup_param<'a>(
    cb_expr: &'a Expression<'a>,
    hook_name: &str,
) -> Option<&'a str> {
    let param_idx = match hook_name {
        "watchEffect" => 0,
        "watch" => 2,
        _ => return None,
    };
    let params = match cb_expr {
        Expression::ParenthesizedExpression(p) => {
            return extract_effect_on_cleanup_param(&p.expression, hook_name);
        }
        Expression::TSAsExpression(a) => {
            return extract_effect_on_cleanup_param(&a.expression, hook_name);
        }
        Expression::ArrowFunctionExpression(af) => &af.params.items,
        Expression::FunctionExpression(fe) => &fe.params.items,
        _ => return None,
    };
    let param = params.get(param_idx)?;
    if let BindingPattern::BindingIdentifier(bi) = &param.pattern {
        Some(bi.name.as_str())
    } else {
        None
    }
}

fn collect_vue_watcher_cleanups<'a>(
    stmts: &'a [Statement<'a>],
    hook_name: &str,
    on_cleanup_param: Option<&str>,
    lines: &LineIndex,
    out: &mut Vec<ClosureTransition<'a>>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = &es.expression
                    && let Some(cname) = callee_base_name(&call.callee)
                    && (cname == "onWatcherCleanup"
                        || on_cleanup_param.is_some_and(|p| p == cname))
                    && let Some(cb_expr) = call.arguments.first().and_then(|a| a.as_expression())
                {
                    if let Some((is_async, span_start, fb)) = extract_fn_or_callback_body(cb_expr) {
                        let line = lines.line_of(span_start);
                        out.push(ClosureTransition {
                            name: format!("{hook_name}_cleanup_L{line}"),
                            line,
                            is_async,
                            is_effect_cleanup: true,
                            effect_kind: None,
                            effect_has_local_cleanup: false,
                            effect_cleanup_stmts: Vec::new(),
                            delegates_to: None,
                            body: &fb.statements,
                        });
                    } else if let Some(target_fn) = extract_direct_ident_or_expr_fn(cb_expr) {
                        let line = lines.line_of(cb_expr.span().start);
                        out.push(ClosureTransition {
                            name: format!("{hook_name}_cleanup_L{line}"),
                            line,
                            is_async: false,
                            is_effect_cleanup: true,
                            effect_kind: None,
                            effect_has_local_cleanup: false,
                            effect_cleanup_stmts: Vec::new(),
                            delegates_to: Some(target_fn),
                            body: &[],
                        });
                    }
                }
            }
            Statement::BlockStatement(b) => {
                collect_vue_watcher_cleanups(&b.body, hook_name, on_cleanup_param, lines, out);
            }
            Statement::IfStatement(ifs) => {
                if let Statement::BlockStatement(b) = &ifs.consequent {
                    collect_vue_watcher_cleanups(&b.body, hook_name, on_cleanup_param, lines, out);
                }
                if let Some(Statement::BlockStatement(b)) = &ifs.alternate {
                    collect_vue_watcher_cleanups(&b.body, hook_name, on_cleanup_param, lines, out);
                }
            }
            _ => {}
        }
    }
}

fn extract_fn_or_callback_body<'a>(
    expr: &'a Expression<'a>,
) -> Option<(bool, u32, &'a FunctionBody<'a>)> {
    match expr {
        Expression::ParenthesizedExpression(p) => extract_fn_or_callback_body(&p.expression),
        Expression::TSAsExpression(a) => extract_fn_or_callback_body(&a.expression),
        Expression::ArrowFunctionExpression(af) => match &af.body {
            ArrowFunctionBody::FunctionBody(fb) => Some((af.r#async, af.span.start, fb)),
            _ => None,
        },
        Expression::FunctionExpression(fe) => fe
            .body
            .as_ref()
            .map(|fb| (fe.r#async, fe.span.start, fb.as_ref())),
        Expression::CallExpression(call) => {
            if let Some(name) = callee_base_name(&call.callee)
                && matches!(name, "useCallback" | "useMemo")
                && let Some(first) = call.arguments.first().and_then(|a| a.as_expression())
            {
                return extract_fn_or_callback_body(first);
            }
            None
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_ts_closure_unit(
    file: &str,
    src: &str,
    lines: &LineIndex,
    unit: &TopLevelUnit<'_>,
    ts_enums: &BTreeMap<String, Vec<String>>,
    non_throwing: &WorkspaceNonThrowingAsync,
    options: ScanOptions,
    report: &mut AstScanReport,
) {
    let slots = collect_closure_slots(unit.stmts, src, ts_enums, options.heuristic_audit);
    if slots.is_empty() {
        return;
    }

    // Collect local bindings created by workspace-proven non-throwing async factories
    // (e.g., `const cmd = useAtomCommand(...)` — zero user-identifier wordlists!).
    let mut local_total_fns: BTreeSet<String> = BTreeSet::new();
    for stmt in unit.stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for decl in &vd.declarations {
                if let BindingPattern::BindingIdentifier(bi) = &decl.id
                    && let Some(init) = &decl.init
                    && let Some(callee) = extract_direct_call_ident(init)
                    && non_throwing.total_factories.contains(&callee)
                {
                    local_total_fns.insert(bi.name.as_str().to_string());
                }
            }
        }
    }

    let v06_frontend = options.v06_frontend_lifecycle_enabled();
    let mut transitions = Vec::new();
    collect_closure_transitions(unit.stmts, lines, v06_frontend, &mut transitions);
    if transitions.is_empty() {
        return;
    }

    let unit_line = lines.line_of(unit.start_offset);
    let mut setter_to_slot: BTreeMap<String, String> = BTreeMap::new();
    let mut field_tracks: BTreeMap<String, AstStateField> = BTreeMap::new();
    for (name, slot) in &slots {
        if let Some(ref setter) = slot.setter_name {
            setter_to_slot.insert(setter.clone(), name.clone());
        }
        field_tracks.insert(
            name.clone(),
            AstStateField {
                name: name.clone(),
                ty: slot.ty.clone(),
                kind: slot.kind.to_string(),
                populated_in: BTreeSet::new(),
                cleared_in: BTreeSet::new(),
                read_in: BTreeSet::new(),
                guarded_in: BTreeSet::new(),
            },
        );
    }

    let mut methods: Vec<MethodFieldSummary> = Vec::new();
    let mut armed_timers_in: BTreeSet<String> = BTreeSet::new();
    let mut cleared_timers_anywhere = false;
    let mut added_listeners_in: BTreeSet<String> = BTreeSet::new();
    let mut removed_listeners_anywhere = false;
    let mut opened_browser_resources_in: BTreeSet<String> = BTreeSet::new();
    let mut closed_browser_resources_anywhere = false;
    let mut effectful_released_cols: BTreeSet<String> = BTreeSet::new();
    let mut any_col_deleted_or_cleared: BTreeSet<String> = BTreeSet::new();
    // Track per-transition resource flags for 1-hop sibling propagation & effect-cleanup checks
    let mut tr_flags: Vec<(bool, bool, bool, bool, bool, bool)> = Vec::new();

    for tr in &transitions {
        let disc_vars = collect_result_discriminated_vars(tr.body);
        let unrefd_vars = collect_unrefd_timer_vars(tr.body);
        let mut cfg = ClosureMethodCfg::new(
            &slots,
            &setter_to_slot,
            lines,
            &local_total_fns,
            &non_throwing.total_fns,
            &disc_vars,
            &unrefd_vars,
            v06_frontend,
        );
        if let Some(ref target) = tr.delegates_to {
            cfg.sibling_calls.insert(target.clone());
        }
        cfg.analyze_stmts(tr.body, false);

        if cfg.armed_timer {
            armed_timers_in.insert(tr.name.clone());
        }
        if cfg.cleared_timer {
            cleared_timers_anywhere = true;
        }
        if cfg.added_listener {
            added_listeners_in.insert(tr.name.clone());
        }
        if cfg.removed_listener {
            removed_listeners_anywhere = true;
        }
        if cfg.opened_browser_resource {
            opened_browser_resources_in.insert(tr.name.clone());
        }
        if cfg.closed_browser_resource {
            closed_browser_resources_anywhere = true;
        }
        tr_flags.push((
            cfg.armed_timer,
            cfg.cleared_timer,
            cfg.added_listener,
            cfg.removed_listener,
            cfg.opened_browser_resource,
            cfg.closed_browser_resource,
        ));
        effectful_released_cols.extend(cfg.effectful_released_cols.iter().cloned());
        any_col_deleted_or_cleared.extend(cfg.deleted_or_cleared_cols.iter().cloned());

        for f in &cfg.populates {
            if let Some(sf) = field_tracks.get_mut(f) {
                sf.populated_in.insert(tr.name.clone());
            }
        }
        for f in &cfg.clears {
            if let Some(sf) = field_tracks.get_mut(f) {
                sf.cleared_in.insert(tr.name.clone());
            }
        }
        for f in &cfg.reads {
            if let Some(sf) = field_tracks.get_mut(f) {
                sf.read_in.insert(tr.name.clone());
            }
        }
        for f in &cfg.guards {
            if let Some(sf) = field_tracks.get_mut(f) {
                sf.guarded_in.insert(tr.name.clone());
            }
        }

        // Determine whether this transition is a teardown/cleanup
        let whole_clears_res = cfg.whole_clears.iter().any(|f| {
            field_tracks
                .get(f)
                .is_some_and(|sf| matches!(sf.kind.as_str(), "collection" | "timer" | "handle" | "option"))
        });
        let bulk_clears_res = cfg.bulk_clears.iter().any(|f| {
            field_tracks
                .get(f)
                .is_some_and(|sf| matches!(sf.kind.as_str(), "collection" | "timer" | "handle" | "option"))
        });
        let populates_res = cfg.populates.iter().any(|f| {
            field_tracks
                .get(f)
                .is_some_and(|sf| matches!(sf.kind.as_str(), "collection" | "timer" | "handle" | "option"))
        });
        let is_teardown = tr.is_effect_cleanup
            || (whole_clears_res && !populates_res && (bulk_clears_res || cfg.whole_clears.len() >= 2))
            || (options.heuristic_audit
                && is_audit_teardown_name(&tr.name)
                && !cfg.clears.is_empty()
                && !populates_res);

        // Pass C: Early throw state tear
        if !cfg.early_throw_torn_fields.is_empty() {
            let fields: Vec<String> = cfg.early_throw_torn_fields.iter().cloned().collect();
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::EarlyReturnStateTear,
                patterns: Vec::new(),
                language: Language::TypeScript,
                file: file.to_string(),
                line: cfg.first_throw_line.unwrap_or(tr.line),
                type_name: unit.name.clone(),
                method_name: Some(tr.name.clone()),
                caller_scope: Some("closure_unit".to_string()),
                fields: fields.clone(),
                summary: format!(
                    "`{}.{}` mutates closure/hook state [{}] before an unguarded `throw` without `try/finally` rollback",
                    unit.name,
                    tr.name,
                    fields.join(", ")
                ),
                fix_hint: "Wrap state mutation + fallible logic in `try { ... } finally { ... }` or commit state after validation/I/O.".to_string(),
            });
        }

        // Pass D: Async `await` cancel-safety hazard (shared state mutated before `await` without `try/finally`)
        if tr.is_async && !cfg.await_cancel_torn_fields.is_empty() {
            let fields: Vec<String> = cfg.await_cancel_torn_fields.iter().cloned().collect();
            let all_ui_use_state = fields.iter().all(|f| {
                slots.get(f).is_some_and(|s| {
                    s.setter_name.is_some()
                        && s.box_prop.is_none()
                        && matches!(s.kind, "bool" | "option")
                })
            });
            let (severity, patterns) = if all_ui_use_state {
                (Severity::Medium, vec!["ui_state_flag".to_string()])
            } else {
                (Severity::High, Vec::new())
            };
            report.findings.push(AstFinding {
                severity,
                kind: FindingKind::AsyncAwaitCancelUnsafe,
                patterns,
                language: Language::TypeScript,
                file: file.to_string(),
                line: cfg.first_await_hazard_line.unwrap_or(tr.line),
                type_name: unit.name.clone(),
                method_name: Some(tr.name.clone()),
                caller_scope: Some("closure_unit".to_string()),
                fields: fields.clone(),
                summary: format!(
                    "async `{}.{}` mutates closure/hook state [{}] before `await` and clears/restores after `await` without `try/finally` — abort or rejection leaves torn state",
                    unit.name,
                    tr.name,
                    fields.join(", ")
                ),
                fix_hint: "Move cleanup into `finally`, or check `signal.aborted` / monotonic request sequence after every `await`.".to_string(),
            });
        }

        // Pass D2: AbortController armed before `await` without post-await `.aborted` check
        if tr.is_async && !cfg.unchecked_abort_await_fields.is_empty() {
            let fields: Vec<String> = cfg.unchecked_abort_await_fields.iter().cloned().collect();
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::AsyncAwaitCancelUnsafe,
                patterns: vec!["unchecked_abort_after_await".to_string()],
                language: Language::TypeScript,
                file: file.to_string(),
                line: cfg.first_abort_await_line.unwrap_or(tr.line),
                type_name: unit.name.clone(),
                method_name: Some(tr.name.clone()),
                caller_scope: Some("closure_unit".to_string()),
                fields: fields.clone(),
                summary: format!(
                    "async `{}.{}` arms AbortController [{}] before `await` and resumes without checking `.aborted`",
                    unit.name,
                    tr.name,
                    fields.join(", ")
                ),
                fix_hint: "Guard resumption right after `await` with `if (signal.aborted) return;` to prevent stale/interrupted transitions from mutating state.".to_string(),
            });
        }

        // Pass D3 (v0.6 frontend): React/Vue effect inner-async IIFE / local async helper
        // stale-closure race check (mutating state after `await` without cleanup-toggled bool,
        // `.aborted`, cleanup-aborted `AbortController` signal, or ref-counter sequence guard).
        if v06_frontend && tr.effect_kind.is_some() {
            let stale_writes = detect_effect_inner_async_stale_writes(
                tr.body,
                &tr.effect_cleanup_stmts,
                &slots,
                &setter_to_slot,
                lines,
            );
            if let Some((hazard_line, stale_fields)) = stale_writes {
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::AsyncAwaitCancelUnsafe,
                    patterns: vec!["effect_async_stale_closure".to_string()],
                    language: Language::TypeScript,
                    file: file.to_string(),
                    line: hazard_line,
                    type_name: unit.name.clone(),
                    method_name: Some(tr.name.clone()),
                    caller_scope: Some("closure_unit".to_string()),
                    fields: stale_fields.clone(),
                    summary: format!(
                        "`{}.{}` mutates state [{}] after `await` inside an effect async callback without a cleanup-toggled guard, `AbortController`, or request-sequence check — unmount or dependency change causes stale-closure state clobbering",
                        unit.name,
                        tr.name,
                        stale_fields.join(", ")
                    ),
                    fix_hint: "Return an effect cleanup that toggles a local cancellation flag (`let active = true; ... if (!active) return; ... return () => { active = false; };`) or aborts an `AbortController`.".to_string(),
                });
            }
        }

        methods.push(MethodFieldSummary {
            method_name: tr.name.clone(),
            line: tr.line,
            is_async: tr.is_async,
            is_constructor: false,
            is_teardown,
            is_drop_teardown: false,
            is_sink_return: tr.is_effect_cleanup,
            is_fluent_builder_step: false,
            reads: cfg.reads,
            guards: cfg.guards,
            populates: cfg.populates,
            clears: cfg.clears,
            whole_clears: cfg.whole_clears,
            bulk_clears: cfg.bulk_clears,
            self_calls: if v06_frontend {
                cfg.sibling_calls
            } else {
                BTreeSet::new()
            },
            await_points: cfg.await_points,
            early_exits: cfg.early_exits,
        });
    }

    // 1-hop sibling closure call propagation (v0.6 frontend: e.g. `onScopeDispose(() => stop())`,
    // `onScopeDispose(stop)`, `watchEffect(() => start())`) so teardown cleanups and effect resource
    // arming propagate accurately without false positives or missed leaks.
    if v06_frontend {
        let helper_clears: crate::model::HelperClearsMap = methods
            .iter()
            .map(|m| {
                (
                    m.method_name.clone(),
                    (m.clears.clone(), m.whole_clears.clone(), m.bulk_clears.clone()),
                )
            })
            .collect();
        let helper_flags: BTreeMap<String, (bool, bool, bool, bool, bool, bool)> = methods
            .iter()
            .zip(tr_flags.iter())
            .map(|(m, f)| (m.method_name.clone(), *f))
            .collect();
        for (idx, m) in methods.iter_mut().enumerate() {
            let calls: Vec<String> = m.self_calls.iter().cloned().collect();
            for callee in calls {
                if callee == m.method_name {
                    continue;
                }
                if let Some((c, wc, bc)) = helper_clears.get(&callee) {
                    m.clears.extend(c.iter().cloned());
                    m.whole_clears.extend(wc.iter().cloned());
                    m.bulk_clears.extend(bc.iter().cloned());
                    for f in c {
                        if let Some(sf) = field_tracks.get_mut(f) {
                            sf.cleared_in.insert(m.method_name.clone());
                        }
                    }
                }
                if let Some(&(at, ct, al, rl, ob, cb)) = helper_flags.get(&callee) {
                    let f = &mut tr_flags[idx];
                    f.0 |= at;
                    f.1 |= ct;
                    f.2 |= al;
                    f.3 |= rl;
                    f.4 |= ob;
                    f.5 |= cb;
                    if f.0 {
                        armed_timers_in.insert(m.method_name.clone());
                    }
                    if f.1 {
                        cleared_timers_anywhere = true;
                    }
                    if f.2 {
                        added_listeners_in.insert(m.method_name.clone());
                    }
                    if f.3 {
                        removed_listeners_anywhere = true;
                    }
                    if f.4 {
                        opened_browser_resources_in.insert(m.method_name.clone());
                    }
                    if f.5 {
                        closed_browser_resources_anywhere = true;
                    }
                }
            }
        }
    }

    // Pass A: Active closure/hook implicit FSM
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
            patterns: vec!["closure_state_unit".to_string()],
            language: Language::TypeScript,
            file: file.to_string(),
            line: unit_line,
            type_name: unit.name.clone(),
            method_name: None,
            caller_scope: Some("closure_unit".to_string()),
            fields: field_names.clone(),
            summary: format!(
                "function/hook `{}` [closure_state_unit]: ~{combo_states} implicit states across {} active closure/reactive slots [{}]",
                unit.name,
                active_fields.len(),
                field_names.join(", ")
            ),
            fix_hint: format!(
                "Consolidate closure/hook flags into an explicit discriminated-union FSM or `.ilvm` core (run `ilvm fsm-check` on `{}`).",
                unit.name
            ),
        });
        report.matrices.push(TypeStateMatrix {
            file: file.to_string(),
            line: unit_line,
            language: Language::TypeScript,
            type_name: unit.name.clone(),
            suppressed_clippy_bools: false,
            has_teardown_method: has_teardown,
            state_fields: active_fields,
            methods: methods.clone(),
            combo_states,
        });
    } else if options.heuristic_audit {
        let mutated: Vec<AstStateField> = field_tracks
            .values()
            .filter(|f| f.is_mutated())
            .cloned()
            .collect();
        if !mutated.is_empty() && (has_teardown || mutated.len() >= 2) {
            let combo_states = 1u64 << (mutated.len().clamp(1, 30) as u32);
            report.matrices.push(TypeStateMatrix {
                file: file.to_string(),
                line: unit_line,
                language: Language::TypeScript,
                type_name: unit.name.clone(),
                suppressed_clippy_bools: false,
                has_teardown_method: has_teardown,
                state_fields: mutated,
                methods: methods.clone(),
                combo_states,
            });
        }
    }

    // Pass B1: Asymmetric Cleanup across teardown/effect-cleanup transitions
    let teardown_methods: Vec<&MethodFieldSummary> =
        methods.iter().filter(|m| m.is_teardown).collect();
    if !teardown_methods.is_empty() {
        let mut cleared_in_td = BTreeSet::new();
        for tm in &teardown_methods {
            cleared_in_td.extend(tm.clears.iter().cloned());
        }
        let tracked_res: Vec<String> = field_tracks
            .values()
            .filter(|f| {
                matches!(f.kind.as_str(), "collection" | "timer" | "handle")
                    && !f.populated_in.is_empty()
                    && (!f.cleared_in.is_empty() || !f.guarded_in.is_empty() || f.kind == "timer")
            })
            .map(|f| f.name.clone())
            .collect();
        let cleared_tracked_count = tracked_res
            .iter()
            .filter(|name| cleared_in_td.contains(*name))
            .count();

        // Filter 4 (pure control-flow dead-collection liveness, zero wordlists):
        // If teardown sets/clears a monotonic terminal bool latch `b` (never reset in this unit),
        // and a pure non-effectful `collection` slot `c` (not a timer/handle and not holding
        // effectful closeable elements) is ONLY accessed inside non-teardown transitions whose
        // entry statement immediately guards & returns on `b`, then `c` is provably unreachable
        // post-teardown and safe for GC without `.clear()`.
        let terminal_bool_latches: Vec<(String, bool)> = if options.cf_fp_refinement_enabled() {
            field_tracks
                .values()
                .filter_map(|sf| {
                    if sf.kind != "bool" {
                        return None;
                    }
                    if !sf.populated_in.is_empty()
                        && sf.cleared_in.is_empty()
                        && teardown_methods.iter().any(|tm| tm.populates.contains(&sf.name))
                    {
                        Some((sf.name.clone(), true))
                    } else if !sf.cleared_in.is_empty()
                        && sf.populated_in.is_empty()
                        && teardown_methods.iter().any(|tm| tm.clears.contains(&sf.name))
                    {
                        Some((sf.name.clone(), false))
                    } else {
                        None
                    }
                })
                .collect()
        } else {
            Vec::new()
        };

        let uncleaned: Vec<String> = tracked_res
            .into_iter()
            .filter(|name| {
                if cleared_in_td.contains(name) {
                    return false;
                }
                if !terminal_bool_latches.is_empty()
                    && field_tracks
                        .get(name)
                        .is_some_and(|sf| sf.kind == "collection")
                    && !effectful_released_cols.contains(name)
                {
                    let dead_under_latch =
                        terminal_bool_latches.iter().any(|(latch, expect_truthy)| {
                            let mut saw_guarded_user = false;
                            for (tr, m) in transitions.iter().zip(methods.iter()) {
                                if m.is_teardown {
                                    continue;
                                }
                                let uses_col = m.reads.contains(name)
                                    || m.guards.contains(name)
                                    || m.populates.contains(name)
                                    || m.clears.contains(name);
                                if uses_col {
                                    if !stmts_entry_guards_terminal_bool(
                                        tr.body,
                                        latch,
                                        *expect_truthy,
                                    ) {
                                        return false;
                                    }
                                    saw_guarded_user = true;
                                }
                            }
                            saw_guarded_user
                        });
                    if dead_under_latch {
                        return false;
                    }
                }
                true
            })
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
                language: Language::TypeScript,
                file: file.to_string(),
                line: unit_line,
                type_name: unit.name.clone(),
                method_name: Some(td_names.join(",")),
                caller_scope: Some("closure_unit".to_string()),
                fields: uncleaned.clone(),
                summary: format!(
                    "function/hook `{}` cleanup [{}] does not clear tracked resource(s)/map(s)/timer(s) [{}]",
                    unit.name,
                    td_names.join(", "),
                    uncleaned.join(", ")
                ),
                fix_hint: "Delete/clear Map/Set entries, abort AbortControllers, and clear timers in every cleanup path.".to_string(),
            });
        }
    }

    // Pass B2: Uncleaned timers, DOM event listeners, or persistent browser resources
    let mut reported_timer_leak = false;
    let mut reported_listener_leak = false;
    let mut reported_browser_res_leak = false;
    if !armed_timers_in.is_empty() && !cleared_timers_anywhere {
        reported_timer_leak = true;
        let armed: Vec<String> = armed_timers_in.iter().cloned().collect();
        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::AsymmetricCleanup,
            patterns: Vec::new(),
            language: Language::TypeScript,
            file: file.to_string(),
            line: unit_line,
            type_name: unit.name.clone(),
            method_name: Some(armed.join(",")),
            caller_scope: Some("closure_unit".to_string()),
            fields: vec!["timer".to_string()],
            summary: format!(
                "function/hook `{}` arms `setInterval`/`setTimeout` in [{}] without any `clearInterval`/`clearTimeout` cleanup",
                unit.name,
                armed.join(", ")
            ),
            fix_hint: "Clear timer handles inside effect cleanup / dispose callbacks.".to_string(),
        });
    }
    if !added_listeners_in.is_empty() && !removed_listeners_anywhere {
        reported_listener_leak = true;
        let added: Vec<String> = added_listeners_in.iter().cloned().collect();
        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::AsymmetricCleanup,
            patterns: Vec::new(),
            language: Language::TypeScript,
            file: file.to_string(),
            line: unit_line,
            type_name: unit.name.clone(),
            method_name: Some(added.join(",")),
            caller_scope: Some("closure_unit".to_string()),
            fields: vec!["event_listener".to_string()],
            summary: format!(
                "function/hook `{}` registers `addEventListener` in [{}] without any matching `removeEventListener` cleanup",
                unit.name,
                added.join(", ")
            ),
            fix_hint: "Remove registered event listeners inside effect cleanup / unmount callbacks.".to_string(),
        });
    }
    if v06_frontend && !opened_browser_resources_in.is_empty() && !closed_browser_resources_anywhere {
        reported_browser_res_leak = true;
        let opened: Vec<String> = opened_browser_resources_in.iter().cloned().collect();
        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::AsymmetricCleanup,
            patterns: vec!["browser_resource_missing_cleanup".to_string()],
            language: Language::TypeScript,
            file: file.to_string(),
            line: unit_line,
            type_name: unit.name.clone(),
            method_name: Some(opened.join(",")),
            caller_scope: Some("closure_unit".to_string()),
            fields: vec!["browser_resource".to_string()],
            summary: format!(
                "function/hook `{}` opens a persistent browser resource (`WebSocket`/`EventSource`/`Worker`/Observer) in [{}] without any `.close()`/`.terminate()`/`.disconnect()` cleanup",
                unit.name,
                opened.join(", ")
            ),
            fix_hint: "Close or disconnect the browser resource inside the effect cleanup (`return () => ...`) or `onScopeDispose`/`onUnmounted` callback.".to_string(),
        });
    }

    // Pass B2b (v0.6 frontend): Effect-scoped missing dispose cleanup — even if a manual `stop()`
    // helper exists elsewhere, a React `useEffect`/`useLayoutEffect` or Vue `watchEffect`/`watch`
    // that arms a persistent timer, listener, or WebSocket/Observer without registering an effect
    // cleanup (`return () => ...` / `onCleanup` / `onWatcherCleanup`) or Vue scope dispose
    // (`onScopeDispose` / `onUnmounted`) leaks on React StrictMode remount or Vue scope disposal.
    if v06_frontend {
        let has_scope_dispose = transitions.iter().any(|t| {
            t.is_effect_cleanup
                && (t.name.starts_with("onScopeDispose")
                    || t.name.starts_with("onUnmounted")
                    || t.name.starts_with("onBeforeUnmount"))
        });
        for (idx, tr) in transitions.iter().enumerate() {
            let Some(ekind) = tr.effect_kind else {
                continue;
            };
            if tr.effect_has_local_cleanup {
                continue;
            }
            let is_vue_watcher = matches!(ekind, "watch" | "watchEffect");
            if is_vue_watcher && has_scope_dispose {
                continue;
            }
            let (armed_t, cleared_t, added_l, removed_l, opened_r, closed_r) = tr_flags[idx];
            let mut missing_kinds = Vec::new();
            if armed_t && !cleared_t && !reported_timer_leak {
                missing_kinds.push("timer".to_string());
            }
            if added_l && !removed_l && !reported_listener_leak {
                missing_kinds.push("event_listener".to_string());
            }
            if opened_r && !closed_r && !reported_browser_res_leak {
                missing_kinds.push("browser_resource".to_string());
            }
            if !missing_kinds.is_empty() {
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::AsymmetricCleanup,
                    patterns: vec!["effect_missing_dispose_cleanup".to_string()],
                    language: Language::TypeScript,
                    file: file.to_string(),
                    line: tr.line,
                    type_name: unit.name.clone(),
                    method_name: Some(tr.name.clone()),
                    caller_scope: Some("closure_unit".to_string()),
                    fields: missing_kinds.clone(),
                    summary: format!(
                        "`{}.{}` arms persistent resource(s) [{}] inside `{ekind}` without registering an effect cleanup or scope dispose hook — leaks on remount/StrictMode/unmount",
                        unit.name,
                        tr.name,
                        missing_kinds.join(", ")
                    ),
                    fix_hint: "Return a cleanup function from `useEffect` (`return () => { ... }`) or register `onScopeDispose`/`onWatcherCleanup` in Vue composables.".to_string(),
                });
            }
        }
    }

    // Pass B3: Missing Map/Set entry deletion after effectful entry disposal (e.g. `const d = map.get(k); d?.()` without `map.delete(k)`)
    if !effectful_released_cols.is_empty() {
        let leaked_cols: Vec<String> = effectful_released_cols
            .into_iter()
            .filter(|col| {
                field_tracks
                    .get(col)
                    .is_some_and(|sf| sf.kind == "collection" && !sf.populated_in.is_empty())
                    && !any_col_deleted_or_cleared.contains(col)
            })
            .collect();
        if !leaked_cols.is_empty() {
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::MissingTeardownCleanup,
                patterns: Vec::new(),
                language: Language::TypeScript,
                file: file.to_string(),
                line: unit_line,
                type_name: unit.name.clone(),
                method_name: None,
                caller_scope: Some("closure_unit".to_string()),
                fields: leaked_cols.clone(),
                summary: format!(
                    "function/hook `{}` disposes entries fetched from [{}] without removing them via `.delete()` or `.clear()`",
                    unit.name,
                    leaked_cols.join(", ")
                ),
                fix_hint: "Remove disposed entries from the Map/Set (`.delete(key)` / `.clear()`) so completed subscriptions/resources do not leak.".to_string(),
            });
        }
    }
}

struct ClosureMethodCfg<'a> {
    slots: &'a BTreeMap<String, ClosureSlot>,
    setter_to_slot: &'a BTreeMap<String, String>,
    lines: &'a LineIndex,
    local_total_fns: &'a BTreeSet<String>,
    workspace_total_fns: &'a BTreeSet<String>,
    result_discrim_vars: &'a BTreeSet<String>,
    unrefd_timer_vars: &'a BTreeSet<String>,
    v06_frontend: bool,
    suppress_await_throw: bool,

    reads: BTreeSet<String>,
    guards: BTreeSet<String>,
    populates: BTreeSet<String>,
    clears: BTreeSet<String>,
    whole_clears: BTreeSet<String>,
    bulk_clears: BTreeSet<String>,
    sibling_calls: BTreeSet<String>,
    local_abort_vars: BTreeSet<String>,
    fetched_col_vars: BTreeMap<String, String>,
    effectful_released_cols: BTreeSet<String>,
    deleted_or_cleared_cols: BTreeSet<String>,

    await_points: usize,
    early_exits: usize,
    armed_timer: bool,
    cleared_timer: bool,
    added_listener: bool,
    removed_listener: bool,
    opened_browser_resource: bool,
    closed_browser_resource: bool,

    in_guard: bool,
    currently_mutated: BTreeSet<String>,
    mutated_before_await: BTreeSet<String>,
    armed_abort_slots: BTreeSet<String>,
    armed_abort_before_await: BTreeSet<String>,
    saw_aborted_check_after_await: bool,
    unchecked_abort_await_fields: BTreeSet<String>,
    first_abort_await_line: Option<usize>,

    early_throw_torn_fields: BTreeSet<String>,
    first_throw_line: Option<usize>,
    await_cancel_torn_fields: BTreeSet<String>,
    first_await_hazard_line: Option<usize>,
}

impl<'a> ClosureMethodCfg<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        slots: &'a BTreeMap<String, ClosureSlot>,
        setter_to_slot: &'a BTreeMap<String, String>,
        lines: &'a LineIndex,
        local_total_fns: &'a BTreeSet<String>,
        workspace_total_fns: &'a BTreeSet<String>,
        result_discrim_vars: &'a BTreeSet<String>,
        unrefd_timer_vars: &'a BTreeSet<String>,
        v06_frontend: bool,
    ) -> Self {
        Self {
            slots,
            setter_to_slot,
            lines,
            local_total_fns,
            workspace_total_fns,
            result_discrim_vars,
            unrefd_timer_vars,
            v06_frontend,
            suppress_await_throw: false,
            reads: BTreeSet::new(),
            guards: BTreeSet::new(),
            populates: BTreeSet::new(),
            clears: BTreeSet::new(),
            whole_clears: BTreeSet::new(),
            bulk_clears: BTreeSet::new(),
            sibling_calls: BTreeSet::new(),
            local_abort_vars: BTreeSet::new(),
            fetched_col_vars: BTreeMap::new(),
            effectful_released_cols: BTreeSet::new(),
            deleted_or_cleared_cols: BTreeSet::new(),
            await_points: 0,
            early_exits: 0,
            armed_timer: false,
            cleared_timer: false,
            added_listener: false,
            removed_listener: false,
            opened_browser_resource: false,
            closed_browser_resource: false,
            in_guard: false,
            currently_mutated: BTreeSet::new(),
            mutated_before_await: BTreeSet::new(),
            armed_abort_slots: BTreeSet::new(),
            armed_abort_before_await: BTreeSet::new(),
            saw_aborted_check_after_await: false,
            unchecked_abort_await_fields: BTreeSet::new(),
            first_abort_await_line: None,
            early_throw_torn_fields: BTreeSet::new(),
            first_throw_line: None,
            await_cancel_torn_fields: BTreeSet::new(),
            first_await_hazard_line: None,
        }
    }

    fn analyze_stmts(&mut self, stmts: &[Statement<'_>], in_try_finally: bool) {
        for s in stmts {
            self.analyze_stmt(s, in_try_finally);
        }
        if !self.armed_abort_before_await.is_empty() && !self.saw_aborted_check_after_await {
            self.unchecked_abort_await_fields
                .extend(self.armed_abort_before_await.iter().cloned());
        }
    }

    fn analyze_stmt(&mut self, stmt: &Statement<'_>, in_try_finally: bool) {
        match stmt {
            Statement::BlockStatement(b) => {
                for s in &b.body {
                    self.analyze_stmt(s, in_try_finally);
                }
            }
            Statement::ExpressionStatement(es) => self.analyze_expr(&es.expression, in_try_finally),
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init {
                        let mut skip_unrefd_timeout = false;
                        let mut suppress_res_await = false;
                        if let BindingPattern::BindingIdentifier(bi) = &decl.id {
                            let vname = bi.name.as_str();
                            if let Some(col) = extract_local_col_get(init, self.slots) {
                                self.fetched_col_vars.insert(vname.to_string(), col);
                            }
                            if self.result_discrim_vars.contains(vname) {
                                suppress_res_await = true;
                            }
                            if self.unrefd_timer_vars.contains(vname)
                                && is_direct_set_timeout_expr(init)
                            {
                                skip_unrefd_timeout = true;
                            }
                            if self.v06_frontend && is_new_abort_controller(init) {
                                self.local_abort_vars.insert(vname.to_string());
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
                }
            }
            Statement::ThrowStatement(th) => {
                self.early_exits += 1;
                self.analyze_expr(&th.argument, in_try_finally);
                if !in_try_finally && !self.currently_mutated.is_empty() {
                    let line = self.lines.line_of(th.span.start);
                    for f in &self.currently_mutated {
                        self.early_throw_torn_fields.insert(f.clone());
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
                if !self.armed_abort_before_await.is_empty()
                    && (expr_checks_aborted(&ifs.test)
                        || (self.v06_frontend
                            && self.expr_checks_abort_identity(&ifs.test)))
                {
                    self.saw_aborted_check_after_await = true;
                }
                self.in_guard = prev;

                let before = self.currently_mutated.clone();
                self.analyze_stmt(&ifs.consequent, in_try_finally);
                let then_after = self.currently_mutated.clone();
                let else_after = if let Some(alt) = &ifs.alternate {
                    self.currently_mutated = before.clone();
                    self.analyze_stmt(alt, in_try_finally);
                    self.currently_mutated.clone()
                } else {
                    before
                };
                self.currently_mutated = then_after.union(&else_after).cloned().collect();
            }
            Statement::TryStatement(ts) => {
                let guarded = in_try_finally || ts.finalizer.is_some() || ts.handler.is_some();
                for s in &ts.block.body {
                    self.analyze_stmt(s, guarded);
                }
                if let Some(h) = &ts.handler {
                    for s in &h.body.body {
                        self.analyze_stmt(s, in_try_finally || ts.finalizer.is_some());
                    }
                }
                if let Some(fin) = &ts.finalizer {
                    for s in &fin.body {
                        self.analyze_stmt(s, true);
                    }
                }
            }
            Statement::WhileStatement(ws) => {
                let prev = self.in_guard;
                self.in_guard = true;
                self.analyze_expr(&ws.test, in_try_finally);
                self.in_guard = prev;
                self.analyze_stmt(&ws.body, in_try_finally);
            }
            Statement::ForStatement(fs) => {
                if let Some(t) = &fs.test {
                    let prev = self.in_guard;
                    self.in_guard = true;
                    self.analyze_expr(t, in_try_finally);
                    self.in_guard = prev;
                }
                self.analyze_stmt(&fs.body, in_try_finally);
            }
            Statement::ForOfStatement(fo) => {
                self.analyze_expr(&fo.right, in_try_finally);
                self.analyze_stmt(&fo.body, in_try_finally);
            }
            Statement::SwitchStatement(sw) => {
                let prev = self.in_guard;
                self.in_guard = true;
                self.analyze_expr(&sw.discriminant, in_try_finally);
                self.in_guard = prev;
                for c in &sw.cases {
                    for s in &c.consequent {
                        self.analyze_stmt(s, in_try_finally);
                    }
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
                if let Some(slot_name) = self.extract_assign_slot(&ae.left) {
                    let line = self.lines.line_of(ae.span.start);
                    let is_abort_ctor = is_new_abort_controller(&ae.right)
                        || (self.v06_frontend
                            && matches!(
                                &ae.right,
                                Expression::Identifier(id)
                                    if self.local_abort_vars.contains(id.name.as_str())
                            ));
                    let is_clear = self.expr_is_clear_for_slot(&slot_name, &ae.right);
                    if is_clear {
                        let is_bulk = matches!(&ae.right, Expression::NewExpression(_));
                        self.record_clear(&slot_name, line, in_try_finally, true, is_bulk);
                        self.armed_abort_slots.remove(&slot_name);
                    } else {
                        self.record_populate(&slot_name);
                        if is_abort_ctor {
                            self.armed_abort_slots.insert(slot_name);
                        }
                    }
                }
            }
            Expression::AwaitExpression(aw) => {
                let suppress_this = self.suppress_await_throw
                    || expr_is_non_throwing_await_ts(
                        &aw.argument,
                        self.local_total_fns,
                        self.workspace_total_fns,
                    );
                let prev_sup = self.suppress_await_throw;
                self.suppress_await_throw = false;
                self.analyze_expr(&aw.argument, in_try_finally);
                self.suppress_await_throw = prev_sup;
                self.await_points += 1;
                let line = self.lines.line_of(aw.span.start);
                if !in_try_finally && !suppress_this && !self.currently_mutated.is_empty() {
                    for f in &self.currently_mutated {
                        self.mutated_before_await.insert(f.clone());
                    }
                    if self.first_await_hazard_line.is_none() {
                        self.first_await_hazard_line = Some(line);
                    }
                }
                if !self.armed_abort_slots.is_empty() {
                    for f in &self.armed_abort_slots {
                        self.armed_abort_before_await.insert(f.clone());
                    }
                    if self.first_abort_await_line.is_none() {
                        self.first_abort_await_line = Some(line);
                    }
                }
            }
            Expression::CallExpression(call) => {
                // Node.js `setTimeout(fn, delay).unref()` — fire-and-forget non-ref'd one-shot timer
                if is_unrefd_set_timeout_call(&call.callee) {
                    return;
                }
                let line = self.lines.line_of(call.span.start);
                // Direct `setTimeout`/`clearTimeout`/`setInterval`/`clearInterval`/`requestAnimationFrame`
                if let Expression::Identifier(id) = &call.callee {
                    let name = id.name.as_str();
                    if is_persistent_or_deferred_timer_call(name, call) {
                        self.armed_timer = true;
                    } else if matches!(name, "clearInterval" | "clearTimeout" | "cancelAnimationFrame")
                    {
                        self.cleared_timer = true;
                        for arg in &call.arguments {
                            if let Some(e) = arg.as_expression() {
                                if let Some(slot_name) = self.extract_read_slot(e) {
                                    self.record_clear(&slot_name, line, in_try_finally, true, true);
                                } else if let Expression::Identifier(vid) = e
                                    && let Some(col) = self.fetched_col_vars.get(vid.name.as_str()).cloned()
                                {
                                    self.effectful_released_cols.insert(col);
                                }
                            }
                        }
                    } else if let Some(slot_name) = self.setter_to_slot.get(name).cloned() {
                        // React `setX(val)` call
                        let first_arg = call.arguments.first().and_then(|a| a.as_expression());
                        let is_clear = first_arg
                            .is_some_and(|e| self.expr_is_clear_for_slot(&slot_name, e));
                        if is_clear {
                            self.record_clear(&slot_name, line, in_try_finally, true, false);
                        } else {
                            self.record_populate(&slot_name);
                        }
                    } else if let Some(col) = self.fetched_col_vars.get(name).cloned() {
                        // Calling a disposer function fetched from a Map (e.g. `const dispose = disposers.get(k); dispose()`)
                        self.effectful_released_cols.insert(col);
                    } else if self.v06_frontend {
                        self.sibling_calls.insert(name.to_string());
                    }
                }

                // Member calls: `map.set(...)`, `map.delete(...)`, `map.clear()`, `ac.abort()`, `el.addEventListener(...)`
                if let Some((obj, method)) = extract_member_callee(&call.callee) {
                    if is_persistent_or_deferred_timer_call(method.as_str(), call) {
                        self.armed_timer = true;
                    } else if matches!(
                        method.as_str(),
                        "clearInterval" | "clearTimeout" | "cancelAnimationFrame"
                    ) {
                        self.cleared_timer = true;
                        if self.v06_frontend {
                            for arg in &call.arguments {
                                if let Some(e) = arg.as_expression() {
                                    if let Some(slot_name) = self.extract_read_slot(e) {
                                        self.record_clear(&slot_name, line, in_try_finally, true, true);
                                    } else if let Expression::Identifier(vid) = e
                                        && let Some(col) =
                                            self.fetched_col_vars.get(vid.name.as_str()).cloned()
                                    {
                                        self.effectful_released_cols.insert(col);
                                    }
                                }
                            }
                        }
                    } else if method == "addEventListener"
                        && !is_auto_disposing_listener_call(call)
                    {
                        self.added_listener = true;
                    } else if method == "removeEventListener" {
                        self.removed_listener = true;
                    } else if self.v06_frontend
                        && matches!(method.as_str(), "close" | "terminate" | "disconnect")
                    {
                        self.closed_browser_resource = true;
                    }

                    if let Expression::Identifier(vid) = obj
                        && let Some(col) = self.fetched_col_vars.get(vid.name.as_str()).cloned()
                        && matches!(
                            method.as_str(),
                            "close" | "abort" | "destroy" | "cancel" | "dispose" | "terminate" | "disconnect"
                        )
                    {
                        self.effectful_released_cols.insert(col);
                    }

                    if let Some(slot_name) = self.extract_read_slot(obj) {
                        for arg in &call.arguments {
                            self.analyze_arg(arg, in_try_finally);
                        }
                        match method.as_str() {
                            "set" | "add" | "push" | "unshift" => {
                                self.record_populate(&slot_name);
                                return;
                            }
                            "clear" | "abort" | "close" | "cancel" | "dispose" | "disconnect" => {
                                self.record_clear(&slot_name, line, in_try_finally, true, true);
                                self.deleted_or_cleared_cols.insert(slot_name);
                                return;
                            }
                            "delete" => {
                                self.record_clear(&slot_name, line, in_try_finally, false, false);
                                self.deleted_or_cleared_cols.insert(slot_name);
                                return;
                            }
                            _ => {
                                self.record_read(&slot_name);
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
                    // Optional call `dispose?.()` on a disposer fetched from a Map!
                    if let Expression::Identifier(id) = &call.callee
                        && let Some(col) = self.fetched_col_vars.get(id.name.as_str()).cloned()
                    {
                        self.effectful_released_cols.insert(col);
                    }
                    if let Some((obj, method)) = extract_member_callee(&call.callee) {
                        if self.v06_frontend
                            && matches!(method.as_str(), "close" | "terminate" | "disconnect")
                        {
                            self.closed_browser_resource = true;
                        }
                        if let Some(slot_name) = self.extract_read_slot(obj) {
                            match method.as_str() {
                                "clear" | "abort" | "close" | "cancel" | "dispose" | "disconnect" => {
                                    self.record_clear(&slot_name, line, in_try_finally, true, true);
                                    self.deleted_or_cleared_cols.insert(slot_name);
                                    return;
                                }
                                "delete" => {
                                    self.record_clear(&slot_name, line, in_try_finally, false, false);
                                    self.deleted_or_cleared_cols.insert(slot_name);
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
            Expression::Identifier(id) => {
                if let Some(slot) = self.slots.get(id.name.as_str())
                    && slot.box_prop.is_none()
                {
                    self.record_read(&slot.name);
                }
            }
            Expression::StaticMemberExpression(sm) => {
                if let Some(slot_name) = self.extract_read_slot(expr) {
                    self.record_read(&slot_name);
                } else {
                    self.analyze_expr(&sm.object, in_try_finally);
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
                self.analyze_expr(&pe.expression, in_try_finally)
            }
            Expression::TSAsExpression(a) => self.analyze_expr(&a.expression, in_try_finally),
            Expression::TSNonNullExpression(n) => self.analyze_expr(&n.expression, in_try_finally),
            Expression::NewExpression(ne) => {
                for arg in &ne.arguments {
                    self.analyze_arg(arg, in_try_finally);
                }
                if self.v06_frontend {
                    if is_persistent_browser_resource_ctor(expr) {
                        self.opened_browser_resource = true;
                    }
                    if is_sync_throwing_browser_ctor(expr)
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
            }
            Expression::ArrowFunctionExpression(af) => {
                // Walk inner `.then`/`.catch`/`.finally`/event callbacks so ref/slot mutations inside them are visible
                match &af.body {
                    ArrowFunctionBody::FunctionBody(fb) => {
                        for s in &fb.statements {
                            self.analyze_stmt(s, in_try_finally);
                        }
                    }
                    other => {
                        if let Some(e) = other.as_expression() {
                            self.analyze_expr(e, in_try_finally);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn analyze_arg(&mut self, arg: &Argument<'_>, in_try_finally: bool) {
        if let Some(e) = arg.as_expression() {
            self.analyze_expr(e, in_try_finally);
        }
    }

    fn extract_assign_slot(&self, target: &AssignmentTarget<'_>) -> Option<String> {
        match target {
            AssignmentTarget::AssignmentTargetIdentifier(id) => {
                let s = self.slots.get(id.name.as_str())?;
                if s.box_prop.is_none() {
                    Some(s.name.clone())
                } else {
                    None
                }
            }
            AssignmentTarget::StaticMemberExpression(sm) => {
                if let Expression::Identifier(id) = &sm.object
                    && let Some(slot) = self.slots.get(id.name.as_str())
                    && slot.box_prop == Some(sm.property.name.as_str())
                {
                    return Some(slot.name.clone());
                }
                None
            }
            _ => None,
        }
    }

    fn extract_read_slot(&self, expr: &Expression<'_>) -> Option<String> {
        match expr {
            Expression::Identifier(id) => {
                let s = self.slots.get(id.name.as_str())?;
                if s.box_prop.is_none() {
                    Some(s.name.clone())
                } else {
                    None
                }
            }
            Expression::StaticMemberExpression(sm) => {
                if let Expression::Identifier(id) = &sm.object
                    && let Some(slot) = self.slots.get(id.name.as_str())
                    && slot.box_prop == Some(sm.property.name.as_str())
                {
                    return Some(slot.name.clone());
                }
                None
            }
            Expression::ParenthesizedExpression(p) => self.extract_read_slot(&p.expression),
            Expression::TSNonNullExpression(n) => self.extract_read_slot(&n.expression),
            _ => None,
        }
    }

    fn expr_is_clear_for_slot(&self, slot_name: &str, expr: &Expression<'_>) -> bool {
        let init_true = self
            .slots
            .get(slot_name)
            .is_some_and(|s| s.bool_initial_true);
        match expr {
            Expression::BooleanLiteral(b) => {
                if init_true {
                    b.value
                } else {
                    !b.value
                }
            }
            Expression::NullLiteral(_) => true,
            Expression::Identifier(id) if id.name == "undefined" => true,
            Expression::NewExpression(ne) => {
                matches!(&ne.callee, Expression::Identifier(id) if matches!(id.name.as_str(), "Map" | "Set") && ne.arguments.is_empty())
            }
            _ => false,
        }
    }

    fn record_populate(&mut self, slot: &str) {
        self.populates.insert(slot.to_string());
        self.currently_mutated.insert(slot.to_string());
    }

    fn record_clear(
        &mut self,
        slot: &str,
        line: usize,
        in_try_finally: bool,
        is_whole: bool,
        is_bulk: bool,
    ) {
        self.clears.insert(slot.to_string());
        if is_whole {
            self.whole_clears.insert(slot.to_string());
        }
        if is_bulk {
            self.bulk_clears.insert(slot.to_string());
        }
        self.currently_mutated.remove(slot);
        if !in_try_finally && self.mutated_before_await.contains(slot) {
            self.await_cancel_torn_fields.insert(slot.to_string());
            if self.first_await_hazard_line.is_none() {
                self.first_await_hazard_line = Some(line);
            }
        }
    }

    fn record_read(&mut self, slot: &str) {
        self.reads.insert(slot.to_string());
        if self.in_guard {
            self.guards.insert(slot.to_string());
        }
    }

    fn expr_checks_abort_identity(&self, expr: &Expression<'_>) -> bool {
        match expr {
            Expression::ParenthesizedExpression(p) => self.expr_checks_abort_identity(&p.expression),
            Expression::UnaryExpression(u) => self.expr_checks_abort_identity(&u.argument),
            Expression::LogicalExpression(l) => {
                self.expr_checks_abort_identity(&l.left) || self.expr_checks_abort_identity(&l.right)
            }
            Expression::BinaryExpression(be) => {
                let left_is_abort_var = matches!(
                    &be.left,
                    Expression::Identifier(id) if self.local_abort_vars.contains(id.name.as_str())
                );
                let right_is_abort_var = matches!(
                    &be.right,
                    Expression::Identifier(id) if self.local_abort_vars.contains(id.name.as_str())
                );
                let left_is_slot = self
                    .extract_read_slot(&be.left)
                    .is_some_and(|s| self.armed_abort_before_await.contains(&s));
                let right_is_slot = self
                    .extract_read_slot(&be.right)
                    .is_some_and(|s| self.armed_abort_before_await.contains(&s));
                (left_is_abort_var && right_is_slot) || (right_is_abort_var && left_is_slot)
            }
            _ => false,
        }
    }
}

/// Official WHATWG Web API constructors specified to throw synchronously on invalid URL/syntax/protocol
/// (zero user-identifier wordlists; 100% alpha-invariant).
pub(crate) fn is_sync_throwing_browser_ctor(expr: &Expression<'_>) -> bool {
    let Expression::NewExpression(ne) = expr else {
        return false;
    };
    let name = match &ne.callee {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(sm) => match &sm.object {
            Expression::Identifier(obj)
                if matches!(obj.name.as_str(), "window" | "globalThis" | "self") =>
            {
                Some(sm.property.name.as_str())
            }
            _ => None,
        },
        _ => None,
    };
    matches!(name, Some("WebSocket" | "Worker" | "EventSource" | "URL"))
}

/// Official WHATWG / W3C browser constructors that allocate long-lived connections/workers/observers
/// requiring explicit `.close()` / `.terminate()` / `.disconnect()` teardown (zero wordlists).
pub(crate) fn is_persistent_browser_resource_ctor(expr: &Expression<'_>) -> bool {
    let Expression::NewExpression(ne) = expr else {
        return false;
    };
    let name = match &ne.callee {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(sm) => match &sm.object {
            Expression::Identifier(obj)
                if matches!(obj.name.as_str(), "window" | "globalThis" | "self") =>
            {
                Some(sm.property.name.as_str())
            }
            _ => None,
        },
        _ => None,
    };
    matches!(
        name,
        Some(
            "WebSocket"
                | "EventSource"
                | "Worker"
                | "BroadcastChannel"
                | "MutationObserver"
                | "ResizeObserver"
                | "IntersectionObserver"
        )
    )
}

/// Zero-wordlist, alpha-invariant analyzer for inner async IIFEs and invoked local async helpers
/// inside React `useEffect`/`useLayoutEffect` and Vue `watch`/`watchEffect` bodies.
/// Detects state mutations after `await` that lack a cleanup-toggled local boolean guard,
/// an `.aborted` / cleanup-aborted `AbortController` signal guard, or a ref-counter sequence guard.
fn detect_effect_inner_async_stale_writes(
    effect_stmts: &[Statement<'_>],
    cleanup_bodies: &[&[Statement<'_>]],
    slots: &BTreeMap<String, ClosureSlot>,
    setter_to_slot: &BTreeMap<String, String>,
    lines: &LineIndex,
) -> Option<(usize, Vec<String>)> {
    let mut local_lets: BTreeSet<String> = BTreeSet::new();
    let mut local_aborts: BTreeSet<String> = BTreeSet::new();
    let mut local_signal_to_abort: BTreeMap<String, String> = BTreeMap::new();
    let mut updated_ref_slots: BTreeSet<String> = BTreeSet::new();
    let mut local_async_fns: BTreeMap<String, &[Statement<'_>]> = BTreeMap::new();
    let mut called_local_fns: BTreeSet<String> = BTreeSet::new();
    let mut inner_async_bodies: Vec<&[Statement<'_>]> = Vec::new();

    for stmt in effect_stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let BindingPattern::BindingIdentifier(bi) = &decl.id {
                        let name = bi.name.as_str().to_string();
                        if vd.kind == VariableDeclarationKind::Let {
                            local_lets.insert(name.clone());
                        }
                        if let Some(init) = &decl.init {
                            if is_new_abort_controller(init) {
                                local_aborts.insert(name.clone());
                            } else if let Expression::StaticMemberExpression(sm) = init
                                && sm.property.name == "signal"
                                && let Expression::Identifier(cid) = &sm.object
                                && local_aborts.contains(cid.name.as_str())
                            {
                                local_signal_to_abort
                                    .insert(name.clone(), cid.name.as_str().to_string());
                            } else if let Some((true, _, fb)) = extract_fn_or_callback_body(init) {
                                local_async_fns.insert(name.clone(), &fb.statements);
                            }
                            collect_ref_updates_expr(init, slots, &mut updated_ref_slots);
                            collect_iife_and_calls_expr(
                                init,
                                &mut inner_async_bodies,
                                &mut called_local_fns,
                            );
                        }
                    } else if let BindingPattern::ObjectPattern(op) = &decl.id
                        && let Some(Expression::Identifier(cid)) = &decl.init
                        && local_aborts.contains(cid.name.as_str())
                    {
                        for prop in &op.properties {
                            if let PropertyKey::StaticIdentifier(k) = &prop.key
                                && k.name == "signal"
                                && let BindingPattern::BindingIdentifier(bi) = &prop.value
                            {
                                local_signal_to_abort.insert(
                                    bi.name.as_str().to_string(),
                                    cid.name.as_str().to_string(),
                                );
                            }
                        }
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if f.r#async
                    && let Some(id) = &f.id
                    && let Some(body) = &f.body
                {
                    local_async_fns.insert(id.name.as_str().to_string(), &body.statements);
                }
            }
            Statement::ExpressionStatement(es) => {
                collect_ref_updates_expr(&es.expression, slots, &mut updated_ref_slots);
                collect_iife_and_calls_expr(
                    &es.expression,
                    &mut inner_async_bodies,
                    &mut called_local_fns,
                );
            }
            _ => {}
        }
    }

    for fname in &called_local_fns {
        if let Some(body) = local_async_fns.get(fname) {
            inner_async_bodies.push(body);
        }
    }
    if inner_async_bodies.is_empty() {
        return None;
    }

    // Collect cancellation tokens actually mutated/aborted inside this effect's cleanup closure(s)
    let mut cleanup_toggled_flags: BTreeSet<String> = BTreeSet::new();
    let mut cleanup_aborted_ctrls: BTreeSet<String> = BTreeSet::new();
    for cbody in cleanup_bodies {
        collect_cleanup_tokens_stmts(
            cbody,
            &local_lets,
            &local_aborts,
            &mut cleanup_toggled_flags,
            &mut cleanup_aborted_ctrls,
        );
    }

    let mut first_line: Option<usize> = None;
    let mut stale_fields: BTreeSet<String> = BTreeSet::new();

    for body in inner_async_bodies {
        let mut walker = EffectAsyncStaleWalker {
            slots,
            setter_to_slot,
            lines,
            cleanup_toggled_flags: &cleanup_toggled_flags,
            cleanup_aborted_ctrls: &cleanup_aborted_ctrls,
            local_signal_to_abort: &local_signal_to_abort,
            updated_ref_slots: &updated_ref_slots,
            saw_await: false,
            aborted_signal_passed_to_await: false,
            guarded_after_await: false,
            in_catch: false,
            first_line: None,
            stale_fields: BTreeSet::new(),
        };
        walker.walk_stmts(body);
        if !walker.stale_fields.is_empty() {
            stale_fields.extend(walker.stale_fields);
            if first_line.is_none() {
                first_line = walker.first_line;
            }
        }
    }

    if stale_fields.is_empty() {
        None
    } else {
        Some((
            first_line.unwrap_or(1),
            stale_fields.into_iter().collect(),
        ))
    }
}

fn collect_ref_updates_expr(
    expr: &Expression<'_>,
    slots: &BTreeMap<String, ClosureSlot>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        Expression::UpdateExpression(ue) => {
            if let oxc_ast::ast::SimpleAssignmentTarget::StaticMemberExpression(sm) = &ue.argument
                && let Expression::Identifier(id) = &sm.object
                && slots
                    .get(id.name.as_str())
                    .is_some_and(|s| s.box_prop == Some(sm.property.name.as_str()))
            {
                out.insert(id.name.as_str().to_string());
            }
        }
        Expression::AssignmentExpression(ae) => {
            if let AssignmentTarget::StaticMemberExpression(sm) = &ae.left
                && let Expression::Identifier(id) = &sm.object
                && slots
                    .get(id.name.as_str())
                    .is_some_and(|s| s.box_prop == Some(sm.property.name.as_str()))
            {
                out.insert(id.name.as_str().to_string());
            }
            collect_ref_updates_expr(&ae.right, slots, out);
        }
        Expression::ParenthesizedExpression(p) => collect_ref_updates_expr(&p.expression, slots, out),
        _ => {}
    }
}

fn collect_iife_and_calls_expr<'a>(
    expr: &'a Expression<'a>,
    iifes: &mut Vec<&'a [Statement<'a>]>,
    called_fns: &mut BTreeSet<String>,
) {
    match expr {
        Expression::UnaryExpression(ue) => {
            collect_iife_and_calls_expr(&ue.argument, iifes, called_fns);
        }
        Expression::ParenthesizedExpression(p) => {
            collect_iife_and_calls_expr(&p.expression, iifes, called_fns);
        }
        Expression::CallExpression(call) => {
            if let Some((true, _, fb)) = extract_fn_or_callback_body(&call.callee) {
                iifes.push(&fb.statements);
            } else if let Expression::Identifier(id) = &call.callee {
                called_fns.insert(id.name.as_str().to_string());
            } else if let Expression::StaticMemberExpression(sm) = &call.callee {
                collect_iife_and_calls_expr(&sm.object, iifes, called_fns);
            }
        }
        _ => {}
    }
}

fn collect_cleanup_tokens_stmts(
    stmts: &[Statement<'_>],
    local_lets: &BTreeSet<String>,
    local_aborts: &BTreeSet<String>,
    toggled_flags: &mut BTreeSet<String>,
    aborted_ctrls: &mut BTreeSet<String>,
) {
    for stmt in stmts {
        match stmt {
            Statement::BlockStatement(b) => collect_cleanup_tokens_stmts(
                &b.body,
                local_lets,
                local_aborts,
                toggled_flags,
                aborted_ctrls,
            ),
            Statement::ExpressionStatement(es) => collect_cleanup_tokens_expr(
                &es.expression,
                local_lets,
                local_aborts,
                toggled_flags,
                aborted_ctrls,
            ),
            Statement::IfStatement(ifs) => {
                collect_cleanup_tokens_stmts(
                    std::slice::from_ref(&ifs.consequent),
                    local_lets,
                    local_aborts,
                    toggled_flags,
                    aborted_ctrls,
                );
                if let Some(alt) = &ifs.alternate {
                    collect_cleanup_tokens_stmts(
                        std::slice::from_ref(alt),
                        local_lets,
                        local_aborts,
                        toggled_flags,
                        aborted_ctrls,
                    );
                }
            }
            _ => {}
        }
    }
}

fn collect_cleanup_tokens_expr(
    expr: &Expression<'_>,
    local_lets: &BTreeSet<String>,
    local_aborts: &BTreeSet<String>,
    toggled_flags: &mut BTreeSet<String>,
    aborted_ctrls: &mut BTreeSet<String>,
) {
    match expr {
        Expression::AssignmentExpression(ae) => {
            if let AssignmentTarget::AssignmentTargetIdentifier(id) = &ae.left
                && local_lets.contains(id.name.as_str())
            {
                toggled_flags.insert(id.name.as_str().to_string());
            }
        }
        Expression::CallExpression(call) => {
            if let Some((obj, method)) = extract_member_callee(&call.callee)
                && method == "abort"
                && let Expression::Identifier(id) = obj
                && local_aborts.contains(id.name.as_str())
            {
                aborted_ctrls.insert(id.name.as_str().to_string());
            }
        }
        Expression::ChainExpression(ch) => {
            if let oxc_ast::ast::ChainElement::CallExpression(call) = &ch.expression
                && let Some((obj, method)) = extract_member_callee(&call.callee)
                && method == "abort"
                && let Expression::Identifier(id) = obj
                && local_aborts.contains(id.name.as_str())
            {
                aborted_ctrls.insert(id.name.as_str().to_string());
            }
        }
        Expression::SequenceExpression(se) => {
            for e in &se.expressions {
                collect_cleanup_tokens_expr(
                    e,
                    local_lets,
                    local_aborts,
                    toggled_flags,
                    aborted_ctrls,
                );
            }
        }
        Expression::ParenthesizedExpression(p) => collect_cleanup_tokens_expr(
            &p.expression,
            local_lets,
            local_aborts,
            toggled_flags,
            aborted_ctrls,
        ),
        _ => {}
    }
}

struct EffectAsyncStaleWalker<'a> {
    slots: &'a BTreeMap<String, ClosureSlot>,
    setter_to_slot: &'a BTreeMap<String, String>,
    lines: &'a LineIndex,
    cleanup_toggled_flags: &'a BTreeSet<String>,
    cleanup_aborted_ctrls: &'a BTreeSet<String>,
    local_signal_to_abort: &'a BTreeMap<String, String>,
    updated_ref_slots: &'a BTreeSet<String>,
    saw_await: bool,
    aborted_signal_passed_to_await: bool,
    guarded_after_await: bool,
    in_catch: bool,
    first_line: Option<usize>,
    stale_fields: BTreeSet<String>,
}

impl<'a> EffectAsyncStaleWalker<'a> {
    fn walk_stmts(&mut self, stmts: &[Statement<'_>]) {
        for s in stmts {
            self.walk_stmt(s);
        }
    }

    fn walk_stmt(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::BlockStatement(b) => self.walk_stmts(&b.body),
            Statement::ExpressionStatement(es) => self.walk_expr(&es.expression),
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init {
                        self.walk_expr(init);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    self.walk_expr(arg);
                }
            }
            Statement::IfStatement(ifs) => {
                self.walk_expr(&ifs.test);
                let is_guard = self.expr_is_stale_guard(&ifs.test)
                    || (self.in_catch && expr_checks_abort_error(&ifs.test));
                let cons_diverges = stmt_ends_in_return_or_throw(&ifs.consequent);
                if is_guard && self.saw_await && cons_diverges && ifs.alternate.is_none() {
                    // `if (cancelled) return;` or `if (!active) return;` guards all subsequent statements!
                    self.guarded_after_await = true;
                    return;
                }
                let prev_guarded = self.guarded_after_await;
                if is_guard && self.saw_await {
                    self.guarded_after_await = true;
                }
                self.walk_stmt(&ifs.consequent);
                if let Some(alt) = &ifs.alternate {
                    self.walk_stmt(alt);
                }
                self.guarded_after_await = prev_guarded;
            }
            Statement::TryStatement(ts) => {
                self.walk_stmts(&ts.block.body);
                if let Some(h) = &ts.handler {
                    let prev_catch = self.in_catch;
                    let prev_guarded = self.guarded_after_await;
                    self.in_catch = true;
                    self.guarded_after_await = false;
                    self.walk_stmts(&h.body.body);
                    self.in_catch = prev_catch;
                    self.guarded_after_await = prev_guarded;
                }
                if let Some(fin) = &ts.finalizer {
                    let prev_guarded = self.guarded_after_await;
                    self.walk_stmts(&fin.body);
                    self.guarded_after_await = prev_guarded;
                }
            }
            _ => {}
        }
    }

    fn walk_expr(&mut self, expr: &Expression<'_>) {
        match expr {
            Expression::AwaitExpression(aw) => {
                if self.expr_references_aborted_signal(&aw.argument) {
                    self.aborted_signal_passed_to_await = true;
                }
                self.walk_expr(&aw.argument);
                self.saw_await = true;
                // A new `await` invalidates prior post-await guard checks unless re-checked
                self.guarded_after_await = false;
            }
            Expression::CallExpression(call) => {
                if let Expression::Identifier(id) = &call.callee
                    && let Some(slot_name) = self.setter_to_slot.get(id.name.as_str())
                {
                    self.record_write(slot_name, call.span.start);
                }
                for a in &call.arguments {
                    if let Some(e) = a.as_expression() {
                        self.walk_expr(e);
                    }
                }
            }
            Expression::AssignmentExpression(ae) => {
                self.walk_expr(&ae.right);
                let slot_name = match &ae.left {
                    AssignmentTarget::AssignmentTargetIdentifier(id)
                        if self.slots.get(id.name.as_str()).is_some_and(|s| s.box_prop.is_none()) =>
                    {
                        Some(id.name.as_str().to_string())
                    }
                    AssignmentTarget::StaticMemberExpression(sm) => {
                        if let Expression::Identifier(id) = &sm.object
                            && self
                                .slots
                                .get(id.name.as_str())
                                .is_some_and(|s| s.box_prop == Some(sm.property.name.as_str()))
                        {
                            Some(id.name.as_str().to_string())
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(sname) = slot_name {
                    self.record_write(&sname, ae.span.start);
                }
            }
            Expression::ParenthesizedExpression(p) => self.walk_expr(&p.expression),
            Expression::LogicalExpression(le) => {
                self.walk_expr(&le.left);
                self.walk_expr(&le.right);
            }
            Expression::ConditionalExpression(ce) => {
                self.walk_expr(&ce.test);
                self.walk_expr(&ce.consequent);
                self.walk_expr(&ce.alternate);
            }
            Expression::UnaryExpression(u) => self.walk_expr(&u.argument),
            _ => {}
        }
    }

    fn record_write(&mut self, slot: &str, span_start: u32) {
        if !self.saw_await || self.guarded_after_await {
            return;
        }
        // Normal try-body continuation is safely short-circuited when an aborted signal was passed to `await`
        if !self.in_catch && self.aborted_signal_passed_to_await {
            return;
        }
        self.stale_fields.insert(slot.to_string());
        if self.first_line.is_none() {
            self.first_line = Some(self.lines.line_of(span_start));
        }
    }

    fn expr_is_stale_guard(&self, expr: &Expression<'_>) -> bool {
        if expr_checks_aborted(expr) {
            return true;
        }
        match expr {
            Expression::Identifier(id) => self.cleanup_toggled_flags.contains(id.name.as_str()),
            Expression::UnaryExpression(u) => self.expr_is_stale_guard(&u.argument),
            Expression::ParenthesizedExpression(p) => self.expr_is_stale_guard(&p.expression),
            Expression::LogicalExpression(l) => {
                self.expr_is_stale_guard(&l.left) || self.expr_is_stale_guard(&l.right)
            }
            Expression::BinaryExpression(b) => {
                self.expr_is_stale_guard(&b.left)
                    || self.expr_is_stale_guard(&b.right)
                    || self.expr_is_updated_ref_read(&b.left)
                    || self.expr_is_updated_ref_read(&b.right)
            }
            _ => false,
        }
    }

    fn expr_is_updated_ref_read(&self, expr: &Expression<'_>) -> bool {
        if let Expression::StaticMemberExpression(sm) = expr
            && let Expression::Identifier(id) = &sm.object
            && self.updated_ref_slots.contains(id.name.as_str())
            && self
                .slots
                .get(id.name.as_str())
                .is_some_and(|s| s.box_prop == Some(sm.property.name.as_str()))
        {
            return true;
        }
        false
    }

    fn expr_references_aborted_signal(&self, expr: &Expression<'_>) -> bool {
        if self.cleanup_aborted_ctrls.is_empty() {
            return false;
        }
        match expr {
            Expression::Identifier(id) => self
                .local_signal_to_abort
                .get(id.name.as_str())
                .is_some_and(|c| self.cleanup_aborted_ctrls.contains(c)),
            Expression::StaticMemberExpression(sm) => {
                if sm.property.name == "signal"
                    && let Expression::Identifier(id) = &sm.object
                    && self.cleanup_aborted_ctrls.contains(id.name.as_str())
                {
                    return true;
                }
                self.expr_references_aborted_signal(&sm.object)
            }
            Expression::ObjectExpression(oe) => oe.properties.iter().any(|p| match p {
                ObjectPropertyKind::ObjectProperty(op) => {
                    self.expr_references_aborted_signal(&op.value)
                }
                ObjectPropertyKind::SpreadProperty(sp) => {
                    self.expr_references_aborted_signal(&sp.argument)
                }
                ObjectPropertyKind::MethodProperty(_) => false,
            }),
            Expression::CallExpression(call) => {
                self.expr_references_aborted_signal(&call.callee)
                    || call
                        .arguments
                        .iter()
                        .filter_map(|a| a.as_expression())
                        .any(|e| self.expr_references_aborted_signal(e))
            }
            Expression::ParenthesizedExpression(p) => {
                self.expr_references_aborted_signal(&p.expression)
            }
            _ => false,
        }
    }
}

fn expr_checks_abort_error(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::StringLiteral(s) => s.value == "AbortError",
        Expression::ParenthesizedExpression(p) => expr_checks_abort_error(&p.expression),
        Expression::UnaryExpression(u) => expr_checks_abort_error(&u.argument),
        Expression::LogicalExpression(l) => {
            expr_checks_abort_error(&l.left) || expr_checks_abort_error(&l.right)
        }
        Expression::BinaryExpression(b) => {
            expr_checks_abort_error(&b.left) || expr_checks_abort_error(&b.right)
        }
        _ => false,
    }
}

fn stmt_ends_in_return_or_throw(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(b) => b.body.last().is_some_and(stmt_ends_in_return_or_throw),
        _ => false,
    }
}

fn is_new_abort_controller(expr: &Expression<'_>) -> bool {
    matches!(
        expr,
        Expression::NewExpression(ne)
            if matches!(&ne.callee, Expression::Identifier(id) if id.name == "AbortController")
    )
}

fn expr_checks_aborted(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::StaticMemberExpression(sm) => sm.property.name == "aborted",
        Expression::UnaryExpression(u) => expr_checks_aborted(&u.argument),
        Expression::LogicalExpression(l) => {
            expr_checks_aborted(&l.left) || expr_checks_aborted(&l.right)
        }
        Expression::BinaryExpression(b) => {
            expr_checks_aborted(&b.left) || expr_checks_aborted(&b.right)
        }
        Expression::ParenthesizedExpression(p) => expr_checks_aborted(&p.expression),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(sm) => sm.property.name == "aborted",
            _ => false,
        },
        _ => false,
    }
}

fn extract_local_col_get(
    expr: &Expression<'_>,
    slots: &BTreeMap<String, ClosureSlot>,
) -> Option<String> {
    if let Expression::CallExpression(call) = expr
        && let Some((obj, method)) = extract_member_callee(&call.callee)
        && method == "get"
        && let Expression::Identifier(id) = obj
        && slots
            .get(id.name.as_str())
            .is_some_and(|s| s.kind == "collection")
    {
        return Some(id.name.as_str().to_string());
    }
    None
}

fn extract_hook_call<'a>(expr: &'a Expression<'a>) -> Option<(&'a str, Option<&'a Expression<'a>>)> {
    let Expression::CallExpression(call) = expr else {
        return None;
    };
    let name = callee_base_name(&call.callee)?;
    let first = call.arguments.first().and_then(|a| a.as_expression());
    Some((name, first))
}

fn callee_base_name<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(sm) => Some(sm.property.name.as_str()),
        _ => None,
    }
}

fn extract_member_callee<'a>(callee: &'a Expression<'a>) -> Option<(&'a Expression<'a>, String)> {
    match callee {
        Expression::StaticMemberExpression(sm) => {
            Some((&sm.object, sm.property.name.as_str().to_string()))
        }
        Expression::ChainExpression(ch) => match &ch.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(sm) => {
                Some((&sm.object, sm.property.name.as_str().to_string()))
            }
            _ => None,
        },
        _ => None,
    }
}

fn summarize_span(sp: oxc_span::Span, src: &str) -> String {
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

fn infer_slot_expr_type(
    expr: &Expression<'_>,
    src: &str,
    ts_enums: &BTreeMap<String, Vec<String>>,
) -> String {
    match expr {
        Expression::BooleanLiteral(_) => "boolean".to_string(),
        Expression::NullLiteral(_) => "null".to_string(),
        Expression::Identifier(id) if id.name == "undefined" => "undefined".to_string(),
        Expression::NewExpression(ne) => {
            if let Expression::Identifier(id) = &ne.callee {
                id.name.as_str().to_string()
            } else {
                "object".to_string()
            }
        }
        Expression::StaticMemberExpression(sm) => {
            if let Expression::Identifier(id) = &sm.object
                && ts_enums.contains_key(id.name.as_str())
            {
                return id.name.as_str().to_string();
            }
            "unknown".to_string()
        }
        Expression::TSAsExpression(a) => summarize_span(a.type_annotation.span(), src),
        _ => "unknown".to_string(),
    }
}

/// First-principles timer persistence classifier (zero wordlists, standard Web/Node API):
/// - `setInterval(...)` is unboundedly repeating and ALWAYS requires `clearInterval`.
/// - `setTimeout(fn, delay)` with a non-zero literal or dynamic delay schedules a deferred future
///   wake-up that can outlive component/session teardown and requires `clearTimeout`.
/// - Zero-delay / omitted-delay `setTimeout(fn)` / `setTimeout(fn, 0)` and single-shot
///   `requestAnimationFrame(fn)` are bounded next-tick/next-frame continuations (stored timer
///   handles are still verified by field-level teardown tracking).
pub(crate) fn is_persistent_or_deferred_timer_call(
    name: &str,
    call: &oxc_ast::ast::CallExpression<'_>,
) -> bool {
    match name {
        "setInterval" => true,
        "setTimeout" => {
            let Some(delay_expr) = call.arguments.get(1).and_then(|a| a.as_expression()) else {
                // `setTimeout(fn)` (omitted delay -> 0ms next-tick yield)
                return false;
            };
            !is_zero_delay_expr(delay_expr)
        }
        _ => false,
    }
}

fn is_zero_delay_expr(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::NumericLiteral(n) => n.value == 0.0,
        Expression::Identifier(id) => id.name == "undefined",
        Expression::ParenthesizedExpression(p) => is_zero_delay_expr(&p.expression),
        Expression::TSAsExpression(a) => is_zero_delay_expr(&a.expression),
        _ => false,
    }
}

/// First-principles WHATWG/Node `EventTarget.addEventListener(type, fn, options)` self-disposal check:
/// `{ once: true }` (auto-removed on first dispatch) and `{ signal: ... }` (auto-removed on abort)
/// do not require an explicit `removeEventListener`.
pub(crate) fn is_auto_disposing_listener_call(call: &oxc_ast::ast::CallExpression<'_>) -> bool {
    let Some(opts_expr) = call.arguments.get(2).and_then(|a| a.as_expression()) else {
        return false;
    };
    let mut cur = opts_expr;
    loop {
        match cur {
            Expression::ParenthesizedExpression(p) => cur = &p.expression,
            Expression::TSAsExpression(a) => cur = &a.expression,
            _ => break,
        }
    }
    let Expression::ObjectExpression(oe) = cur else {
        return false;
    };
    for prop in &oe.properties {
        let ObjectPropertyKind::ObjectProperty(op) = prop else {
            continue;
        };
        let key_name = match &op.key {
            PropertyKey::StaticIdentifier(id) => Some(id.name.as_str()),
            PropertyKey::StringLiteral(s) => s.value.as_str(),
            _ => None,
        };
        match key_name {
            Some("once") if matches!(&op.value, Expression::BooleanLiteral(b) if b.value) => {
                return true;
            }
            Some("signal")
                if !matches!(&op.value, Expression::NullLiteral(_))
                    && !matches!(&op.value, Expression::Identifier(id) if id.name == "undefined") =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn classify_slot_type(ty: &str, audit: bool) -> Option<&'static str> {
    let lower = ty.to_ascii_lowercase();
    if lower.contains("=>")
        || matches!(
            lower.as_str(),
            "number"
                | "string"
                | "number | undefined"
                | "number | null"
                | "string | undefined"
                | "string | null"
        )
    {
        return None;
    }
    if lower == "boolean" || lower == "boolean | undefined" {
        return Some("bool");
    }
    if lower.contains("timeout") || lower.contains("timer") || lower.contains("interval") {
        return Some("timer");
    }
    if lower.starts_with("map<")
        || lower == "map"
        || lower.starts_with("set<")
        || lower == "set"
        || (audit && (lower.starts_with("weakmap") || lower.starts_with("weakset")))
    {
        return Some("collection");
    }
    if lower.contains("abortcontroller")
        || lower.contains("websocket")
        || lower.contains("eventsource")
        || lower.contains("stream")
        || lower.contains("socket")
        || lower.contains("subscription")
        || lower.contains("disposable")
        || lower.contains("promise<")
        || (audit && (lower.contains("subject") || lower.contains("eventemitter")))
    {
        return Some("handle");
    }
    if lower.contains("| undefined")
        || lower.contains("| null")
        || lower == "null"
        || lower == "undefined"
    {
        return Some("option");
    }
    None
}

/// Pure AST helper: returns `true` when the entry statement of `stmts` immediately
/// returns/throws whenever a terminal bool latch `bool_slot` has reached its terminal
/// state (`expect_truthy == true` => `if (bool_slot) return;` or `if (bool_slot || ...) return;`;
/// `expect_truthy == false` => `if (!bool_slot) return;` or `if (!bool_slot || ...) return;`).
fn stmts_entry_guards_terminal_bool(
    stmts: &[Statement<'_>],
    bool_slot: &str,
    expect_truthy: bool,
) -> bool {
    let Some(first) = stmts.first() else {
        return false;
    };
    let Statement::IfStatement(ifs) = first else {
        return false;
    };
    if !stmt_definitely_diverges_closure(&ifs.consequent) {
        return false;
    }
    expr_short_circuits_on_bool(&ifs.test, bool_slot, expect_truthy)
}

fn expr_short_circuits_on_bool(expr: &Expression<'_>, bool_slot: &str, expect_truthy: bool) -> bool {
    match expr {
        Expression::ParenthesizedExpression(p) => {
            expr_short_circuits_on_bool(&p.expression, bool_slot, expect_truthy)
        }
        Expression::Identifier(id) if expect_truthy => id.name.as_str() == bool_slot,
        Expression::UnaryExpression(u)
            if !expect_truthy
                && matches!(u.operator, oxc_ast::ast::UnaryOperator::LogicalNot) =>
        {
            expr_short_circuits_on_bool(&u.argument, bool_slot, true)
        }
        Expression::LogicalExpression(le)
            if matches!(le.operator, oxc_ast::ast::LogicalOperator::Or) =>
        {
            expr_short_circuits_on_bool(&le.left, bool_slot, expect_truthy)
                || expr_short_circuits_on_bool(&le.right, bool_slot, expect_truthy)
        }
        _ => false,
    }
}

fn stmt_definitely_diverges_closure(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(stmt_definitely_diverges_closure),
        _ => false,
    }
}
