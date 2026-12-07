//! Code-First SLAM-style Control-Plane Abstractor: projects **pure-core AND non-pure-core
//! (impure I/O)** Rust (`syn`), TypeScript/JS (`oxc_parser`), and Python (`rustpython-parser`)
//! classes/structs directly into valid, runnable `.ilvm` specifications.
//!
//! - Zero TLA+, zero TLC, zero JVM, zero identifier wordlists.
//! - Data-plane payloads are projected away; finite control state (`enum`, `bool`, `Option`/handle
//!   presence, collection occupancy) is preserved.
//! - Impure `?` / `throw` / `raise` / `.await` points lower directly to `.ilvm` `@io_* perform`
//!   checkpoints so `ilvm-core`'s native BFS automatically explores `Ok`, `Rejected`, and
//!   `Ambiguous` (cancel / Python `CancelledError` bypassing `except Exception:`).
//! - Unknown external branch conditions lower to bounded `cond_k: bool` flow parameters with
//!   same-expression predicate binding inside each method to eliminate mutually exclusive
//!   spurious paths.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use oxc_allocator::Allocator;
use oxc_ast::ast::{
    AssignmentTarget, BinaryOperator, CallExpression, ClassElement, Expression, LogicalOperator,
    MemberExpression, Statement, UnaryOperator,
};
use oxc_parser::Parser;
use oxc_span::SourceType;
use rustpython_parser::ast::{self as py, Expr as PyExpr, Ranged, Stmt as PyStmt};
use rustpython_parser::{Mode, parse as py_parse};
use syn::spanned::Spanned;
use syn::{Block, Expr, ImplItem, Item, Pat, Stmt, UnOp};

use crate::model::{AstStateField, Language, ScanOptions, TypeStateMatrix};
use crate::scan_sources_with_options;
use crate::workspace::{
    normalize_rel_path, peel_rust_wrapper_inner_type, py_file_stem, resolve_py_import_file,
    resolve_ts_relative_import, rust_same_module_family, ts_file_stem,
};

const MAX_EXT_PARAMS_PER_FLOW: usize = 3;
const MAX_CHECKPOINTS_PER_FLOW: usize = 4;
const MAX_FLOWS_PER_TYPE: usize = 16;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExtractedFieldDomain {
    Bool,
    Enum {
        enum_name: String,
        variants: Vec<String>,
    },
    /// `Option<T>`, timers, task handles -> `has_<name>: bool`
    Presence,
    /// `HashMap`, `VecDeque`, `Map`, `Set`, `dict`, `list` -> `<name>_nonempty: bool`
    Occupancy,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractedField {
    pub source_name: String,
    pub ilvm_name: String,
    pub domain: ExtractedFieldDomain,
    pub init_expr: String,
    pub is_resource: bool,
    pub is_atomic_bool: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AbsCond {
    FieldBool { ilvm_field: String, expected: bool },
    FieldEnumEq { ilvm_field: String, variant: String },
    FieldEnumNe { ilvm_field: String, variant: String },
    FieldCmp { left: String, right: String, eq: bool },
    Not(Box<AbsCond>),
    And(Box<AbsCond>, Box<AbsCond>),
    Or(Box<AbsCond>, Box<AbsCond>),
    ExternalParam { param_name: String, source_hint: String },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvariantOrigin {
    /// Declared via `// @ilvm-invariant` or `# @ilvm-invariant` in source code.
    Annotation,
    /// Mined automatically from a sound relational `assert!` / `debug_assert!` / `assert` in code.
    CodeAssertion,
    /// Supplied via CLI `--invariant <EXPR>`.
    CliFlag,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractedInvariant {
    pub id: String,
    pub description: String,
    pub expr: String,
    pub origin: InvariantOrigin,
    pub line: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AbsStmt {
    Assign {
        ilvm_field: String,
        expr: String,
    },
    If {
        cond: AbsCond,
        then_body: Vec<AbsStmt>,
        else_body: Vec<AbsStmt>,
    },
    IoCheckpoint {
        line: usize,
        reason: String,
        on_error: Vec<AbsStmt>,
        on_cancel: Vec<AbsStmt>,
    },
    ReturnOk,
    ReturnErr(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractedParam {
    pub name: String,
    pub ty: String,
    pub has_default: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractedFlow {
    pub source_name: String,
    pub ilvm_name: String,
    pub line: usize,
    pub is_async: bool,
    pub is_teardown: bool,
    pub is_drop: bool,
    pub is_mut_self: bool,
    pub consumes_self: bool,
    pub returns_result: bool,
    pub params: Vec<ExtractedParam>,
    pub ext_params: Vec<(String, String)>,
    pub body: Vec<AbsStmt>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractedFsm {
    pub file: String,
    pub line: usize,
    pub language: Language,
    pub type_name: String,
    pub module_name: String,
    pub enums: BTreeMap<String, Vec<String>>,
    pub fields: Vec<ExtractedField>,
    pub has_teardown: bool,
    pub ctor_name: Option<String>,
    pub ctor_params: Vec<ExtractedParam>,
    pub is_default_constructible: bool,
    pub flows: Vec<ExtractedFlow>,
    pub user_invariants: Vec<ExtractedInvariant>,
    pub ilvm_source: String,
}

/// Inject one or more CLI `--invariant <EXPR>` specs into an already-extracted [`ExtractedFsm`]
/// and re-render its `.ilvm` source.
///
/// Supported syntax:
/// - `<expr>` (auto-generates `INV_CLI_1`, `INV_CLI_2`, ...)
/// - `INV_ID: <expr>`
/// - `INV_ID "description": <expr>`
///
/// Field identifiers may use either the extracted `.ilvm` field names (`has_timer`,
/// `pending_nonempty`, `closed`) or the original source field names (`timer`, `pending`,
/// `self.closed`, `this.closed`).
pub fn inject_cli_invariants(fsm: &mut ExtractedFsm, specs: &[String]) -> Result<(), String> {
    if specs.is_empty() {
        return Ok(());
    }
    let mut existing_ids: BTreeSet<String> = fsm
        .user_invariants
        .iter()
        .map(|i| i.id.clone())
        .collect();
    let has_rust_drop = fsm.language == Language::Rust && fsm.flows.iter().any(|f| f.is_drop);
    let mut seq = 1usize;
    for raw in specs {
        let inv = parse_and_resolve_user_invariant(
            raw,
            "INV_CLI",
            &mut seq,
            InvariantOrigin::CliFlag,
            None,
            &fsm.fields,
            &fsm.enums,
            fsm.has_teardown,
            has_rust_drop,
            &mut existing_ids,
        )
        .map_err(|e| format!("invalid --invariant for `{}`: {e}", fsm.type_name))?;
        fsm.user_invariants.push(inv);
    }
    fsm.ilvm_source = render_extracted_ilvm(fsm);
    Ok(())
}

/// Extract a high-fidelity abstract `.ilvm` model for `target_type` from a workspace of
/// `(relative_path, source_text)` files (Rust, TypeScript/JS, or Python — pure or impure).
pub fn extract_fsm_from_sources<'a>(
    files: impl IntoIterator<Item = (&'a str, &'a str)>,
    target_type: &str,
) -> Result<ExtractedFsm, String> {
    extract_fsm_from_sources_with_options(files, target_type, ScanOptions::default())
}

/// Extract an abstract `.ilvm` model for `target_type` with explicit Stage-1 [`ScanOptions`]
/// (e.g. `heuristic_audit: true` widens candidate & field localization for Stage-2 formal BFS).
pub fn extract_fsm_from_sources_with_options<'a>(
    files: impl IntoIterator<Item = (&'a str, &'a str)>,
    target_type: &str,
    options: ScanOptions,
) -> Result<ExtractedFsm, String> {
    let all_files: Vec<(&'a str, &'a str)> = files.into_iter().collect();
    let report = scan_sources_with_options(all_files.iter().copied(), options);

    let matrix = report
        .matrices
        .iter()
        .find(|m| m.type_name == target_type)
        .cloned()
        .or_else(|| find_fallback_type_matrix(&all_files, target_type))
        .ok_or_else(|| {
            let mut available: Vec<&str> = report
                .matrices
                .iter()
                .map(|m| m.type_name.as_str())
                .collect();
            available.sort_unstable();
            available.dedup();
            format!(
                "type `{target_type}` not found in scanned workspace (discovered stateful types: {})",
                if available.is_empty() {
                    "none".to_string()
                } else {
                    available.into_iter().take(12).collect::<Vec<_>>().join(", ")
                }
            )
        })?;

    extract_for_matrix(&all_files, &matrix)
}

/// Extract abstract `.ilvm` models for ALL active stateful types discovered in the workspace.
pub fn extract_all_stateful_fsms<'a>(
    files: impl IntoIterator<Item = (&'a str, &'a str)>,
) -> Vec<ExtractedFsm> {
    extract_all_stateful_fsms_with_options(files, ScanOptions::default())
}

/// Two-stage candidate discovery + extraction: Stage-1 [`ScanOptions`] locates candidate types
/// (including widened ecosystem containers / poll drivers / reactive subjects when
/// `heuristic_audit: true`), then extracts valid `.ilvm` models for Stage-2 formal BFS judgment.
pub fn extract_all_stateful_fsms_with_options<'a>(
    files: impl IntoIterator<Item = (&'a str, &'a str)>,
    options: ScanOptions,
) -> Vec<ExtractedFsm> {
    let all_files: Vec<(&'a str, &'a str)> = files.into_iter().collect();
    let report = scan_sources_with_options(all_files.iter().copied(), options);

    let mut seen_types = BTreeSet::new();
    let mut out = Vec::new();
    for m in &report.matrices {
        let active_count = m
            .state_fields
            .iter()
            .filter(|f| f.is_active_state_var())
            .count();
        if active_count == 0 && !(options.heuristic_audit && !m.state_fields.is_empty()) {
            continue;
        }
        let key = (m.file.clone(), m.type_name.clone());
        if !seen_types.insert(key) {
            continue;
        }
        if let Ok(fsm) = extract_for_matrix(&all_files, m)
            && !fsm.fields.is_empty()
            && !fsm.flows.is_empty()
        {
            out.push(fsm);
        }
    }

    // Also auto-discover any type carrying an explicit `@ilvm-invariant` annotation even if it has
    // only 1–2 boolean fields (so `ilvm fsm-check <dir>` and `--diff-base` always check annotated types).
    for &(path, src) in &all_files {
        if !src.contains("@ilvm-invariant") && !src.contains("@ILVM-INVARIANT") {
            continue;
        }
        for tname in collect_declared_type_names_in_file(path, src) {
            let key = (path.to_string(), tname.clone());
            if seen_types.contains(&key) {
                continue;
            }
            if let Some(m) = find_fallback_type_matrix(&[(path, src)], &tname)
                && let Ok(fsm) = extract_for_matrix(&all_files, &m)
                && !fsm.user_invariants.is_empty()
                && !fsm.fields.is_empty()
                && !fsm.flows.is_empty()
            {
                seen_types.insert(key);
                out.push(fsm);
            }
        }
    }
    out
}

fn collect_declared_type_names_in_file(path: &str, src: &str) -> Vec<String> {
    let mut names = Vec::new();
    if path.ends_with(".rs") {
        if let Ok(file) = syn::parse_file(src) {
            fn walk(items: &[Item], out: &mut Vec<String>) {
                for item in items {
                    match item {
                        Item::Struct(st) => out.push(st.ident.to_string()),
                        Item::Mod(m) => {
                            if let Some((_, sub)) = &m.content {
                                walk(sub, out);
                            }
                        }
                        _ => {}
                    }
                }
            }
            walk(&file.items, &mut names);
        }
    } else if path.ends_with(".py") {
        if let Ok(py::Mod::Module(m)) = py_parse(src, Mode::Module, path) {
            for st in &m.body {
                if let PyStmt::ClassDef(cls) = st {
                    names.push(cls.name.to_string());
                }
            }
        }
    } else if let Some(Language::TypeScript) = crate::detect_language(path) {
        let alloc = Allocator::default();
        let st = SourceType::from_path(path).unwrap_or_else(|_| SourceType::ts());
        let parsed = Parser::new(&alloc, src, st).parse();
        for stmt in &parsed.program.body {
            match stmt {
                Statement::ClassDeclaration(c) => {
                    if let Some(id) = &c.id {
                        names.push(id.name.to_string());
                    }
                }
                Statement::ExportDeclaration(exp) => {
                    if let oxc_ast::ast::Declaration::ClassDeclaration(c) = &exp.declaration
                        && let Some(id) = &c.id
                    {
                        names.push(id.name.to_string());
                    }
                }
                Statement::ExportDefaultDeclaration(exp) => {
                    if let oxc_ast::ast::ExportDefaultDeclarationKind::ClassDeclaration(c) =
                        &exp.declaration
                        && let Some(id) = &c.id
                    {
                        names.push(id.name.to_string());
                    }
                }
                _ => {}
            }
        }
    }
    names
}

fn extract_for_matrix(
    all_files: &[(&str, &str)],
    matrix: &TypeStateMatrix,
) -> Result<ExtractedFsm, String> {
    let mut fsm = match matrix.language {
        Language::Rust => extract_rust_fsm(all_files, matrix)?,
        Language::TypeScript => extract_ts_fsm(all_files, matrix)?,
        Language::Python => extract_py_fsm(all_files, matrix)?,
    };
    demote_reusable_reset_flows(&mut fsm);
    demote_raii_rust_drop_flows(&mut fsm);
    promote_structural_terminal_latches(&mut fsm);
    fsm.ilvm_source = render_extracted_ilvm(&fsm);
    Ok(fsm)
}

/// In Rust, `impl Drop for T` runs right before compiler-generated RAII drop glue automatically
/// drops every owned field of `self` (`Option<Box<..>>`, `Vec`, `HashMap`, etc.).
/// Thus, if a Rust `Drop::drop` body does NOT explicitly mutate/release ANY tracked resource
/// field (e.g., it only logs, flushes a header length, or runs an assertion), it relies on Rust
/// RAII rather than manual teardown — setting `torn_down = true` would falsely report
/// `INV_TEARDOWN_CLEAN` on compiler-managed owned fields. Conversely, a Rust `Drop::drop` that
/// DOES manually release a tracked field retains `is_teardown = true` so asymmetric early-return
/// leaks inside `drop()` are still caught. In both cases `is_drop` stays `true`, so `dropped = true`
/// still terminates object lifetime cleanly.
fn demote_raii_rust_drop_flows(fsm: &mut ExtractedFsm) {
    if fsm.language != Language::Rust {
        return;
    }
    let res_fields: BTreeSet<&str> = fsm
        .fields
        .iter()
        .filter(|f| f.is_resource)
        .map(|f| f.ilvm_name.as_str())
        .collect();
    if res_fields.is_empty() {
        return;
    }
    let mut demoted_any = false;
    for fl in &mut fsm.flows {
        if !fl.is_drop || !fl.is_teardown {
            continue;
        }
        if !flow_writes_any_field(&fl.body, &res_fields) {
            fl.is_teardown = false;
            demoted_any = true;
        }
    }
    if demoted_any {
        let user_uses_torn_down = fsm
            .user_invariants
            .iter()
            .any(|inv| inv.expr.contains("torn_down"));
        fsm.has_teardown = user_uses_torn_down || fsm.flows.iter().any(|f| f.is_teardown);
    }
}

/// Reusable container/cache reset methods (`clear`, `reset*`, `flush`, `evict`, `prune`) that
/// do NOT set any boolean or enum terminal latch are reusable resets — NOT permanent one-way
/// destruction. Demoting them prevents false `TERMINAL_RESURRECTION` alarms when callers reuse
/// a queue/cache after `clear()` or `resetForReconnect()`.
fn demote_reusable_reset_flows(fsm: &mut ExtractedFsm) {
    let latch_fields: BTreeSet<&str> = fsm
        .fields
        .iter()
        .filter(|f| {
            !f.is_resource
                && matches!(
                    f.domain,
                    ExtractedFieldDomain::Bool | ExtractedFieldDomain::Enum { .. }
                )
        })
        .map(|f| f.ilvm_name.as_str())
        .collect();

    let mut demoted_any = false;
    for fl in &mut fsm.flows {
        if !fl.is_teardown || fl.is_drop {
            continue;
        }
        let low = fl.source_name.trim_start_matches('_').to_ascii_lowercase();
        let is_reusable_reset = matches!(low.as_str(), "clear" | "reset" | "flush" | "evict" | "prune")
            || low.starts_with("clear_")
            || low.starts_with("reset");
        if !is_reusable_reset {
            continue;
        }
        let sets_latch = flow_writes_any_field(&fl.body, &latch_fields);
        if !sets_latch {
            fl.is_teardown = false;
            if let Some(stripped) = fl.ilvm_name.strip_prefix("teardown_") {
                fl.ilvm_name = stripped.to_string();
            }
            demoted_any = true;
        }
    }
    if demoted_any {
        let user_uses_torn_down = fsm
            .user_invariants
            .iter()
            .any(|inv| inv.expr.contains("torn_down"));
        fsm.has_teardown = user_uses_torn_down || fsm.flows.iter().any(|f| f.is_teardown);
    }
}

fn flow_writes_any_field(stmts: &[AbsStmt], targets: &BTreeSet<&str>) -> bool {
    if targets.is_empty() {
        return false;
    }
    for s in stmts {
        match s {
            AbsStmt::Assign { ilvm_field, .. } => {
                if targets.contains(ilvm_field.as_str()) {
                    return true;
                }
            }
            AbsStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if flow_writes_any_field(then_body, targets)
                    || flow_writes_any_field(else_body, targets)
                {
                    return true;
                }
            }
            AbsStmt::IoCheckpoint {
                on_error,
                on_cancel,
                ..
            } => {
                if flow_writes_any_field(on_error, targets)
                    || flow_writes_any_field(on_cancel, targets)
                {
                    return true;
                }
            }
            AbsStmt::ReturnOk | AbsStmt::ReturnErr(_) => {}
        }
    }
    false
}

/// Purely structural (zero-wordlist, alpha-invariant) terminal-latch detector:
/// If a non-resource `bool` field starts `false`, is only ever written `true` (monotonic latch),
/// and guards an early return (`if latch { return ... }`) inside a resource-acquiring flow,
/// then any flow that sets `latch = true` without acquiring any resource is structurally a
/// terminal teardown transition — even if it forgot to release resources!
fn promote_structural_terminal_latches(fsm: &mut ExtractedFsm) {
    let res_fields: BTreeSet<&str> = fsm
        .fields
        .iter()
        .filter(|f| f.is_resource)
        .map(|f| f.ilvm_name.as_str())
        .collect();
    if res_fields.is_empty() {
        return;
    }

    let mut terminal_latches: BTreeSet<String> = BTreeSet::new();
    for fld in &fsm.fields {
        if fld.is_resource || !matches!(fld.domain, ExtractedFieldDomain::Bool) || fld.init_expr != "false" {
            continue;
        }
        let mut set_true = false;
        let mut reset_false = false;
        let mut blocks_resource_flow = false;
        for fl in &fsm.flows {
            let (st, rf) = scan_bool_writes(&fl.body, &fld.ilvm_name);
            set_true |= st;
            reset_false |= rf;
            if flow_acquires_any_resource(&fl.body, &res_fields)
                && flow_early_returns_when_true(&fl.body, &fld.ilvm_name)
            {
                blocks_resource_flow = true;
            }
        }
        if set_true && !reset_false && blocks_resource_flow {
            terminal_latches.insert(fld.ilvm_name.clone());
        }
    }

    if terminal_latches.is_empty() {
        return;
    }

    let mut existing_names: BTreeSet<String> = fsm.flows.iter().map(|f| f.ilvm_name.clone()).collect();
    for fl in &mut fsm.flows {
        if fl.is_teardown || fl.is_drop {
            continue;
        }
        if flow_acquires_any_resource(&fl.body, &res_fields) {
            continue;
        }
        let sets_latch = terminal_latches
            .iter()
            .any(|latch| scan_bool_writes(&fl.body, latch).0);
        if sets_latch {
            fl.is_teardown = true;
            fsm.has_teardown = true;
            if !fl.ilvm_name.starts_with("teardown_") {
                let mut cand = format!("teardown_{}", fl.ilvm_name);
                let mut k = 2usize;
                while !existing_names.insert(cand.clone()) {
                    cand = format!("teardown_{}_{k}", fl.ilvm_name);
                    k += 1;
                }
                fl.ilvm_name = cand;
            }
        }
    }
}

fn scan_bool_writes(stmts: &[AbsStmt], field: &str) -> (bool, bool) {
    let mut set_true = false;
    let mut set_false = false;
    for s in stmts {
        match s {
            AbsStmt::Assign { ilvm_field, expr } if ilvm_field == field => {
                if expr == "true" {
                    set_true = true;
                } else if expr == "false" {
                    set_false = true;
                }
            }
            AbsStmt::If {
                then_body,
                else_body,
                ..
            } => {
                let (t1, f1) = scan_bool_writes(then_body, field);
                let (t2, f2) = scan_bool_writes(else_body, field);
                set_true |= t1 || t2;
                set_false |= f1 || f2;
            }
            AbsStmt::IoCheckpoint {
                on_error,
                on_cancel,
                ..
            } => {
                let (t1, f1) = scan_bool_writes(on_error, field);
                let (t2, f2) = scan_bool_writes(on_cancel, field);
                set_true |= t1 || t2;
                set_false |= f1 || f2;
            }
            _ => {}
        }
    }
    (set_true, set_false)
}

fn flow_acquires_any_resource(stmts: &[AbsStmt], res_fields: &BTreeSet<&str>) -> bool {
    stmts.iter().any(|s| match s {
        AbsStmt::Assign { ilvm_field, expr } => {
            res_fields.contains(ilvm_field.as_str()) && expr == "true"
        }
        AbsStmt::If {
            then_body,
            else_body,
            ..
        } => {
            flow_acquires_any_resource(then_body, res_fields)
                || flow_acquires_any_resource(else_body, res_fields)
        }
        AbsStmt::IoCheckpoint {
            on_error,
            on_cancel,
            ..
        } => {
            flow_acquires_any_resource(on_error, res_fields)
                || flow_acquires_any_resource(on_cancel, res_fields)
        }
        _ => false,
    })
}

fn flow_early_returns_when_true(stmts: &[AbsStmt], field: &str) -> bool {
    stmts.iter().any(|s| match s {
        AbsStmt::If {
            cond: AbsCond::FieldBool {
                ilvm_field,
                expected: true,
            },
            then_body,
            ..
        } if ilvm_field == field => ends_with_abs_return(then_body),
        _ => false,
    })
}

// ---------------------------------------------------------------------------
// Identifier / keyword sanitization (guarantees 100% valid `.ilvm` syntax)
// ---------------------------------------------------------------------------

fn is_ilvm_keyword(s: &str) -> bool {
    matches!(
        s,
        "module"
            | "version"
            | "type"
            | "enum"
            | "state"
            | "monotonic"
            | "ghost"
            | "effects"
            | "readonly"
            | "mutating"
            | "apply"
            | "invariant"
            | "flow"
            | "requires"
            | "let"
            | "perform"
            | "on"
            | "if"
            | "else"
            | "return"
            | "ok"
            | "Ok"
            | "err"
            | "Err"
            | "migrate"
            | "true"
            | "false"
            | "None"
            | "Some"
            | "Rejected"
            | "Ambiguous"
            | "bool"
            | "u64"
            | "string"
            | "set"
            | "option"
            | "torn_down"
            | "dropped"
            | "io_step"
    )
}

fn sanitize_lower_ident(raw: &str, prefix: &str) -> String {
    let trimmed = raw.trim_start_matches(['_', '#']);
    let mut out = String::new();
    for ch in trimmed.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch.to_ascii_lowercase());
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        out = format!("{prefix}_{out}");
    }
    if is_ilvm_keyword(&out) {
        out = format!("{prefix}_{out}");
    }
    out
}

fn sanitize_pascal_ident(raw: &str, prefix: &str) -> String {
    let mut out = String::new();
    let mut upper_next = true;
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            if upper_next {
                out.push(ch.to_ascii_uppercase());
                upper_next = false;
            } else {
                out.push(ch);
            }
        } else {
            upper_next = true;
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| !c.is_ascii_uppercase()) {
        out = format!("{prefix}{out}");
    }
    if is_ilvm_keyword(&out) {
        out = format!("{prefix}{out}");
    }
    out
}

fn to_snake_module(raw: &str) -> String {
    let mut out = String::new();
    for (i, ch) in raw.chars().enumerate() {
        if ch.is_ascii_uppercase() {
            if i > 0 && !out.ends_with('_') {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
        } else if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch.to_ascii_lowercase());
        }
    }
    sanitize_lower_ident(&out, "m")
}

fn build_extracted_fields(
    state_fields: &[AstStateField],
    enums: &BTreeMap<String, Vec<String>>,
    extra_enum_fields: &[(String, String)],
) -> Vec<ExtractedField> {
    let mut out = Vec::new();
    let mut used_names = BTreeSet::new();

    // Include workspace-discovered explicit enum fields on the type first
    for (src_name, enum_name) in extra_enum_fields {
        if let Some(variants) = enums.get(enum_name)
            && !variants.is_empty()
        {
            let mut ilvm_name = sanitize_lower_ident(src_name, "f");
            while !used_names.insert(ilvm_name.clone()) {
                ilvm_name.push('_');
            }
            out.push(ExtractedField {
                source_name: src_name.clone(),
                ilvm_name,
                domain: ExtractedFieldDomain::Enum {
                    enum_name: enum_name.clone(),
                    variants: variants.clone(),
                },
                init_expr: variants[0].clone(),
                is_resource: false,
                is_atomic_bool: false,
            });
        }
    }

    // Include all mutated resource fields (Option/timer/handle/collection — a populated-but-never-cleared
    // resource is literally a teardown leak target!), and active boolean state flags.
    let any_active = state_fields.iter().any(|f| f.is_active_state_var());
    for sf in state_fields {
        if !sf.is_mutated() {
            continue;
        }
        let is_resource_kind = matches!(
            sf.kind.as_str(),
            "option" | "timer" | "handle" | "once_lock" | "collection"
        );
        if any_active && !is_resource_kind && !sf.is_active_state_var() {
            continue;
        }
        if out.iter().any(|e| e.source_name == sf.name) {
            continue;
        }
        let base = sanitize_lower_ident(&sf.name, "f");
        let (domain, raw_ilvm, is_resource) = match sf.kind.as_str() {
            "bool" | "atomic_bool" => (ExtractedFieldDomain::Bool, base, false),
            "option" | "timer" | "handle" | "once_lock" => (
                ExtractedFieldDomain::Presence,
                format!("has_{base}"),
                true,
            ),
            "collection" => (
                ExtractedFieldDomain::Occupancy,
                format!("{base}_nonempty"),
                true,
            ),
            _ => continue,
        };
        let mut ilvm_name = if is_ilvm_keyword(&raw_ilvm) {
            format!("f_{raw_ilvm}")
        } else {
            raw_ilvm
        };
        while !used_names.insert(ilvm_name.clone()) {
            ilvm_name.push('_');
        }
        out.push(ExtractedField {
            source_name: sf.name.clone(),
            ilvm_name,
            domain,
            init_expr: "false".to_string(),
            is_resource,
            is_atomic_bool: sf.kind == "atomic_bool",
        });
    }
    out
}

/// Bind an unknown external condition expression to a reusable `cond_k: bool` flow parameter
/// (same-expression predicate binding inside a method eliminates mutually exclusive spurious paths).
struct ExtCondBinder {
    expr_to_param: BTreeMap<String, String>,
    params: Vec<(String, String)>,
}

impl ExtCondBinder {
    fn new() -> Self {
        Self {
            expr_to_param: BTreeMap::new(),
            params: Vec::new(),
        }
    }

    fn bind(&mut self, normalized_expr: String) -> Option<AbsCond> {
        let key = normalized_expr.trim().to_string();
        if key.is_empty() {
            return None;
        }
        if let Some(existing) = self.expr_to_param.get(&key) {
            return Some(AbsCond::ExternalParam {
                param_name: existing.clone(),
                source_hint: key,
            });
        }
        if self.params.len() >= MAX_EXT_PARAMS_PER_FLOW {
            // Reuse last bound symbol conservatively rather than blowing up parameter combinations
            let (pname, _) = self.params.last()?.clone();
            return Some(AbsCond::ExternalParam {
                param_name: pname,
                source_hint: key,
            });
        }
        let idx = self.params.len() + 1;
        let pname = format!("cond_{idx}");
        self.expr_to_param.insert(key.clone(), pname.clone());
        self.params.push((pname.clone(), key.clone()));
        Some(AbsCond::ExternalParam {
            param_name: pname,
            source_hint: key,
        })
    }
}

// ---------------------------------------------------------------------------
// Rust AST -> Abstract FSM Extractor (`syn`)
// ---------------------------------------------------------------------------

fn find_fallback_type_matrix(
    all_files: &[(&str, &str)],
    target_type: &str,
) -> Option<TypeStateMatrix> {
    for &(path, src) in all_files {
        if path.ends_with(".rs") {
            let Ok(file) = syn::parse_file(src) else {
                continue;
            };
            for item in &file.items {
                if let Item::Struct(st) = item
                    && st.ident == target_type
                {
                    return Some(TypeStateMatrix {
                        file: path.to_string(),
                        line: st.ident.span().start().line,
                        language: Language::Rust,
                        type_name: target_type.to_string(),
                        suppressed_clippy_bools: false,
                        has_teardown_method: false,
                        state_fields: Vec::new(),
                        methods: Vec::new(),
                        combo_states: 1,
                    });
                }
            }
        } else if path.ends_with(".ts")
            || path.ends_with(".tsx")
            || path.ends_with(".mts")
            || path.ends_with(".js")
            || path.ends_with(".mjs")
        {
            let alloc = Allocator::default();
            let st = SourceType::from_path(path).unwrap_or_else(|_| SourceType::ts());
            let parsed = Parser::new(&alloc, src, st).parse();
            for stmt in &parsed.program.body {
                let cls_opt = match stmt {
                    Statement::ClassDeclaration(c) => Some(c.as_ref()),
                    Statement::ExportDeclaration(e) => match &e.declaration {
                        oxc_ast::ast::Declaration::ClassDeclaration(c) => Some(c.as_ref()),
                        _ => None,
                    },
                    Statement::ExportDefaultDeclaration(e) => match &e.declaration {
                        oxc_ast::ast::ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                            Some(c.as_ref())
                        }
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(cls) = cls_opt
                    && cls.id.as_ref().is_some_and(|i| i.name.as_str() == target_type)
                {
                    let mut fields_map: BTreeMap<String, &'static str> = BTreeMap::new();
                    for elem in &cls.body.body {
                        if let ClassElement::PropertyDefinition(pd) = elem
                            && let Some(pname) = ts_prop_key_name(&pd.key)
                        {
                            let kind = pd
                                .value
                                .as_ref()
                                .map(infer_ts_expr_field_kind)
                                .unwrap_or("bool");
                            fields_map.insert(pname, kind);
                        } else if let ClassElement::MethodDefinition(md) = elem
                            && let Some(body) = &md.value.body
                        {
                            for s in &body.statements {
                                if let Statement::ExpressionStatement(es) = s
                                    && let Expression::AssignmentExpression(ae) = &es.expression
                                    && let Some(pname) = ts_assign_target_this_prop(&ae.left)
                                {
                                    fields_map
                                        .entry(pname)
                                        .or_insert_with(|| infer_ts_expr_field_kind(&ae.right));
                                }
                            }
                        }
                    }
                    let state_fields = fields_map
                        .into_iter()
                        .map(|(name, kind)| {
                            let mut f = AstStateField {
                                name,
                                ty: kind.to_string(),
                                kind: kind.to_string(),
                                populated_in: BTreeSet::new(),
                                cleared_in: BTreeSet::new(),
                                read_in: BTreeSet::new(),
                                guarded_in: BTreeSet::new(),
                            };
                            f.populated_in.insert("<ast>".to_string());
                            f.guarded_in.insert("<ast>".to_string());
                            f
                        })
                        .collect();
                    return Some(TypeStateMatrix {
                        file: path.to_string(),
                        line: byte_offset_to_line(src, cls.span.start as usize),
                        language: Language::TypeScript,
                        type_name: target_type.to_string(),
                        suppressed_clippy_bools: false,
                        has_teardown_method: false,
                        state_fields,
                        methods: Vec::new(),
                        combo_states: 1,
                    });
                }
            }
        } else if path.ends_with(".py") {
            let Ok(py::Mod::Module(module)) = py_parse(src, Mode::Module, path) else {
                continue;
            };
            for st in &module.body {
                if let PyStmt::ClassDef(cls) = st
                    && cls.name.as_str() == target_type
                {
                    let mut fields_map: BTreeMap<String, &'static str> = BTreeMap::new();
                    collect_py_class_attr_kinds(&cls.body, &mut fields_map);
                    let state_fields = fields_map
                        .into_iter()
                        .map(|(name, kind)| {
                            let mut f = AstStateField {
                                name,
                                ty: kind.to_string(),
                                kind: kind.to_string(),
                                populated_in: BTreeSet::new(),
                                cleared_in: BTreeSet::new(),
                                read_in: BTreeSet::new(),
                                guarded_in: BTreeSet::new(),
                            };
                            f.populated_in.insert("<ast>".to_string());
                            f.guarded_in.insert("<ast>".to_string());
                            f
                        })
                        .collect();
                    return Some(TypeStateMatrix {
                        file: path.to_string(),
                        line: byte_offset_to_line(src, cls.range.start().to_usize()),
                        language: Language::Python,
                        type_name: target_type.to_string(),
                        suppressed_clippy_bools: false,
                        has_teardown_method: false,
                        state_fields,
                        methods: Vec::new(),
                        combo_states: 1,
                    });
                }
            }
        }
    }
    None
}

fn infer_ts_expr_field_kind(expr: &Expression<'_>) -> &'static str {
    match expr {
        Expression::BooleanLiteral(_) => "bool",
        Expression::NullLiteral(_) => "option",
        Expression::Identifier(id) if id.name == "undefined" => "option",
        Expression::NewExpression(ne) => {
            if let Expression::Identifier(id) = &ne.callee
                && matches!(id.name.as_str(), "Map" | "Set" | "WeakMap" | "WeakSet" | "Array")
            {
                return "collection";
            }
            "option"
        }
        Expression::ArrayExpression(_) => "collection",
        _ => "option",
    }
}

fn collect_py_class_attr_kinds(stmts: &[PyStmt], out: &mut BTreeMap<String, &'static str>) {
    for st in stmts {
        match st {
            PyStmt::FunctionDef(f) => collect_py_class_attr_kinds(&f.body, out),
            PyStmt::AsyncFunctionDef(f) => collect_py_class_attr_kinds(&f.body, out),
            PyStmt::If(i) => {
                collect_py_class_attr_kinds(&i.body, out);
                collect_py_class_attr_kinds(&i.orelse, out);
            }
            PyStmt::Try(t) => {
                collect_py_class_attr_kinds(&t.body, out);
                for h in &t.handlers {
                    let py::ExceptHandler::ExceptHandler(eh) = h;
                    collect_py_class_attr_kinds(&eh.body, out);
                }
                collect_py_class_attr_kinds(&t.finalbody, out);
            }
            PyStmt::Assign(a) => {
                let kind = infer_py_expr_field_kind(&a.value);
                for t in &a.targets {
                    if let Some(fname) = py_expr_self_attr(t) {
                        out.entry(fname).or_insert(kind);
                    }
                }
            }
            PyStmt::AnnAssign(a) => {
                if let Some(val) = &a.value
                    && let Some(fname) = py_expr_self_attr(&a.target)
                {
                    out.entry(fname).or_insert(infer_py_expr_field_kind(val));
                }
            }
            _ => {}
        }
    }
}

fn infer_py_expr_field_kind(expr: &PyExpr) -> &'static str {
    match expr {
        PyExpr::Constant(c) => match &c.value {
            py::Constant::Bool(_) => "bool",
            py::Constant::None => "option",
            _ => "option",
        },
        PyExpr::Dict(_) | PyExpr::List(_) | PyExpr::Set(_) => "collection",
        PyExpr::Call(c) => {
            if let PyExpr::Name(n) = &*c.func
                && matches!(n.id.as_str(), "dict" | "set" | "list" | "deque")
            {
                return "collection";
            }
            "option"
        }
        _ => "option",
    }
}

fn extract_rust_fsm(
    all_files: &[(&str, &str)],
    matrix: &TypeStateMatrix,
) -> Result<ExtractedFsm, String> {
    // 1. Parse all Rust files in the workspace and collect enum definitions
    let mut parsed_files: Vec<(&str, syn::File)> = Vec::new();
    let mut workspace_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for &(path, src) in all_files {
        if !path.ends_with(".rs") {
            continue;
        }
        let Ok(f) = syn::parse_file(src) else {
            continue;
        };
        collect_rust_enums(&f.items, &mut workspace_enums);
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
    let target_file_norm = normalize_rel_path(&matrix.file);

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
    if fields.is_empty() {
        return Err(format!(
            "type `{}` has no extractable finite state fields",
            matrix.type_name
        ));
    }
    let field_map: BTreeMap<String, ExtractedField> = fields
        .iter()
        .map(|f| (f.source_name.clone(), f.clone()))
        .collect();

    // 3. Collect all matching `impl` / `impl Drop` blocks across same module family
    let mut flows: Vec<ExtractedFlow> = Vec::new();
    let mut has_teardown = false;
    let mut init_overrides: BTreeMap<String, String> = BTreeMap::new();
    let mut used_flow_names: BTreeSet<String> = BTreeSet::new();
    let mut ctor_candidates: Vec<(String, Vec<ExtractedParam>)> = Vec::new();
    let mut impls_default = derives_default;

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
            &matrix_methods,
            &mut init_overrides,
            &mut flows,
            &mut has_teardown,
            &mut used_flow_names,
            &mut ctor_candidates,
            &mut impls_default,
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

    // Collect `@ilvm-invariant` comment annotations and sound relational `assert!` / `debug_assert!`
    // invariants across the target struct and all matching `impl` blocks (including read-only methods).
    let mut user_invariants: Vec<ExtractedInvariant> = Vec::new();
    let mut used_inv_ids: BTreeSet<String> = BTreeSet::new();
    let mut seen_inv_exprs: BTreeSet<String> = BTreeSet::new();
    let mut inv_seq = 1usize;
    let has_rust_drop = flows.iter().any(|f| f.is_drop);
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
                has_rust_drop,
                &mut inv_seq,
                &mut used_inv_ids,
                &mut seen_inv_exprs,
                &mut user_invariants,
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
    if !referenced_fields.is_empty() {
        fields.retain(|f| referenced_fields.contains(&f.ilvm_name));
    }

    flows.truncate(MAX_FLOWS_PER_TYPE);

    Ok(ExtractedFsm {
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
        ilvm_source: String::new(),
    })
}

fn collect_rust_enums(items: &[Item], out: &mut BTreeMap<String, Vec<String>>) {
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

fn rust_attrs_derive_default(attrs: &[syn::Attribute]) -> bool {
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

fn rust_sig_returns_self(output: &syn::ReturnType, target_type: &str) -> bool {
    let syn::ReturnType::Type(_, ty) = output else {
        return false;
    };
    let s = compact_rust_type(ty);
    s == "Self" || s == target_type
}

fn rust_sig_returns_result(output: &syn::ReturnType) -> bool {
    let syn::ReturnType::Type(_, ty) = output else {
        return false;
    };
    let s = compact_rust_type(ty);
    let base = s.split('<').next().unwrap_or(&s).rsplit("::").next().unwrap_or(&s);
    base == "Result"
}

fn extract_rust_fn_params(sig: &syn::Signature) -> (bool, bool, Vec<ExtractedParam>) {
    let mut is_mut_self = false;
    let mut consumes_self = false;
    let mut params = Vec::new();
    for arg in &sig.inputs {
        match arg {
            syn::FnArg::Receiver(r) => {
                consumes_self = r.reference.is_none();
                is_mut_self = r.mutability.is_some();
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

#[allow(clippy::too_many_arguments)]
fn collect_rust_impls(
    items: &[Item],
    target_type: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    matrix_methods: &BTreeMap<&str, &crate::model::MethodFieldSummary>,
    init_overrides: &mut BTreeMap<String, String>,
    flows: &mut Vec<ExtractedFlow>,
    has_teardown: &mut bool,
    used_flow_names: &mut BTreeSet<String>,
    ctor_candidates: &mut Vec<(String, Vec<ExtractedParam>)>,
    impls_default: &mut bool,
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
                if base_self != target_type {
                    continue;
                }
                let is_drop_impl = imp.trait_.as_ref().is_some_and(|(_, path, _)| {
                    path.segments.last().is_some_and(|s| s.ident == "Drop")
                });
                let is_default_impl = imp.trait_.as_ref().is_some_and(|(_, path, _)| {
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
                        // Constructor: inspect struct literal initializers for `Self { ... }`
                        extract_rust_ctor_inits(&method.block, field_map, init_overrides);
                        if imp.trait_.is_none()
                            && rust_sig_returns_self(&method.sig.output, target_type)
                        {
                            let (_, _, cparams) = extract_rust_fn_params(&method.sig);
                            ctor_candidates.push((mname, cparams));
                        }
                        continue;
                    }

                    let meta = matrix_methods.get(mname.as_str()).copied();
                    if meta.is_some_and(|m| m.is_constructor || m.is_fluent_builder_step) {
                        continue;
                    }

                    let is_teardown = is_drop_impl || meta.is_some_and(|m| m.is_teardown);
                    let mut binder = ExtCondBinder::new();
                    let mut guard_aliases = BTreeSet::new();
                    let mut body = Vec::new();
                    let mut cp_count = 0usize;
                    lower_rust_block(
                        &method.block,
                        field_map,
                        wrapper_fields,
                        &mut guard_aliases,
                        &mut binder,
                        &mut cp_count,
                        &mut body,
                    );
                    let body = prune_noop_stmts(body);
                    if !has_effect_or_assign(&body) && !is_drop_impl {
                        continue;
                    }
                    let ext_params = retain_used_ext_params(&body, binder.params);
                    let (is_mut_self, consumes_self, params) = extract_rust_fn_params(&method.sig);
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
                        source_name: mname,
                        ilvm_name,
                        line: method.sig.ident.span().start().line,
                        is_async: method.sig.asyncness.is_some(),
                        is_teardown,
                        is_drop: is_drop_impl,
                        is_mut_self,
                        consumes_self,
                        returns_result,
                        params,
                        ext_params,
                        body,
                    });
                }
            }
            Item::Mod(m) => {
                if let Some((_, sub)) = &m.content {
                    collect_rust_impls(
                        sub,
                        target_type,
                        field_map,
                        wrapper_fields,
                        matrix_methods,
                        init_overrides,
                        flows,
                        has_teardown,
                        used_flow_names,
                        ctor_candidates,
                        impls_default,
                    );
                }
            }
            _ => {}
        }
    }
}

fn extract_rust_ctor_inits(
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

fn scan_rust_struct_init(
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

fn lower_rust_block(
    block: &Block,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    guard_aliases: &mut BTreeSet<String>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Local(local) => {
                if let Some(init) = &local.init {
                    if let Pat::Ident(pi) = &local.pat
                        && rust_expr_locks_wrapper(&init.expr, wrapper_fields)
                    {
                        guard_aliases.insert(pi.ident.to_string());
                    }
                    lower_rust_expr(
                        &init.expr,
                        field_map,
                        wrapper_fields,
                        guard_aliases,
                        binder,
                        cp_count,
                        out,
                    );
                }
            }
            Stmt::Expr(expr, _) => {
                lower_rust_expr(
                    expr,
                    field_map,
                    wrapper_fields,
                    guard_aliases,
                    binder,
                    cp_count,
                    out,
                );
            }
            _ => {}
        }
    }
}

fn lower_rust_expr(
    expr: &Expr,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    guard_aliases: &mut BTreeSet<String>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    match expr {
        Expr::Assign(assign) => {
            // Evaluate RHS side effects (e.g., `self.x = io().await?`) first
            lower_rust_expr(
                &assign.right,
                field_map,
                wrapper_fields,
                guard_aliases,
                binder,
                cp_count,
                out,
            );
            if let Some(fname) = rust_field_access(&assign.left, wrapper_fields, guard_aliases)
                && let Some(fld) = field_map.get(&fname)
                && let Some(val) = rust_rhs_for_field(&assign.right, fld)
            {
                out.push(AbsStmt::Assign {
                    ilvm_field: fld.ilvm_name.clone(),
                    expr: val,
                });
            }
        }
        Expr::MethodCall(mc) => {
            // Check receiver & args first for nested `.await` / `?`
            lower_rust_expr(
                &mc.receiver,
                field_map,
                wrapper_fields,
                guard_aliases,
                binder,
                cp_count,
                out,
            );
            for arg in &mc.args {
                lower_rust_expr(
                    arg,
                    field_map,
                    wrapper_fields,
                    guard_aliases,
                    binder,
                    cp_count,
                    out,
                );
            }
            let mname = mc.method.to_string();
            if let Some(fname) = rust_field_access(&mc.receiver, wrapper_fields, guard_aliases)
                && let Some(fld) = field_map.get(&fname)
            {
                match (&fld.domain, mname.as_str()) {
                    (ExtractedFieldDomain::Presence, "take" | "abort" | "cancel" | "close") => {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "false".to_string(),
                        });
                    }
                    (
                        ExtractedFieldDomain::Presence,
                        "replace" | "insert" | "get_or_insert" | "get_or_insert_with" | "set",
                    ) => {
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
            let cond = extract_rust_cond(&eif.cond, field_map, wrapper_fields, guard_aliases, binder);
            let mut cond_effects = Vec::new();
            if let Expr::Let(el) = &*eif.cond {
                lower_rust_expr(
                    &el.expr,
                    field_map,
                    wrapper_fields,
                    guard_aliases,
                    binder,
                    cp_count,
                    &mut cond_effects,
                );
            }
            let mut then_body = Vec::new();
            lower_rust_block(
                &eif.then_branch,
                field_map,
                wrapper_fields,
                guard_aliases,
                binder,
                cp_count,
                &mut then_body,
            );
            let mut else_body = Vec::new();
            if let Some((_, else_expr)) = &eif.else_branch {
                lower_rust_expr(
                    else_expr,
                    field_map,
                    wrapper_fields,
                    guard_aliases,
                    binder,
                    cp_count,
                    &mut else_body,
                );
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
            if let Some(fname) = rust_field_access(&em.expr, wrapper_fields, guard_aliases)
                && let Some(fld) = field_map.get(&fname)
            {
                let mut chain: Option<AbsStmt> = None;
                for arm in em.arms.iter().rev() {
                    let mut arm_body = Vec::new();
                    lower_rust_expr(
                        &arm.body,
                        field_map,
                        wrapper_fields,
                        guard_aliases,
                        binder,
                        cp_count,
                        &mut arm_body,
                    );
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
                            if let Some(c) = binder.bind(format!("match_default_{fname}")) {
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
                    lower_rust_expr(
                        &arm.body,
                        field_map,
                        wrapper_fields,
                        guard_aliases,
                        binder,
                        cp_count,
                        &mut arm_body,
                    );
                    if has_effect_or_assign(&arm_body) {
                        stateful_arms.push(arm_body);
                    }
                }
                if stateful_arms.len() == 1 {
                    out.extend(stateful_arms.remove(0));
                } else if stateful_arms.len() >= 2
                    && let Some(c) = binder.bind(format!("match_{}", em.expr.span().start().line))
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
            lower_rust_block(
                &eb.block,
                field_map,
                wrapper_fields,
                guard_aliases,
                binder,
                cp_count,
                out,
            );
        }
        Expr::Await(ea) => {
            lower_rust_expr(
                &ea.base,
                field_map,
                wrapper_fields,
                guard_aliases,
                binder,
                cp_count,
                out,
            );
            if *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                *cp_count += 1;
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
            lower_rust_expr(
                &et.expr,
                field_map,
                wrapper_fields,
                guard_aliases,
                binder,
                cp_count,
                out,
            );
            if !is_guarded && !inner_is_await && *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                *cp_count += 1;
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
                lower_rust_expr(
                    inner,
                    field_map,
                    wrapper_fields,
                    guard_aliases,
                    binder,
                    cp_count,
                    out,
                );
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
                lower_rust_expr(
                    arg,
                    field_map,
                    wrapper_fields,
                    guard_aliases,
                    binder,
                    cp_count,
                    out,
                );
            }
        }
        Expr::Paren(ep) => lower_rust_expr(
            &ep.expr,
            field_map,
            wrapper_fields,
            guard_aliases,
            binder,
            cp_count,
            out,
        ),
        _ => {}
    }
}

fn rust_try_has_err_cleanup(expr: &Expr) -> bool {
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

fn rust_expr_locks_wrapper(expr: &Expr, wrapper_fields: &BTreeSet<String>) -> bool {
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

fn rust_field_access(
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

fn rust_rhs_for_field(expr: &Expr, fld: &ExtractedField) -> Option<String> {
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

fn rust_enum_variant_from_expr(expr: &Expr) -> Option<String> {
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

fn rust_pat_cond(pat: &Pat, fld: &ExtractedField) -> Option<AbsCond> {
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

fn extract_rust_cond(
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
            let inner =
                extract_rust_cond(&eu.expr, field_map, wrapper_fields, guard_aliases, binder)?;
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

fn compact_rust_type(ty: &syn::Type) -> String {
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

fn compact_rust_expr(expr: &Expr) -> String {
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

// ---------------------------------------------------------------------------
// TypeScript / JavaScript AST -> Abstract FSM Extractor (`oxc_parser`)
// ---------------------------------------------------------------------------

fn extract_ts_fsm(
    all_files: &[(&str, &str)],
    matrix: &TypeStateMatrix,
) -> Result<ExtractedFsm, String> {
    let empty_enums = BTreeMap::new();
    let mut fields = build_extracted_fields(&matrix.state_fields, &empty_enums, &[]);
    if fields.is_empty() {
        return Err(format!(
            "class `{}` has no extractable finite state fields",
            matrix.type_name
        ));
    }
    let mut field_map: BTreeMap<String, ExtractedField> = fields
        .iter()
        .map(|f| (f.source_name.clone(), f.clone()))
        .collect();

    let matrix_methods: BTreeMap<&str, &crate::model::MethodFieldSummary> = matrix
        .methods
        .iter()
        .map(|m| (m.method_name.as_str(), m))
        .collect();

    // Find target file and resolve 1-hop superclass file if present
    let target_norm = normalize_rel_path(&matrix.file);
    let mut stem_to_src: BTreeMap<String, (&str, &str)> = BTreeMap::new();
    for &(p, s) in all_files {
        let stem = ts_file_stem(p);
        if !stem.is_empty() {
            stem_to_src.insert(stem, (p, s));
        }
    }

    let (_, src) = all_files
        .iter()
        .copied()
        .find(|(p, _)| normalize_rel_path(p) == target_norm)
        .ok_or_else(|| format!("source file `{}` not found", matrix.file))?;

    let allocator = Allocator::default();
    let source_type = SourceType::from_path(&matrix.file).unwrap_or_else(|_| SourceType::ts());
    let parsed = Parser::new(&allocator, src, source_type).parse();

    // Collect relative imports so `super.close()` can propagate ancestor clears
    let mut imported_from: BTreeMap<String, String> = BTreeMap::new();
    for stmt in &parsed.program.body {
        if let Statement::ImportDeclaration(imp) = stmt
            && let Some(spec_str) = imp.source.value.as_str()
            && let Some(resolved) = resolve_ts_relative_import(&target_norm, spec_str)
            && let Some(specs) = &imp.specifiers
        {
            for sp in specs {
                match sp {
                    oxc_ast::ast::ImportDeclarationSpecifier::ImportSpecifier(s) => {
                        imported_from.insert(s.local.name.to_string(), resolved.clone());
                    }
                    oxc_ast::ast::ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                        imported_from.insert(s.local.name.to_string(), resolved.clone());
                    }
                    _ => {}
                }
            }
        }
    }

    let mut flows = Vec::new();
    let mut has_teardown = false;
    let mut init_overrides = BTreeMap::new();
    let mut used_flow_names = BTreeSet::new();

    for stmt in &parsed.program.body {
        let class_opt = match stmt {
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
        let Some(cls) = class_opt else { continue };
        let Some(id) = &cls.id else { continue };
        if id.name.as_str() != matrix.type_name {
            continue;
        }

        // Merge direct non-static boolean class properties (e.g. `#closed: boolean = false`
        // guarded through `get closed()`) so TS has full parity with Rust's struct field scan;
        // unused synthetic fields are pruned after lowering flows.
        let mut synthetic_ts_fields: BTreeSet<String> = BTreeSet::new();
        let mut used_ilvm_names: BTreeSet<String> =
            fields.iter().map(|f| f.ilvm_name.clone()).collect();
        for elem in &cls.body.body {
            if let ClassElement::PropertyDefinition(pd) = elem
                && !pd.r#static
                && let Some(pname) = ts_prop_key_name(&pd.key)
                && !field_map.contains_key(&pname)
            {
                let bool_init = match &pd.value {
                    Some(Expression::BooleanLiteral(b)) => Some(if b.value { "true" } else { "false" }),
                    _ => None,
                };
                let is_bool_ann = pd.type_annotation.as_ref().is_some_and(|ta| {
                    matches!(ta.type_annotation, oxc_ast::ast::TSType::TSBooleanKeyword(_))
                });
                if let Some(init) = bool_init.or(if is_bool_ann { Some("false") } else { None }) {
                    let mut ilvm_name = sanitize_lower_ident(&pname, "f");
                    let base = ilvm_name.clone();
                    let mut k = 2usize;
                    while !used_ilvm_names.insert(ilvm_name.clone()) {
                        ilvm_name = format!("{base}_{k}");
                        k += 1;
                    }
                    let ef = ExtractedField {
                        source_name: pname.clone(),
                        ilvm_name: ilvm_name.clone(),
                        domain: ExtractedFieldDomain::Bool,
                        init_expr: init.to_string(),
                        is_resource: false,
                        is_atomic_bool: false,
                    };
                    synthetic_ts_fields.insert(ilvm_name);
                    fields.push(ef.clone());
                    field_map.insert(pname, ef);
                }
            }
        }

        // Collect 1-hop superclass method clear assignments if superclass is in workspace
        let super_clears = collect_ts_super_clears(cls, &imported_from, &stem_to_src, &field_map);
        let mut ts_ctor_params: Vec<ExtractedParam> = Vec::new();

        // Collect `get prop()` single-return getters for condition inlining (e.g. `get closed() { return this._closed; }`)
        let mut ts_getters: BTreeMap<String, &Expression<'_>> = BTreeMap::new();
        for elem in &cls.body.body {
            if let ClassElement::MethodDefinition(md) = elem
                && md.kind == oxc_ast::ast::MethodDefinitionKind::Get
                && let Some(gname) = ts_prop_key_name(&md.key)
                && let Some(body) = &md.value.body
                && let Some(Statement::ReturnStatement(ret)) = body.statements.last()
                && let Some(arg) = &ret.argument
            {
                ts_getters.insert(gname, arg);
            }
        }

        // Pre-lower private / `#private` / protected helper methods (2 passes for 2-hop chains)
        // so public callers inline their state transitions cleanly.
        let mut ts_helpers: BTreeMap<String, Vec<AbsStmt>> = BTreeMap::new();
        for _pass in 0..2 {
            let snapshot = ts_helpers.clone();
            let env = TsLowerEnv {
                src,
                field_map: &field_map,
                super_clears: &super_clears,
                getters: &ts_getters,
                helpers: &snapshot,
            };
            for elem in &cls.body.body {
                let ClassElement::MethodDefinition(md) = elem else {
                    continue;
                };
                if !matches!(md.kind, oxc_ast::ast::MethodDefinitionKind::Method) {
                    continue;
                }
                let is_private_or_protected =
                    matches!(md.key, oxc_ast::ast::PropertyKey::PrivateIdentifier(_))
                        || matches!(
                            md.accessibility,
                            Some(
                                oxc_ast::ast::TSAccessibility::Private
                                    | oxc_ast::ast::TSAccessibility::Protected
                            )
                        );
                let Some(mname) = ts_prop_key_name(&md.key) else {
                    continue;
                };
                let is_teardown_delegate = matrix_methods
                    .get(mname.as_str())
                    .is_some_and(|m| m.is_teardown);
                if !is_private_or_protected && !is_teardown_delegate {
                    continue;
                }
                let Some(body) = &md.value.body else {
                    continue;
                };
                let mut binder = ExtCondBinder::new();
                let mut cp_count = 0usize;
                let mut abs_body = Vec::new();
                let mut ctx = TsTryCtx::default();
                lower_ts_stmts(
                    &body.statements,
                    &env,
                    Some(&mname),
                    &mut ctx,
                    &mut binder,
                    &mut cp_count,
                    &mut abs_body,
                );
                let abs_body = prune_noop_stmts(abs_body);
                if has_effect_or_assign(&abs_body) {
                    ts_helpers.insert(mname, abs_body);
                }
            }
        }

        let ts_env = TsLowerEnv {
            src,
            field_map: &field_map,
            super_clears: &super_clears,
            getters: &ts_getters,
            helpers: &ts_helpers,
        };

        for elem in &cls.body.body {
            if let ClassElement::PropertyDefinition(pd) = elem
                && let Some(pname) = ts_prop_key_name(&pd.key)
                && let Some(fld) = field_map.get(&pname)
                && let Some(val_expr) = &pd.value
                && let Some(v) = ts_rhs_for_field(val_expr, fld)
            {
                init_overrides.insert(pname, v);
            }
            if let ClassElement::MethodDefinition(md) = elem {
                let Some(mname) = ts_prop_key_name(&md.key) else {
                    continue;
                };
                let Some(body) = &md.value.body else {
                    continue;
                };
                if md.kind == oxc_ast::ast::MethodDefinitionKind::Constructor {
                    ts_ctor_params = extract_ts_params(&md.value.params, src);
                    for s in &body.statements {
                        extract_ts_ctor_init(s, &field_map, &mut init_overrides);
                    }
                    continue;
                }
                if matches!(
                    md.kind,
                    oxc_ast::ast::MethodDefinitionKind::Get
                        | oxc_ast::ast::MethodDefinitionKind::Set
                ) {
                    continue;
                }
                // Respect ECMAScript `#private` and TypeScript `private` visibility: external
                // callers cannot invoke private helpers directly; their effects are already
                // inlined into public callers via `ts_helpers`.
                let is_ecmascript_private =
                    matches!(md.key, oxc_ast::ast::PropertyKey::PrivateIdentifier(_));
                let is_ts_private =
                    matches!(md.accessibility, Some(oxc_ast::ast::TSAccessibility::Private));
                let is_ts_protected =
                    matches!(md.accessibility, Some(oxc_ast::ast::TSAccessibility::Protected));
                if is_ecmascript_private || is_ts_private {
                    continue;
                }
                let meta = matrix_methods.get(mname.as_str()).copied();
                // On `abstract class`, `protected` non-teardown hooks (e.g. `_connectInitial`)
                // are subclass-only initializers, not standalone public adversary entrypoints.
                if cls.r#abstract && is_ts_protected && !meta.is_some_and(|m| m.is_teardown) {
                    continue;
                }
                let mut binder = ExtCondBinder::new();
                let mut cp_count = 0usize;
                let mut abs_body = Vec::new();
                let mut ctx = TsTryCtx::default();
                lower_ts_stmts(
                    &body.statements,
                    &ts_env,
                    Some(&mname),
                    &mut ctx,
                    &mut binder,
                    &mut cp_count,
                    &mut abs_body,
                );
                let abs_body = prune_noop_stmts(abs_body);
                if !has_effect_or_assign(&abs_body) {
                    continue;
                }
                let is_teardown = meta
                    .map(|m| m.is_teardown)
                    .unwrap_or_else(|| is_structural_teardown_body(&abs_body, &fields));
                let ext_params = retain_used_ext_params(&abs_body, binder.params);
                let params = extract_ts_params(&md.value.params, src);
                if is_teardown {
                    has_teardown = true;
                }
                let base_flow = if is_teardown {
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
                let line = byte_offset_to_line(src, md.span.start as usize);
                flows.push(ExtractedFlow {
                    source_name: mname,
                    ilvm_name,
                    line,
                    is_async: md.value.r#async,
                    is_teardown,
                    is_drop: false,
                    is_mut_self: true,
                    consumes_self: false,
                    returns_result: false,
                    params,
                    ext_params,
                    body: abs_body,
                });
            }
        }
        let ts_default_ok = ts_ctor_params.iter().all(|p| p.has_default);
        for fld in &mut fields {
            if let Some(v) = init_overrides.get(&fld.source_name) {
                fld.init_expr = v.clone();
            }
        }
        let mut user_invariants: Vec<ExtractedInvariant> = Vec::new();
        let mut used_inv_ids: BTreeSet<String> = BTreeSet::new();
        let mut seen_inv_exprs: BTreeSet<String> = BTreeSet::new();
        let mut inv_seq = 1usize;
        let cls_start = byte_offset_to_line(src, cls.span.start as usize);
        let cls_end = byte_offset_to_line(src, cls.span.end as usize).max(cls_start);
        collect_annotation_invariants(
            src,
            &[(cls_start, cls_end)],
            &fields,
            &empty_enums,
            has_teardown,
            false,
            &mut inv_seq,
            &mut used_inv_ids,
            &mut seen_inv_exprs,
            &mut user_invariants,
        )?;
        let mut assert_seq = 1usize;
        let mut ts_asserts: Vec<(AbsCond, usize, bool)> = Vec::new();
        collect_ts_class_asserts(cls, src, &field_map, &mut ts_asserts);
        for (cond, line, in_inv_method) in ts_asserts {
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
        let mut ts_ref_fields = BTreeSet::new();
        for fl in &flows {
            collect_referenced_fields_stmts(&fl.body, &mut ts_ref_fields);
        }
        for inv in &user_invariants {
            collect_ident_tokens(&inv.expr, &mut ts_ref_fields);
        }
        if !synthetic_ts_fields.is_empty() {
            fields.retain(|f| {
                !synthetic_ts_fields.contains(&f.ilvm_name) || ts_ref_fields.contains(&f.ilvm_name)
            });
        }
        flows.truncate(MAX_FLOWS_PER_TYPE);

        return Ok(ExtractedFsm {
            file: matrix.file.clone(),
            line: matrix.line,
            language: Language::TypeScript,
            type_name: matrix.type_name.clone(),
            module_name: to_snake_module(&matrix.type_name),
            enums: empty_enums,
            fields,
            has_teardown,
            ctor_name: Some("constructor".to_string()),
            ctor_params: ts_ctor_params,
            is_default_constructible: ts_default_ok,
            flows,
            user_invariants,
            ilvm_source: String::new(),
        });
    }

    for fld in &mut fields {
        if let Some(v) = init_overrides.get(&fld.source_name) {
            fld.init_expr = v.clone();
        }
    }
    flows.truncate(MAX_FLOWS_PER_TYPE);

    Ok(ExtractedFsm {
        file: matrix.file.clone(),
        line: matrix.line,
        language: Language::TypeScript,
        type_name: matrix.type_name.clone(),
        module_name: to_snake_module(&matrix.type_name),
        enums: empty_enums,
        fields,
        has_teardown,
        ctor_name: Some("constructor".to_string()),
        ctor_params: Vec::new(),
        is_default_constructible: true,
        flows,
        user_invariants: Vec::new(),
        ilvm_source: String::new(),
    })
}

fn extract_ts_params(
    params: &oxc_ast::ast::FormalParameters<'_>,
    src: &str,
) -> Vec<ExtractedParam> {
    let mut out = Vec::new();
    for (idx, p) in params.items.iter().enumerate() {
        let name = match &p.pattern {
            oxc_ast::ast::BindingPattern::BindingIdentifier(id) => id.name.to_string(),
            _ => format!("arg_{idx}"),
        };
        let ty = p
            .type_annotation
            .as_ref()
            .and_then(|ta| {
                let sp = oxc_span::GetSpan::span(ta.as_ref());
                src.get(sp.start as usize..sp.end as usize)
            })
            .map(|s| s.trim().trim_start_matches(':').trim().to_string())
            .unwrap_or_else(|| "any".to_string());
        out.push(ExtractedParam {
            name,
            ty,
            has_default: p.optional || p.initializer.is_some(),
        });
    }
    out
}

fn collect_ts_super_clears(
    cls: &oxc_ast::ast::Class<'_>,
    imported_from: &BTreeMap<String, String>,
    stem_to_src: &BTreeMap<String, (&str, &str)>,
    field_map: &BTreeMap<String, ExtractedField>,
) -> BTreeMap<String, Vec<AbsStmt>> {
    let mut out = BTreeMap::new();
    let Some(heritage) = cls.heritage.as_ref() else {
        return out;
    };
    let Expression::Identifier(sup_id) = &heritage.expression else {
        return out;
    };
    let sup_name = sup_id.name.as_str();
    let Some(stem) = imported_from.get(sup_name) else {
        return out;
    };
    let Some(&(sup_path, sup_src)) = stem_to_src.get(stem) else {
        return out;
    };
    let alloc = Allocator::default();
    let st = SourceType::from_path(sup_path).unwrap_or_else(|_| SourceType::ts());
    let parsed = Parser::new(&alloc, sup_src, st).parse();
    for stmt in &parsed.program.body {
        let cls_opt = match stmt {
            Statement::ClassDeclaration(c) => Some(c.as_ref()),
            Statement::ExportDeclaration(e) => match &e.declaration {
                oxc_ast::ast::Declaration::ClassDeclaration(c) => Some(c.as_ref()),
                _ => None,
            },
            _ => None,
        };
        let Some(sc) = cls_opt else { continue };
        if sc.id.as_ref().is_none_or(|i| i.name.as_str() != sup_name) {
            continue;
        }
        for elem in &sc.body.body {
            if let ClassElement::MethodDefinition(md) = elem
                && let Some(mname) = ts_prop_key_name(&md.key)
                && let Some(body) = &md.value.body
            {
                let mut binder = ExtCondBinder::new();
                let mut cp = 0usize;
                let mut stmts = Vec::new();
                let mut ctx = TsTryCtx::default();
                let empty_super = BTreeMap::new();
                let empty_getters = BTreeMap::new();
                let empty_helpers = BTreeMap::new();
                let sup_env = TsLowerEnv {
                    src: sup_src,
                    field_map,
                    super_clears: &empty_super,
                    getters: &empty_getters,
                    helpers: &empty_helpers,
                };
                lower_ts_stmts(
                    &body.statements,
                    &sup_env,
                    Some(&mname),
                    &mut ctx,
                    &mut binder,
                    &mut cp,
                    &mut stmts,
                );
                // Keep direct field assignments for super.<m>() inlining
                let assigns: Vec<AbsStmt> = stmts
                    .into_iter()
                    .filter(|s| matches!(s, AbsStmt::Assign { .. }))
                    .collect();
                if !assigns.is_empty() {
                    out.insert(mname, assigns);
                }
            }
        }
    }
    out
}

#[derive(Default)]
struct TsTryCtx {
    catch_stack: Vec<Vec<AbsStmt>>,
    finally_stack: Vec<Vec<AbsStmt>>,
}

impl TsTryCtx {
    fn error_cleanup(&self) -> Vec<AbsStmt> {
        let mut out = Vec::new();
        if let Some(c) = self.catch_stack.last() {
            out.extend(c.clone());
        }
        for f in self.finally_stack.iter().rev() {
            out.extend(f.clone());
        }
        out.push(AbsStmt::ReturnErr("thrown".to_string()));
        out
    }

    fn cancel_cleanup(&self) -> Vec<AbsStmt> {
        let mut out = Vec::new();
        for f in self.finally_stack.iter().rev() {
            out.extend(f.clone());
        }
        out.push(AbsStmt::ReturnErr("cancelled".to_string()));
        out
    }
}

fn extract_ts_ctor_init(
    stmt: &Statement<'_>,
    field_map: &BTreeMap<String, ExtractedField>,
    out: &mut BTreeMap<String, String>,
) {
    if let Statement::ExpressionStatement(es) = stmt
        && let Expression::AssignmentExpression(ae) = &es.expression
        && let Some(fname) = ts_assign_target_this_prop(&ae.left)
        && let Some(fld) = field_map.get(&fname)
        && let Some(v) = ts_rhs_for_field(&ae.right, fld)
    {
        out.insert(fname, v);
    }
}

#[allow(clippy::too_many_arguments)]
struct TsLowerEnv<'a, 'b> {
    src: &'a str,
    field_map: &'b BTreeMap<String, ExtractedField>,
    super_clears: &'b BTreeMap<String, Vec<AbsStmt>>,
    getters: &'b BTreeMap<String, &'a Expression<'a>>,
    helpers: &'b BTreeMap<String, Vec<AbsStmt>>,
}

fn lower_ts_stmts(
    stmts: &[Statement<'_>],
    env: &TsLowerEnv<'_, '_>,
    current_method: Option<&str>,
    ctx: &mut TsTryCtx,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    for stmt in stmts {
        match stmt {
            Statement::BlockStatement(bs) => lower_ts_stmts(
                &bs.body,
                env,
                current_method,
                ctx,
                binder,
                cp_count,
                out,
            ),
            Statement::ExpressionStatement(es) => lower_ts_expr(
                &es.expression,
                env,
                current_method,
                ctx,
                binder,
                cp_count,
                out,
            ),
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init {
                        lower_ts_expr(init, env, current_method, ctx, binder, cp_count, out);
                    }
                }
            }
            Statement::IfStatement(ifs) => {
                let cond =
                    extract_ts_cond_with_getters(&ifs.test, env.src, env.field_map, env.getters, binder, 0);
                let mut then_body = Vec::new();
                lower_ts_stmts(
                    std::slice::from_ref(&ifs.consequent),
                    env,
                    current_method,
                    ctx,
                    binder,
                    cp_count,
                    &mut then_body,
                );
                let mut else_body = Vec::new();
                if let Some(alt) = &ifs.alternate {
                    lower_ts_stmts(
                        std::slice::from_ref(alt),
                        env,
                        current_method,
                        ctx,
                        binder,
                        cp_count,
                        &mut else_body,
                    );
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
            Statement::TryStatement(ts) => {
                let mut fin_stmts = Vec::new();
                if let Some(fin) = &ts.finalizer {
                    let mut dummy_cp = *cp_count;
                    lower_ts_stmts(
                        &fin.body,
                        env,
                        current_method,
                        ctx,
                        binder,
                        &mut dummy_cp,
                        &mut fin_stmts,
                    );
                }
                let mut catch_stmts = Vec::new();
                if let Some(handler) = &ts.handler {
                    let mut dummy_cp = *cp_count;
                    lower_ts_stmts(
                        &handler.body.body,
                        env,
                        current_method,
                        ctx,
                        binder,
                        &mut dummy_cp,
                        &mut catch_stmts,
                    );
                }
                if !fin_stmts.is_empty() {
                    ctx.finally_stack.push(fin_stmts.clone());
                }
                if !catch_stmts.is_empty() {
                    ctx.catch_stack.push(catch_stmts);
                }
                lower_ts_stmts(
                    &ts.block.body,
                    env,
                    current_method,
                    ctx,
                    binder,
                    cp_count,
                    out,
                );
                if ts.handler.is_some() && !ctx.catch_stack.is_empty() {
                    ctx.catch_stack.pop();
                }
                if !fin_stmts.is_empty() {
                    ctx.finally_stack.pop();
                    out.extend(fin_stmts);
                }
            }
            Statement::ThrowStatement(th) => {
                let mut err_path = ctx.error_cleanup();
                if *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                    // Direct throw unconditionally enters error cleanup
                    out.append(&mut err_path);
                } else {
                    out.push(AbsStmt::ReturnErr(format!(
                        "throw_L{}",
                        byte_offset_to_line(env.src, th.span.start as usize)
                    )));
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    lower_ts_expr(arg, env, current_method, ctx, binder, cp_count, out);
                }
                for f in ctx.finally_stack.iter().rev() {
                    out.extend(f.clone());
                }
                out.push(AbsStmt::ReturnOk);
            }
            _ => {}
        }
    }
}

fn lower_ts_expr(
    expr: &Expression<'_>,
    env: &TsLowerEnv<'_, '_>,
    current_method: Option<&str>,
    ctx: &mut TsTryCtx,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    match expr {
        Expression::AssignmentExpression(ae) => {
            lower_ts_expr(&ae.right, env, current_method, ctx, binder, cp_count, out);
            if let Some(fname) = ts_assign_target_this_prop(&ae.left)
                && let Some(fld) = env.field_map.get(&fname)
                && let Some(val) = ts_rhs_for_field(&ae.right, fld)
            {
                out.push(AbsStmt::Assign {
                    ilvm_field: fld.ilvm_name.clone(),
                    expr: val,
                });
            }
        }
        Expression::AwaitExpression(aw) => {
            lower_ts_expr(&aw.argument, env, current_method, ctx, binder, cp_count, out);
            if *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                *cp_count += 1;
                out.push(AbsStmt::IoCheckpoint {
                    line: byte_offset_to_line(env.src, aw.span.start as usize),
                    reason: "await".to_string(),
                    on_error: ctx.error_cleanup(),
                    on_cancel: ctx.cancel_cleanup(),
                });
            }
        }
        Expression::CallExpression(ce) => {
            lower_ts_call(ce, env, current_method, ctx, binder, cp_count, out);
        }
        Expression::NewExpression(ne) => {
            // Lower `new Promise((resolve, reject) => { ... })` executor callbacks so async TS
            // methods wrapping child_process/socket init in `new Promise(...)` preserve state writes.
            let is_promise_ctor = matches!(
                &ne.callee,
                Expression::Identifier(id) if id.name == "Promise"
            );
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    if is_promise_ctor {
                        match e {
                            Expression::ArrowFunctionExpression(af) => {
                                match &af.body {
                                    oxc_ast::ast::ArrowFunctionBody::FunctionBody(fb) => {
                                        lower_ts_stmts(
                                            &fb.statements,
                                            env,
                                            current_method,
                                            ctx,
                                            binder,
                                            cp_count,
                                            out,
                                        );
                                    }
                                    other => {
                                        if let Some(ex) = other.as_expression() {
                                            lower_ts_expr(
                                                ex,
                                                env,
                                                current_method,
                                                ctx,
                                                binder,
                                                cp_count,
                                                out,
                                            );
                                        }
                                    }
                                }
                                continue;
                            }
                            Expression::FunctionExpression(fe) => {
                                if let Some(body) = &fe.body {
                                    lower_ts_stmts(
                                        &body.statements,
                                        env,
                                        current_method,
                                        ctx,
                                        binder,
                                        cp_count,
                                        out,
                                    );
                                    continue;
                                }
                            }
                            _ => {}
                        }
                    }
                    lower_ts_expr(e, env, current_method, ctx, binder, cp_count, out);
                }
            }
        }
        Expression::ParenthesizedExpression(pe) => {
            lower_ts_expr(&pe.expression, env, current_method, ctx, binder, cp_count, out)
        }
        _ => {}
    }
}

fn lower_ts_call(
    ce: &CallExpression<'_>,
    env: &TsLowerEnv<'_, '_>,
    current_method: Option<&str>,
    ctx: &mut TsTryCtx,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    // assert(cond) / invariant(cond) precondition guard on tracked fields
    if let Some((cond, _)) = extract_ts_assert_call(ce, env.src, env.field_map) {
        out.push(AbsStmt::If {
            cond: AbsCond::Not(Box::new(cond)),
            then_body: vec![AbsStmt::ReturnErr("assert_failed".to_string())],
            else_body: Vec::new(),
        });
        return;
    }

    // clearTimeout(this.t) / clearInterval(this.t)
    if let Expression::Identifier(id) = &ce.callee
        && matches!(id.name.as_str(), "clearTimeout" | "clearInterval")
        && let Some(oxc_ast::ast::Argument::StaticMemberExpression(sm)) = ce.arguments.first()
        && matches!(sm.object, Expression::ThisExpression(_))
        && let Some(fld) = env.field_map.get(sm.property.name.as_str())
    {
        out.push(AbsStmt::Assign {
            ilvm_field: fld.ilvm_name.clone(),
            expr: "false".to_string(),
        });
        return;
    }

    if let Some(mem) = ce.callee.as_member_expression() {
        let mname: Option<String> = match mem {
            MemberExpression::StaticMemberExpression(s) => Some(s.property.name.to_string()),
            MemberExpression::PrivateFieldExpression(p) => Some(format!("#{}", p.field.name)),
            _ => None,
        };
        if let Some(mname) = mname {
            // super.close() -> inline ancestor clears
            if matches!(mem.object(), Expression::Super(_)) {
                if let Some(stmts) = env.super_clears.get(mname.as_str()) {
                    out.extend(stmts.clone());
                }
                return;
            }
            // Intra-class private/protected helper inlining: `this._helper()` / `this.#helper()`
            if matches!(mem.object(), Expression::ThisExpression(_))
                && current_method != Some(mname.as_str())
                && let Some(helper_stmts) = env.helpers.get(mname.as_str())
            {
                inline_helper_stmts(helper_stmts, binder, out);
                return;
            }
            // this.<field>.<method>(...)
            if let Some(fname) = ts_expr_this_prop(mem.object())
                && let Some(fld) = env.field_map.get(&fname)
            {
                match (&fld.domain, mname.as_str()) {
                    (ExtractedFieldDomain::Occupancy, "set" | "add" | "push" | "unshift") => {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "true".to_string(),
                        });
                    }
                    (ExtractedFieldDomain::Presence, "next" | "emit") => {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "true".to_string(),
                        });
                    }
                    (
                        ExtractedFieldDomain::Occupancy | ExtractedFieldDomain::Presence,
                        "clear"
                        | "abort"
                        | "close"
                        | "cancel"
                        | "dispose"
                        | "destroy"
                        | "complete"
                        | "unsubscribe"
                        | "removeAllListeners",
                    ) => {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "false".to_string(),
                        });
                    }
                    _ => {}
                }
            }
        }
    }

    for arg in &ce.arguments {
        if let Some(e) = arg.as_expression() {
            lower_ts_expr(e, env, current_method, ctx, binder, cp_count, out);
        }
    }
}

fn extract_ts_cond(
    expr: &Expression<'_>,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    binder: &mut ExtCondBinder,
) -> Option<AbsCond> {
    let empty_getters = BTreeMap::new();
    extract_ts_cond_with_getters(expr, src, field_map, &empty_getters, binder, 0)
}

fn extract_ts_cond_with_getters(
    expr: &Expression<'_>,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    getters: &BTreeMap<String, &Expression<'_>>,
    binder: &mut ExtCondBinder,
    depth: usize,
) -> Option<AbsCond> {
    match expr {
        Expression::ParenthesizedExpression(p) => {
            extract_ts_cond_with_getters(&p.expression, src, field_map, getters, binder, depth)
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            let inner =
                extract_ts_cond_with_getters(&u.argument, src, field_map, getters, binder, depth)?;
            Some(AbsCond::Not(Box::new(inner)))
        }
        Expression::LogicalExpression(le) => {
            let l = extract_ts_cond_with_getters(&le.left, src, field_map, getters, binder, depth)?;
            let r =
                extract_ts_cond_with_getters(&le.right, src, field_map, getters, binder, depth)?;
            match le.operator {
                LogicalOperator::And => Some(AbsCond::And(Box::new(l), Box::new(r))),
                LogicalOperator::Or => Some(AbsCond::Or(Box::new(l), Box::new(r))),
                LogicalOperator::Coalesce => Some(l),
            }
        }
        Expression::BinaryExpression(be) => {
            let is_eq = matches!(
                be.operator,
                BinaryOperator::Equality | BinaryOperator::StrictEquality
            );
            let is_ne = matches!(
                be.operator,
                BinaryOperator::Inequality | BinaryOperator::StrictInequality
            );
            if (is_eq || is_ne)
                && let Some(fname) = ts_expr_this_prop(&be.left)
                && let Some(fld) = field_map.get(&fname)
                && let Some(val) = ts_rhs_for_field(&be.right, fld)
            {
                let b = val == "true";
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: if is_eq { b } else { !b },
                });
            }
            let span = oxc_span::GetSpan::span(expr);
            let slice = src
                .get(span.start as usize..span.end as usize)
                .unwrap_or("ext");
            binder.bind(slice.to_string())
        }
        _ => {
            if let Some(fname) = ts_expr_this_prop(expr) {
                if let Some(fld) = field_map.get(&fname) {
                    return Some(AbsCond::FieldBool {
                        ilvm_field: fld.ilvm_name.clone(),
                        expected: true,
                    });
                }
                if depth < 2
                    && let Some(g_expr) = getters.get(&fname)
                {
                    return extract_ts_cond_with_getters(
                        g_expr,
                        src,
                        field_map,
                        getters,
                        binder,
                        depth + 1,
                    );
                }
            }
            let span = oxc_span::GetSpan::span(expr);
            let slice = src
                .get(span.start as usize..span.end as usize)
                .unwrap_or("ext");
            binder.bind(slice.to_string())
        }
    }
}

fn ts_prop_key_name(key: &oxc_ast::ast::PropertyKey<'_>) -> Option<String> {
    match key {
        oxc_ast::ast::PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        oxc_ast::ast::PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name)),
        _ => None,
    }
}

fn ts_expr_this_prop(expr: &Expression<'_>) -> Option<String> {
    match expr {
        Expression::StaticMemberExpression(sm) if matches!(sm.object, Expression::ThisExpression(_)) => {
            Some(sm.property.name.to_string())
        }
        Expression::PrivateFieldExpression(pf) if matches!(pf.object, Expression::ThisExpression(_)) => {
            Some(format!("#{}", pf.field.name))
        }
        Expression::ComputedMemberExpression(cm)
            if matches!(cm.object, Expression::ThisExpression(_)) =>
        {
            if let Expression::Identifier(id) = &cm.expression {
                Some(format!("[{}]", id.name))
            } else {
                None
            }
        }
        Expression::ChainExpression(ce) => match &ce.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(sm)
                if matches!(sm.object, Expression::ThisExpression(_)) =>
            {
                Some(sm.property.name.to_string())
            }
            _ => None,
        },
        _ => None,
    }
}

fn ts_assign_target_this_prop(target: &AssignmentTarget<'_>) -> Option<String> {
    match target {
        AssignmentTarget::StaticMemberExpression(sm)
            if matches!(sm.object, Expression::ThisExpression(_)) =>
        {
            Some(sm.property.name.to_string())
        }
        AssignmentTarget::PrivateFieldExpression(pf)
            if matches!(pf.object, Expression::ThisExpression(_)) =>
        {
            Some(format!("#{}", pf.field.name))
        }
        AssignmentTarget::ComputedMemberExpression(cm)
            if matches!(cm.object, Expression::ThisExpression(_)) =>
        {
            if let Expression::Identifier(id) = &cm.expression {
                Some(format!("[{}]", id.name))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn ts_rhs_for_field(expr: &Expression<'_>, fld: &ExtractedField) -> Option<String> {
    match &fld.domain {
        ExtractedFieldDomain::Bool => match expr {
            Expression::BooleanLiteral(b) => Some(if b.value { "true" } else { "false" }.to_string()),
            _ => None,
        },
        ExtractedFieldDomain::Presence => match expr {
            Expression::NullLiteral(_) => Some("false".to_string()),
            Expression::Identifier(id) if id.name == "undefined" => Some("false".to_string()),
            Expression::BooleanLiteral(b) => Some(if b.value { "true" } else { "false" }.to_string()),
            _ => Some("true".to_string()),
        },
        ExtractedFieldDomain::Occupancy => match expr {
            Expression::NewExpression(ne) => {
                if let Expression::Identifier(id) = &ne.callee
                    && matches!(id.name.as_str(), "Map" | "Set" | "WeakMap" | "WeakSet" | "Array")
                    && ne.arguments.is_empty()
                {
                    return Some("false".to_string());
                }
                None
            }
            Expression::ArrayExpression(ae) if ae.elements.is_empty() => Some("false".to_string()),
            Expression::NullLiteral(_) => Some("false".to_string()),
            Expression::Identifier(id) if id.name == "undefined" => Some("false".to_string()),
            _ => None,
        },
        ExtractedFieldDomain::Enum { .. } => None,
    }
}

// ---------------------------------------------------------------------------
// Python AST -> Abstract FSM Extractor (`rustpython-parser`)
// ---------------------------------------------------------------------------

fn extract_py_fsm(
    all_files: &[(&str, &str)],
    matrix: &TypeStateMatrix,
) -> Result<ExtractedFsm, String> {
    let empty_enums = BTreeMap::new();
    let mut fields = build_extracted_fields(&matrix.state_fields, &empty_enums, &[]);
    if fields.is_empty() {
        return Err(format!(
            "Python class `{}` has no extractable finite state fields",
            matrix.type_name
        ));
    }
    let mut field_map: BTreeMap<String, ExtractedField> = fields
        .iter()
        .map(|f| (f.source_name.clone(), f.clone()))
        .collect();

    let matrix_methods: BTreeMap<&str, &crate::model::MethodFieldSummary> = matrix
        .methods
        .iter()
        .map(|m| (m.method_name.as_str(), m))
        .collect();

    let target_norm = normalize_rel_path(&matrix.file);
    let (_, src) = all_files
        .iter()
        .copied()
        .find(|(p, _)| normalize_rel_path(p) == target_norm)
        .ok_or_else(|| format!("source file `{}` not found", matrix.file))?;

    let suite = py_parse(src, Mode::Module, &matrix.file)
        .map_err(|e| format!("failed to parse Python `{}`: {e}", matrix.file))?;
    let py::Mod::Module(module) = suite else {
        return Err("expected Python module".to_string());
    };

    let mut stem_to_idx: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, &(p, _)) in all_files.iter().enumerate() {
        let stem = py_file_stem(p);
        if !stem.is_empty() {
            stem_to_idx.insert(stem, idx);
        }
    }

    // Collect `from ... import ...` mappings for 1-hop superclass cleanup propagation
    let mut py_imports: BTreeMap<String, usize> = BTreeMap::new();
    for st in &module.body {
        if let PyStmt::ImportFrom(imp) = st {
            let level = imp.level.map(|l| l.to_usize()).unwrap_or(0);
            let mod_name = imp.module.as_ref().map(|m| m.as_str());
            if let Some(target_idx) =
                resolve_py_import_file(&target_norm, level, mod_name, &stem_to_idx)
            {
                for alias in &imp.names {
                    let local = alias
                        .asname
                        .as_ref()
                        .unwrap_or(&alias.name)
                        .as_str()
                        .to_string();
                    py_imports.insert(local, target_idx);
                }
            }
        }
    }

    let mut flows = Vec::new();
    let mut has_teardown = false;
    let mut init_overrides = BTreeMap::new();
    let mut used_flow_names = BTreeSet::new();

    for st in &module.body {
        let PyStmt::ClassDef(cls) = st else {
            continue;
        };
        if cls.name.as_str() != matrix.type_name {
            continue;
        }

        // Merge direct `__init__` boolean fields (e.g. `self._closed = False` read via `@property`)
        // so Python has parity with Rust/TS; unused synthetic fields are pruned after lowering.
        let mut synthetic_py_fields: BTreeSet<String> = BTreeSet::new();
        let mut used_py_ilvm: BTreeSet<String> =
            fields.iter().map(|f| f.ilvm_name.clone()).collect();
        for item in &cls.body {
            if let PyStmt::FunctionDef(f) = item
                && matches!(f.name.as_str(), "__init__" | "__post_init__")
            {
                for bs in &f.body {
                    let (target_opt, val_opt) = match bs {
                        PyStmt::Assign(a) if a.targets.len() == 1 => {
                            (py_expr_self_attr(&a.targets[0]), Some(&*a.value))
                        }
                        PyStmt::AnnAssign(a) => {
                            (py_expr_self_attr(&a.target), a.value.as_deref())
                        }
                        _ => (None, None),
                    };
                    if let (Some(fname), Some(PyExpr::Constant(c))) = (target_opt, val_opt)
                        && let py::Constant::Bool(b) = c.value
                        && !field_map.contains_key(&fname)
                    {
                        let mut ilvm_name = sanitize_lower_ident(&fname, "f");
                        let base = ilvm_name.clone();
                        let mut k = 2usize;
                        while !used_py_ilvm.insert(ilvm_name.clone()) {
                            ilvm_name = format!("{base}_{k}");
                            k += 1;
                        }
                        let ef = ExtractedField {
                            source_name: fname.clone(),
                            ilvm_name: ilvm_name.clone(),
                            domain: ExtractedFieldDomain::Bool,
                            init_expr: if b { "true" } else { "false" }.to_string(),
                            is_resource: false,
                            is_atomic_bool: false,
                        };
                        synthetic_py_fields.insert(ilvm_name);
                        fields.push(ef.clone());
                        field_map.insert(fname, ef);
                    }
                }
            }
        }

        let super_clears = collect_py_super_clears(cls, &py_imports, all_files, &field_map);
        let mut py_ctor_params: Vec<ExtractedParam> = Vec::new();

        // Collect `@property` single-return getters (e.g. `aiohttp::ClientSession.closed`)
        let mut py_properties: BTreeMap<String, &PyExpr> = BTreeMap::new();
        for item in &cls.body {
            if let PyStmt::FunctionDef(f) = item
                && py_has_property_decorator(&f.decorator_list)
                && let Some(PyStmt::Return(ret)) = f.body.last()
                && let Some(val) = ret.value.as_deref()
            {
                py_properties.insert(f.name.to_string(), val);
            }
        }

        // Scan which single-underscore `_helper` methods are called internally via `self._helper(...)`
        let mut called_internal_helpers: BTreeSet<String> = BTreeSet::new();
        for item in &cls.body {
            let (mname, body) = match item {
                PyStmt::FunctionDef(f) => (f.name.as_str(), &f.body),
                PyStmt::AsyncFunctionDef(f) => (f.name.as_str(), &f.body),
                _ => continue,
            };
            if matches!(mname, "__init__" | "__post_init__") {
                continue;
            }
            collect_py_called_self_methods(body, mname, &mut called_internal_helpers);
        }

        // Pre-lower private `_helper` methods (2 passes for 2-hop chains) for inlining into public callers
        let mut py_helpers: BTreeMap<String, Vec<AbsStmt>> = BTreeMap::new();
        for _pass in 0..2 {
            let snapshot = py_helpers.clone();
            let env = PyLowerEnv {
                src,
                field_map: &field_map,
                super_clears: &super_clears,
                properties: &py_properties,
                helpers: &snapshot,
            };
            for item in &cls.body {
                let (mname, body, is_prop) = match item {
                    PyStmt::FunctionDef(f) => (
                        f.name.to_string(),
                        &f.body,
                        py_has_property_decorator(&f.decorator_list),
                    ),
                    PyStmt::AsyncFunctionDef(f) => (f.name.to_string(), &f.body, false),
                    _ => continue,
                };
                let is_private_helper = mname.starts_with('_') && !mname.starts_with("__");
                let is_teardown_delegate = matrix_methods
                    .get(mname.as_str())
                    .is_some_and(|m| m.is_teardown);
                if is_prop || (!is_private_helper && !is_teardown_delegate) {
                    continue;
                }
                let mut binder = ExtCondBinder::new();
                let mut cp_count = 0usize;
                let mut abs_body = Vec::new();
                let mut ctx = PyTryCtx::default();
                lower_py_stmts(
                    body,
                    &env,
                    Some(&mname),
                    &mut ctx,
                    &mut binder,
                    &mut cp_count,
                    &mut abs_body,
                );
                let abs_body = prune_noop_stmts(abs_body);
                if has_effect_or_assign(&abs_body) {
                    py_helpers.insert(mname, abs_body);
                }
            }
        }

        let py_env = PyLowerEnv {
            src,
            field_map: &field_map,
            super_clears: &super_clears,
            properties: &py_properties,
            helpers: &py_helpers,
        };

        for item in &cls.body {
            let (mname, is_async, args, body, range_start, is_prop) = match item {
                PyStmt::FunctionDef(f) => (
                    f.name.to_string(),
                    false,
                    f.args.as_ref(),
                    &f.body,
                    f.range.start().to_usize(),
                    py_has_property_decorator(&f.decorator_list),
                ),
                PyStmt::AsyncFunctionDef(f) => (
                    f.name.to_string(),
                    true,
                    f.args.as_ref(),
                    &f.body,
                    f.range.start().to_usize(),
                    false,
                ),
                _ => continue,
            };

            if is_prop {
                continue;
            }
            if matches!(mname.as_str(), "__init__" | "__post_init__") {
                if mname == "__init__" {
                    py_ctor_params = extract_py_params(args, src);
                }
                for bs in body {
                    extract_py_ctor_init(bs, &field_map, &mut init_overrides);
                }
                continue;
            }
            // If a private `_helper` is called internally by another method in this class, its
            // state effects are already inlined into its callers — do not expose it as a separate
            // standalone public adversary entrypoint.
            if mname.starts_with('_')
                && !mname.starts_with("__")
                && called_internal_helpers.contains(&mname)
            {
                continue;
            }

            let meta = matrix_methods.get(mname.as_str()).copied();
            let mut binder = ExtCondBinder::new();
            let mut cp_count = 0usize;
            let mut abs_body = Vec::new();
            let mut ctx = PyTryCtx::default();
            lower_py_stmts(
                body,
                &py_env,
                Some(&mname),
                &mut ctx,
                &mut binder,
                &mut cp_count,
                &mut abs_body,
            );
            let abs_body = prune_noop_stmts(abs_body);
            if !has_effect_or_assign(&abs_body) {
                continue;
            }
            let is_teardown = meta
                .map(|m| m.is_teardown)
                .unwrap_or_else(|| is_structural_teardown_body(&abs_body, &fields));
            let ext_params = retain_used_ext_params(&abs_body, binder.params);
            let params = extract_py_params(args, src);
            if is_teardown {
                has_teardown = true;
            }
            let base_flow = if is_teardown {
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
                source_name: mname,
                ilvm_name,
                line: byte_offset_to_line(src, range_start),
                is_async,
                is_teardown,
                is_drop: false,
                is_mut_self: true,
                consumes_self: false,
                returns_result: false,
                params,
                ext_params,
                body: abs_body,
            });
        }
        let py_default_ok = py_ctor_params.iter().all(|p| p.has_default);
        for fld in &mut fields {
            if let Some(v) = init_overrides.get(&fld.source_name) {
                fld.init_expr = v.clone();
            }
        }
        let mut user_invariants: Vec<ExtractedInvariant> = Vec::new();
        let mut used_inv_ids: BTreeSet<String> = BTreeSet::new();
        let mut seen_inv_exprs: BTreeSet<String> = BTreeSet::new();
        let mut inv_seq = 1usize;
        let cls_start = byte_offset_to_line(src, cls.range.start().to_usize());
        let cls_end = byte_offset_to_line(src, cls.range.end().to_usize()).max(cls_start);
        collect_annotation_invariants(
            src,
            &[(cls_start, cls_end)],
            &fields,
            &empty_enums,
            has_teardown,
            false,
            &mut inv_seq,
            &mut used_inv_ids,
            &mut seen_inv_exprs,
            &mut user_invariants,
        )?;
        let mut assert_seq = 1usize;
        let mut py_asserts: Vec<(AbsCond, usize, bool)> = Vec::new();
        collect_py_class_asserts(cls, src, &field_map, &mut py_asserts);
        for (cond, line, in_inv_method) in py_asserts {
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
        let mut py_ref_fields = BTreeSet::new();
        for fl in &flows {
            collect_referenced_fields_stmts(&fl.body, &mut py_ref_fields);
        }
        for inv in &user_invariants {
            collect_ident_tokens(&inv.expr, &mut py_ref_fields);
        }
        if !synthetic_py_fields.is_empty() {
            fields.retain(|f| {
                !synthetic_py_fields.contains(&f.ilvm_name) || py_ref_fields.contains(&f.ilvm_name)
            });
        }
        flows.truncate(MAX_FLOWS_PER_TYPE);

        return Ok(ExtractedFsm {
            file: matrix.file.clone(),
            line: matrix.line,
            language: Language::Python,
            type_name: matrix.type_name.clone(),
            module_name: to_snake_module(&matrix.type_name),
            enums: empty_enums,
            fields,
            has_teardown,
            ctor_name: Some("__init__".to_string()),
            ctor_params: py_ctor_params,
            is_default_constructible: py_default_ok,
            flows,
            user_invariants,
            ilvm_source: String::new(),
        });
    }

    for fld in &mut fields {
        if let Some(v) = init_overrides.get(&fld.source_name) {
            fld.init_expr = v.clone();
        }
    }
    flows.truncate(MAX_FLOWS_PER_TYPE);

    Ok(ExtractedFsm {
        file: matrix.file.clone(),
        line: matrix.line,
        language: Language::Python,
        type_name: matrix.type_name.clone(),
        module_name: to_snake_module(&matrix.type_name),
        enums: empty_enums,
        fields,
        has_teardown,
        ctor_name: Some("__init__".to_string()),
        ctor_params: Vec::new(),
        is_default_constructible: true,
        flows,
        user_invariants: Vec::new(),
        ilvm_source: String::new(),
    })
}

fn extract_py_params(args: &py::Arguments, src: &str) -> Vec<ExtractedParam> {
    let mut out = Vec::new();
    let mut skipped_self = false;
    for arg in args.posonlyargs.iter().chain(args.args.iter()) {
        let name = arg.def.arg.as_str();
        if !skipped_self && matches!(name, "self" | "cls") {
            skipped_self = true;
            continue;
        }
        let ty = arg
            .def
            .annotation
            .as_ref()
            .and_then(|ann| {
                let r = ann.range();
                src.get(r.start().to_usize()..r.end().to_usize())
            })
            .map(|s| s.trim().to_string())
            .unwrap_or_else(|| "Any".to_string());
        out.push(ExtractedParam {
            name: name.to_string(),
            ty,
            has_default: arg.default.is_some(),
        });
    }
    for arg in &args.kwonlyargs {
        let ty = arg
            .def
            .annotation
            .as_ref()
            .and_then(|ann| {
                let r = ann.range();
                src.get(r.start().to_usize()..r.end().to_usize())
            })
            .map(|s| s.trim().to_string())
            .unwrap_or_else(|| "Any".to_string());
        out.push(ExtractedParam {
            name: arg.def.arg.to_string(),
            ty,
            has_default: arg.default.is_some(),
        });
    }
    out
}

fn collect_py_super_clears(
    cls: &py::StmtClassDef,
    py_imports: &BTreeMap<String, usize>,
    all_files: &[(&str, &str)],
    field_map: &BTreeMap<String, ExtractedField>,
) -> BTreeMap<String, Vec<AbsStmt>> {
    let mut out = BTreeMap::new();
    for base in &cls.bases {
        let PyExpr::Name(n) = base else { continue };
        let bname = n.id.as_str();
        let Some(&idx) = py_imports.get(bname) else {
            continue;
        };
        let Some(&(bpath, bsrc)) = all_files.get(idx) else {
            continue;
        };
        let Ok(py::Mod::Module(m)) = py_parse(bsrc, Mode::Module, bpath) else {
            continue;
        };
        for st in &m.body {
            let PyStmt::ClassDef(bc) = st else { continue };
            if bc.name.as_str() != bname {
                continue;
            }
            for item in &bc.body {
                let (mname, body) = match item {
                    PyStmt::FunctionDef(f) => (f.name.to_string(), &f.body),
                    PyStmt::AsyncFunctionDef(f) => (f.name.to_string(), &f.body),
                    _ => continue,
                };
                let mut binder = ExtCondBinder::new();
                let mut cp = 0usize;
                let mut stmts = Vec::new();
                let mut ctx = PyTryCtx::default();
                let empty_super = BTreeMap::new();
                let empty_props = BTreeMap::new();
                let empty_helpers = BTreeMap::new();
                let sup_env = PyLowerEnv {
                    src: bsrc,
                    field_map,
                    super_clears: &empty_super,
                    properties: &empty_props,
                    helpers: &empty_helpers,
                };
                lower_py_stmts(
                    body,
                    &sup_env,
                    Some(&mname),
                    &mut ctx,
                    &mut binder,
                    &mut cp,
                    &mut stmts,
                );
                let assigns: Vec<AbsStmt> = stmts
                    .into_iter()
                    .filter(|s| matches!(s, AbsStmt::Assign { .. }))
                    .collect();
                if !assigns.is_empty() {
                    out.insert(mname, assigns);
                }
            }
        }
    }
    out
}

#[derive(Default)]
struct PyTryCtx {
    /// `(catches_cancelled_error, handler_stmts)`
    except_stack: Vec<(bool, Vec<AbsStmt>)>,
    finally_stack: Vec<Vec<AbsStmt>>,
}

impl PyTryCtx {
    /// Normal Python `Exception` path: runs matching `except` handler + `finally`.
    fn error_cleanup(&self) -> Vec<AbsStmt> {
        let mut out = Vec::new();
        if let Some((_, h)) = self.except_stack.last() {
            out.extend(h.clone());
        }
        for f in self.finally_stack.iter().rev() {
            out.extend(f.clone());
        }
        out.push(AbsStmt::ReturnErr("raised".to_string()));
        out
    }

    /// Python 3.8+ `asyncio.CancelledError` (`BaseException`) path:
    /// BYPASSES `except Exception:` handlers that don't catch `BaseException`/`CancelledError`!
    fn cancel_cleanup(&self) -> Vec<AbsStmt> {
        let mut out = Vec::new();
        if let Some((catches_cancel, h)) = self.except_stack.last()
            && *catches_cancel
        {
            out.extend(h.clone());
        }
        for f in self.finally_stack.iter().rev() {
            out.extend(f.clone());
        }
        out.push(AbsStmt::ReturnErr("cancelled_error".to_string()));
        out
    }
}

fn extract_py_ctor_init(
    stmt: &PyStmt,
    field_map: &BTreeMap<String, ExtractedField>,
    out: &mut BTreeMap<String, String>,
) {
    match stmt {
        PyStmt::Assign(a) => {
            for t in &a.targets {
                if let Some(fname) = py_expr_self_attr(t)
                    && let Some(fld) = field_map.get(&fname)
                    && let Some(v) = py_rhs_for_field(&a.value, fld)
                {
                    out.insert(fname, v);
                }
            }
        }
        PyStmt::AnnAssign(a) => {
            if let Some(val) = &a.value
                && let Some(fname) = py_expr_self_attr(&a.target)
                && let Some(fld) = field_map.get(&fname)
                && let Some(v) = py_rhs_for_field(val, fld)
            {
                out.insert(fname, v);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
struct PyLowerEnv<'a, 'b> {
    src: &'a str,
    field_map: &'b BTreeMap<String, ExtractedField>,
    super_clears: &'b BTreeMap<String, Vec<AbsStmt>>,
    properties: &'b BTreeMap<String, &'a PyExpr>,
    helpers: &'b BTreeMap<String, Vec<AbsStmt>>,
}

fn py_has_property_decorator(decorators: &[PyExpr]) -> bool {
    decorators.iter().any(|d| match d {
        PyExpr::Name(n) => matches!(n.id.as_str(), "property" | "cached_property"),
        PyExpr::Attribute(a) => matches!(a.attr.as_str(), "property" | "cached_property"),
        _ => false,
    })
}

fn collect_py_called_self_methods(
    stmts: &[PyStmt],
    current_method: &str,
    out: &mut BTreeSet<String>,
) {
    fn walk_expr(expr: &PyExpr, current_method: &str, out: &mut BTreeSet<String>) {
        match expr {
            PyExpr::Call(call) => {
                if let Some(mname) = py_expr_self_attr(&call.func)
                    && mname != current_method
                {
                    out.insert(mname);
                }
                walk_expr(&call.func, current_method, out);
                for arg in &call.args {
                    walk_expr(arg, current_method, out);
                }
                for kw in &call.keywords {
                    walk_expr(&kw.value, current_method, out);
                }
            }
            PyExpr::Await(aw) => walk_expr(&aw.value, current_method, out),
            PyExpr::Attribute(a) => walk_expr(&a.value, current_method, out),
            PyExpr::UnaryOp(u) => walk_expr(&u.operand, current_method, out),
            PyExpr::BinOp(b) => {
                walk_expr(&b.left, current_method, out);
                walk_expr(&b.right, current_method, out);
            }
            PyExpr::BoolOp(bo) => {
                for v in &bo.values {
                    walk_expr(v, current_method, out);
                }
            }
            PyExpr::IfExp(ie) => {
                walk_expr(&ie.test, current_method, out);
                walk_expr(&ie.body, current_method, out);
                walk_expr(&ie.orelse, current_method, out);
            }
            _ => {}
        }
    }
    for st in stmts {
        match st {
            PyStmt::Expr(e) => walk_expr(&e.value, current_method, out),
            PyStmt::Assign(a) => walk_expr(&a.value, current_method, out),
            PyStmt::AnnAssign(a) => {
                if let Some(v) = &a.value {
                    walk_expr(v, current_method, out);
                }
            }
            PyStmt::Return(r) => {
                if let Some(v) = &r.value {
                    walk_expr(v, current_method, out);
                }
            }
            PyStmt::If(i) => {
                walk_expr(&i.test, current_method, out);
                collect_py_called_self_methods(&i.body, current_method, out);
                collect_py_called_self_methods(&i.orelse, current_method, out);
            }
            PyStmt::Try(t) => {
                collect_py_called_self_methods(&t.body, current_method, out);
                for h in &t.handlers {
                    let py::ExceptHandler::ExceptHandler(eh) = h;
                    collect_py_called_self_methods(&eh.body, current_method, out);
                }
                collect_py_called_self_methods(&t.orelse, current_method, out);
                collect_py_called_self_methods(&t.finalbody, current_method, out);
            }
            PyStmt::With(w) => {
                for it in &w.items {
                    walk_expr(&it.context_expr, current_method, out);
                }
                collect_py_called_self_methods(&w.body, current_method, out);
            }
            PyStmt::AsyncWith(w) => {
                for it in &w.items {
                    walk_expr(&it.context_expr, current_method, out);
                }
                collect_py_called_self_methods(&w.body, current_method, out);
            }
            PyStmt::For(f) => {
                collect_py_called_self_methods(&f.body, current_method, out);
                collect_py_called_self_methods(&f.orelse, current_method, out);
            }
            PyStmt::While(w) => {
                collect_py_called_self_methods(&w.body, current_method, out);
                collect_py_called_self_methods(&w.orelse, current_method, out);
            }
            _ => {}
        }
    }
}

/// Inline a pre-lowered private helper's abstract statements into a caller, remapping any
/// `ExternalParam` names through the caller's `ExtCondBinder` and stripping void `ReturnOk`
/// statements so the helper never returns early from the caller.
fn inline_helper_stmts(
    stmts: &[AbsStmt],
    binder: &mut ExtCondBinder,
    out: &mut Vec<AbsStmt>,
) {
    fn remap_cond(cond: &AbsCond, binder: &mut ExtCondBinder) -> Option<AbsCond> {
        match cond {
            AbsCond::ExternalParam { source_hint, .. } => binder.bind(source_hint.clone()),
            AbsCond::Not(inner) => Some(AbsCond::Not(Box::new(remap_cond(inner, binder)?))),
            AbsCond::And(l, r) => Some(AbsCond::And(
                Box::new(remap_cond(l, binder)?),
                Box::new(remap_cond(r, binder)?),
            )),
            AbsCond::Or(l, r) => Some(AbsCond::Or(
                Box::new(remap_cond(l, binder)?),
                Box::new(remap_cond(r, binder)?),
            )),
            other => Some(other.clone()),
        }
    }

    for st in stmts {
        match st {
            AbsStmt::Assign { .. } | AbsStmt::IoCheckpoint { .. } => {
                out.push(st.clone());
            }
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let mut tb = Vec::new();
                inline_helper_stmts(then_body, binder, &mut tb);
                let mut eb = Vec::new();
                inline_helper_stmts(else_body, binder, &mut eb);
                if tb.is_empty() && eb.is_empty() {
                    continue;
                }
                if let Some(rc) = remap_cond(cond, binder) {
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
            AbsStmt::ReturnOk | AbsStmt::ReturnErr(_) => {}
        }
    }
}

fn lower_py_stmts(
    stmts: &[PyStmt],
    env: &PyLowerEnv<'_, '_>,
    current_method: Option<&str>,
    ctx: &mut PyTryCtx,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    for stmt in stmts {
        match stmt {
            PyStmt::Assign(a) => {
                lower_py_expr(&a.value, env, current_method, ctx, binder, cp_count, out);
                for target in &a.targets {
                    if let Some(fname) = py_expr_self_attr(target)
                        && let Some(fld) = env.field_map.get(&fname)
                        && let Some(v) = py_rhs_for_field(&a.value, fld)
                    {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: v,
                        });
                    } else if let PyExpr::Subscript(sub) = target
                        && let Some(fname) = py_expr_self_attr(&sub.value)
                        && let Some(fld) = env.field_map.get(&fname)
                        && matches!(fld.domain, ExtractedFieldDomain::Occupancy)
                    {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "true".to_string(),
                        });
                    }
                }
            }
            PyStmt::AnnAssign(a) => {
                if let Some(val) = &a.value {
                    lower_py_expr(val, env, current_method, ctx, binder, cp_count, out);
                    if let Some(fname) = py_expr_self_attr(&a.target)
                        && let Some(fld) = env.field_map.get(&fname)
                        && let Some(v) = py_rhs_for_field(val, fld)
                    {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: v,
                        });
                    }
                }
            }
            PyStmt::Assert(sa) => {
                // Precondition runtime guard: `assert self._resp is not None` raises
                // AssertionError before executing the rest of the method!
                let mut tmp_binder = ExtCondBinder::new();
                if let Some(cond) = extract_py_cond_with_props(
                    &sa.test,
                    env.src,
                    env.field_map,
                    env.properties,
                    &mut tmp_binder,
                    0,
                ) && !cond_has_external_param(&cond)
                {
                    out.push(AbsStmt::If {
                        cond: AbsCond::Not(Box::new(cond)),
                        then_body: vec![AbsStmt::ReturnErr("assert_failed".to_string())],
                        else_body: Vec::new(),
                    });
                }
            }
            PyStmt::Expr(es) => {
                lower_py_expr(&es.value, env, current_method, ctx, binder, cp_count, out)
            }
            PyStmt::If(ifs) => {
                let cond = extract_py_cond_with_props(
                    &ifs.test,
                    env.src,
                    env.field_map,
                    env.properties,
                    binder,
                    0,
                );
                let mut then_body = Vec::new();
                lower_py_stmts(
                    &ifs.body,
                    env,
                    current_method,
                    ctx,
                    binder,
                    cp_count,
                    &mut then_body,
                );
                let mut else_body = Vec::new();
                lower_py_stmts(
                    &ifs.orelse,
                    env,
                    current_method,
                    ctx,
                    binder,
                    cp_count,
                    &mut else_body,
                );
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
            PyStmt::Try(t) => {
                let mut fin_stmts = Vec::new();
                if !t.finalbody.is_empty() {
                    let mut dummy_cp = *cp_count;
                    lower_py_stmts(
                        &t.finalbody,
                        env,
                        current_method,
                        ctx,
                        binder,
                        &mut dummy_cp,
                        &mut fin_stmts,
                    );
                }
                let mut catches_cancel = false;
                let mut except_stmts = Vec::new();
                for h in &t.handlers {
                    let py::ExceptHandler::ExceptHandler(eh) = h;
                    if py_handler_catches_cancelled(eh.type_.as_deref()) {
                        catches_cancel = true;
                    }
                    let mut dummy_cp = *cp_count;
                    lower_py_stmts(
                        &eh.body,
                        env,
                        current_method,
                        ctx,
                        binder,
                        &mut dummy_cp,
                        &mut except_stmts,
                    );
                }
                let pushed_fin = !fin_stmts.is_empty();
                let pushed_exc = !t.handlers.is_empty();
                if pushed_fin {
                    ctx.finally_stack.push(fin_stmts.clone());
                }
                if pushed_exc {
                    ctx.except_stack.push((catches_cancel, except_stmts));
                }
                lower_py_stmts(&t.body, env, current_method, ctx, binder, cp_count, out);
                if pushed_exc {
                    ctx.except_stack.pop();
                }
                if pushed_fin {
                    ctx.finally_stack.pop();
                    out.extend(fin_stmts);
                }
            }
            PyStmt::With(w) => {
                lower_py_stmts(&w.body, env, current_method, ctx, binder, cp_count, out);
            }
            PyStmt::AsyncWith(w) => {
                lower_py_stmts(&w.body, env, current_method, ctx, binder, cp_count, out);
            }
            PyStmt::Raise(_) => {
                let mut err_path = ctx.error_cleanup();
                out.append(&mut err_path);
            }
            PyStmt::Return(ret) => {
                if let Some(val) = &ret.value {
                    lower_py_expr(val, env, current_method, ctx, binder, cp_count, out);
                }
                for f in ctx.finally_stack.iter().rev() {
                    out.extend(f.clone());
                }
                out.push(AbsStmt::ReturnOk);
            }
            _ => {}
        }
    }
}

fn lower_py_expr(
    expr: &PyExpr,
    env: &PyLowerEnv<'_, '_>,
    current_method: Option<&str>,
    ctx: &mut PyTryCtx,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    match expr {
        PyExpr::Await(aw) => {
            lower_py_expr(&aw.value, env, current_method, ctx, binder, cp_count, out);
            if *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                *cp_count += 1;
                out.push(AbsStmt::IoCheckpoint {
                    line: byte_offset_to_line(env.src, aw.range.start().to_usize()),
                    reason: "await".to_string(),
                    on_error: ctx.error_cleanup(),
                    on_cancel: ctx.cancel_cleanup(),
                });
            }
        }
        PyExpr::Call(call) => {
            if let PyExpr::Attribute(attr) = &*call.func {
                let mname = attr.attr.as_str();
                // super().close()
                if let PyExpr::Call(inner_call) = &*attr.value
                    && let PyExpr::Name(n) = &*inner_call.func
                    && n.id.as_str() == "super"
                {
                    if let Some(stmts) = env.super_clears.get(mname) {
                        out.extend(stmts.clone());
                    }
                    return;
                }
                // Intra-class private helper inlining: `self._helper(...)`
                if let PyExpr::Name(n) = &*attr.value
                    && n.id.as_str() == "self"
                    && current_method != Some(mname)
                    && let Some(helper_stmts) = env.helpers.get(mname)
                {
                    inline_helper_stmts(helper_stmts, binder, out);
                    return;
                }
                if let Some(fname) = py_expr_self_attr(&attr.value)
                    && let Some(fld) = env.field_map.get(&fname)
                {
                    match (&fld.domain, mname) {
                        (
                            ExtractedFieldDomain::Occupancy,
                            "add" | "append" | "appendleft" | "extend" | "insert" | "put"
                            | "put_nowait" | "setdefault" | "update",
                        ) => {
                            out.push(AbsStmt::Assign {
                                ilvm_field: fld.ilvm_name.clone(),
                                expr: "true".to_string(),
                            });
                        }
                        (
                            ExtractedFieldDomain::Occupancy | ExtractedFieldDomain::Presence,
                            "clear" | "close" | "aclose" | "cancel" | "terminate" | "kill"
                            | "shutdown" | "dispose",
                        ) => {
                            out.push(AbsStmt::Assign {
                                ilvm_field: fld.ilvm_name.clone(),
                                expr: "false".to_string(),
                            });
                        }
                        _ => {}
                    }
                }
            }
            for arg in &call.args {
                lower_py_expr(arg, env, current_method, ctx, binder, cp_count, out);
            }
        }
        _ => {}
    }
}

fn py_handler_catches_cancelled(ty: Option<&PyExpr>) -> bool {
    let Some(t) = ty else {
        return true; // bare `except:` catches BaseException / CancelledError
    };
    match t {
        PyExpr::Name(n) => matches!(n.id.as_str(), "BaseException" | "CancelledError"),
        PyExpr::Attribute(a) => matches!(a.attr.as_str(), "BaseException" | "CancelledError"),
        PyExpr::Tuple(tup) => tup.elts.iter().any(|e| py_handler_catches_cancelled(Some(e))),
        _ => false,
    }
}

fn extract_py_cond(
    expr: &PyExpr,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    binder: &mut ExtCondBinder,
) -> Option<AbsCond> {
    let empty_props = BTreeMap::new();
    extract_py_cond_with_props(expr, src, field_map, &empty_props, binder, 0)
}

fn extract_py_cond_with_props(
    expr: &PyExpr,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    properties: &BTreeMap<String, &PyExpr>,
    binder: &mut ExtCondBinder,
    depth: usize,
) -> Option<AbsCond> {
    match expr {
        PyExpr::UnaryOp(u) if matches!(u.op, py::UnaryOp::Not) => {
            let inner =
                extract_py_cond_with_props(&u.operand, src, field_map, properties, binder, depth)?;
            Some(AbsCond::Not(Box::new(inner)))
        }
        PyExpr::BoolOp(bo) => {
            let mut iter = bo.values.iter();
            let mut acc =
                extract_py_cond_with_props(iter.next()?, src, field_map, properties, binder, depth)?;
            for next in iter {
                let rhs =
                    extract_py_cond_with_props(next, src, field_map, properties, binder, depth)?;
                acc = match bo.op {
                    py::BoolOp::And => AbsCond::And(Box::new(acc), Box::new(rhs)),
                    py::BoolOp::Or => AbsCond::Or(Box::new(acc), Box::new(rhs)),
                };
            }
            Some(acc)
        }
        PyExpr::Compare(cmp) if cmp.ops.len() == 1 && cmp.comparators.len() == 1 => {
            if let Some(fname) = py_expr_self_attr(&cmp.left)
                && let Some(fld) = field_map.get(&fname)
                && let Some(val) = py_rhs_for_field(&cmp.comparators[0], fld)
            {
                let b = val == "true";
                match cmp.ops[0] {
                    py::CmpOp::Is | py::CmpOp::Eq => {
                        return Some(AbsCond::FieldBool {
                            ilvm_field: fld.ilvm_name.clone(),
                            expected: b,
                        });
                    }
                    py::CmpOp::IsNot | py::CmpOp::NotEq => {
                        return Some(AbsCond::FieldBool {
                            ilvm_field: fld.ilvm_name.clone(),
                            expected: !b,
                        });
                    }
                    _ => {}
                }
            }
            let r = expr.range();
            let slice = src
                .get(r.start().to_usize()..r.end().to_usize())
                .unwrap_or("ext");
            binder.bind(slice.to_string())
        }
        _ => {
            if let Some(fname) = py_expr_self_attr(expr) {
                if let Some(fld) = field_map.get(&fname) {
                    return Some(AbsCond::FieldBool {
                        ilvm_field: fld.ilvm_name.clone(),
                        expected: true,
                    });
                }
                if depth < 2
                    && let Some(prop_expr) = properties.get(&fname)
                {
                    return extract_py_cond_with_props(
                        prop_expr,
                        src,
                        field_map,
                        properties,
                        binder,
                        depth + 1,
                    );
                }
            }
            let r = expr.range();
            let slice = src
                .get(r.start().to_usize()..r.end().to_usize())
                .unwrap_or("ext");
            binder.bind(slice.to_string())
        }
    }
}

fn py_expr_self_attr(expr: &PyExpr) -> Option<String> {
    if let PyExpr::Attribute(a) = expr
        && let PyExpr::Name(n) = &*a.value
        && n.id.as_str() == "self"
    {
        return Some(a.attr.to_string());
    }
    None
}

fn py_rhs_for_field(expr: &PyExpr, fld: &ExtractedField) -> Option<String> {
    match &fld.domain {
        ExtractedFieldDomain::Bool => match expr {
            PyExpr::Constant(c) => match &c.value {
                py::Constant::Bool(b) => Some(if *b { "true" } else { "false" }.to_string()),
                _ => None,
            },
            _ => None,
        },
        ExtractedFieldDomain::Presence => match expr {
            PyExpr::Constant(c) => match &c.value {
                py::Constant::None => Some("false".to_string()),
                py::Constant::Bool(b) => Some(if *b { "true" } else { "false" }.to_string()),
                _ => Some("true".to_string()),
            },
            _ => Some("true".to_string()),
        },
        ExtractedFieldDomain::Occupancy => match expr {
            PyExpr::Dict(d) if d.keys.is_empty() => Some("false".to_string()),
            PyExpr::List(l) if l.elts.is_empty() => Some("false".to_string()),
            PyExpr::Set(s) if s.elts.is_empty() => Some("false".to_string()),
            PyExpr::Constant(c) if matches!(c.value, py::Constant::None) => {
                Some("false".to_string())
            }
            PyExpr::Call(c) => {
                if let PyExpr::Name(n) = &*c.func
                    && matches!(n.id.as_str(), "dict" | "set" | "list" | "deque")
                    && c.args.is_empty()
                {
                    return Some("false".to_string());
                }
                None
            }
            _ => None,
        },
        ExtractedFieldDomain::Enum { .. } => None,
    }
}

// ---------------------------------------------------------------------------
// Normalization & Valid `.ilvm` Code Renderer
// ---------------------------------------------------------------------------

fn retain_used_ext_params(
    stmts: &[AbsStmt],
    params: Vec<(String, String)>,
) -> Vec<(String, String)> {
    let mut used = BTreeSet::new();
    collect_used_ext_params_stmts(stmts, &mut used);
    params
        .into_iter()
        .filter(|(name, _)| used.contains(name))
        .collect()
}

fn collect_used_ext_params_stmts(stmts: &[AbsStmt], out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_used_ext_params_cond(cond, out);
                collect_used_ext_params_stmts(then_body, out);
                collect_used_ext_params_stmts(else_body, out);
            }
            AbsStmt::IoCheckpoint {
                on_error,
                on_cancel,
                ..
            } => {
                collect_used_ext_params_stmts(on_error, out);
                collect_used_ext_params_stmts(on_cancel, out);
            }
            _ => {}
        }
    }
}

fn collect_used_ext_params_cond(cond: &AbsCond, out: &mut BTreeSet<String>) {
    match cond {
        AbsCond::ExternalParam { param_name, .. } => {
            out.insert(param_name.clone());
        }
        AbsCond::Not(inner) => collect_used_ext_params_cond(inner, out),
        AbsCond::And(l, r) | AbsCond::Or(l, r) => {
            collect_used_ext_params_cond(l, out);
            collect_used_ext_params_cond(r, out);
        }
        _ => {}
    }
}

fn classify_rust_field_kind(base_ty: &str) -> Option<&'static str> {
    match base_ty {
        "bool" => Some("bool"),
        "AtomicBool" => Some("atomic_bool"),
        "Option" => Some("option"),
        "JoinHandle" | "AbortHandle" | "Child" | "OwnedFd" | "RawFd" | "Waker" => Some("handle"),
        "OnceLock" | "OnceCell" => Some("once_lock"),
        "HashMap" | "BTreeMap" | "HashSet" | "BTreeSet" | "VecDeque" | "DashMap" | "IndexMap" => {
            Some("collection")
        }
        _ => None,
    }
}

fn cond_uses_state_field(cond: &AbsCond) -> bool {
    match cond {
        AbsCond::FieldBool { .. }
        | AbsCond::FieldEnumEq { .. }
        | AbsCond::FieldEnumNe { .. }
        | AbsCond::FieldCmp { .. } => true,
        AbsCond::Not(inner) => cond_uses_state_field(inner),
        AbsCond::And(l, r) | AbsCond::Or(l, r) => {
            cond_uses_state_field(l) || cond_uses_state_field(r)
        }
        AbsCond::ExternalParam { .. } => false,
    }
}

fn has_return_stmt(stmts: &[AbsStmt]) -> bool {
    stmts.iter().any(|s| match s {
        AbsStmt::ReturnOk | AbsStmt::ReturnErr(_) => true,
        AbsStmt::If {
            then_body,
            else_body,
            ..
        } => has_return_stmt(then_body) || has_return_stmt(else_body),
        _ => false,
    })
}

/// Keep an `if` branch when either arm mutates state/performs I/O, OR when it short-circuits
/// via `return` (trailing dead returns with no following statements are pruned later by
/// `prune_noop_stmts`).
fn branch_is_meaningful(_cond: &AbsCond, then_body: &[AbsStmt], else_body: &[AbsStmt]) -> bool {
    has_effect_or_assign(then_body)
        || has_effect_or_assign(else_body)
        || has_return_stmt(then_body)
        || has_return_stmt(else_body)
}

fn collect_referenced_fields_stmts(stmts: &[AbsStmt], out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            AbsStmt::Assign { ilvm_field, .. } => {
                out.insert(ilvm_field.clone());
            }
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_referenced_fields_cond(cond, out);
                collect_referenced_fields_stmts(then_body, out);
                collect_referenced_fields_stmts(else_body, out);
            }
            AbsStmt::IoCheckpoint {
                on_error,
                on_cancel,
                ..
            } => {
                collect_referenced_fields_stmts(on_error, out);
                collect_referenced_fields_stmts(on_cancel, out);
            }
            _ => {}
        }
    }
}

fn collect_referenced_fields_cond(cond: &AbsCond, out: &mut BTreeSet<String>) {
    match cond {
        AbsCond::FieldBool { ilvm_field, .. }
        | AbsCond::FieldEnumEq { ilvm_field, .. }
        | AbsCond::FieldEnumNe { ilvm_field, .. } => {
            out.insert(ilvm_field.clone());
        }
        AbsCond::FieldCmp { left, right, .. } => {
            out.insert(left.clone());
            out.insert(right.clone());
        }
        AbsCond::Not(inner) => collect_referenced_fields_cond(inner, out),
        AbsCond::And(l, r) | AbsCond::Or(l, r) => {
            collect_referenced_fields_cond(l, out);
            collect_referenced_fields_cond(r, out);
        }
        AbsCond::ExternalParam { .. } => {}
    }
}

/// Pure structural sink-teardown fallback (zero identifier wordlists):
/// a method is a teardown when it clears >= 1 resource field (`= false`) and never populates any resource (`= true`).
fn is_structural_teardown_body(stmts: &[AbsStmt], fields: &[ExtractedField]) -> bool {
    let res_names: BTreeSet<&str> = fields
        .iter()
        .filter(|f| f.is_resource)
        .map(|f| f.ilvm_name.as_str())
        .collect();
    if res_names.is_empty() {
        return false;
    }
    let mut clears_res = false;
    let mut pops_res = false;
    scan_res_polarity(stmts, &res_names, false, &mut clears_res, &mut pops_res);
    clears_res && !pops_res
}

fn scan_res_polarity(
    stmts: &[AbsStmt],
    res_names: &BTreeSet<&str>,
    under_external_guard: bool,
    clears_res: &mut bool,
    pops_res: &mut bool,
) {
    for s in stmts {
        match s {
            AbsStmt::Assign { ilvm_field, expr } if res_names.contains(ilvm_field.as_str()) => {
                if expr == "false" && !under_external_guard {
                    *clears_res = true;
                } else if expr == "true" {
                    *pops_res = true;
                }
            }
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let next_ext = under_external_guard || cond_has_external_param(cond);
                scan_res_polarity(then_body, res_names, next_ext, clears_res, pops_res);
                scan_res_polarity(else_body, res_names, next_ext, clears_res, pops_res);
            }
            _ => {}
        }
    }
}

fn has_effect_or_assign(stmts: &[AbsStmt]) -> bool {
    stmts.iter().any(|s| match s {
        AbsStmt::Assign { .. } | AbsStmt::IoCheckpoint { .. } => true,
        AbsStmt::If {
            then_body,
            else_body,
            ..
        } => has_effect_or_assign(then_body) || has_effect_or_assign(else_body),
        AbsStmt::ReturnOk | AbsStmt::ReturnErr(_) => false,
    })
}

fn contains_checkpoint(stmts: &[AbsStmt]) -> bool {
    stmts.iter().any(|s| match s {
        AbsStmt::IoCheckpoint { .. } => true,
        AbsStmt::If {
            then_body,
            else_body,
            ..
        } => contains_checkpoint(then_body) || contains_checkpoint(else_body),
        _ => false,
    })
}

fn prune_noop_stmts(stmts: Vec<AbsStmt>) -> Vec<AbsStmt> {
    let mut out = Vec::new();
    for s in stmts {
        match s {
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let t = prune_noop_stmts(then_body);
                let e = prune_noop_stmts(else_body);
                if t.is_empty() && e.is_empty() {
                    continue;
                }
                out.push(AbsStmt::If {
                    cond,
                    then_body: t,
                    else_body: e,
                });
            }
            AbsStmt::IoCheckpoint {
                line,
                reason,
                on_error,
                on_cancel,
            } => {
                out.push(AbsStmt::IoCheckpoint {
                    line,
                    reason,
                    on_error: prune_noop_stmts(on_error),
                    on_cancel: prune_noop_stmts(on_cancel),
                });
            }
            AbsStmt::ReturnOk | AbsStmt::ReturnErr(_) => {
                out.push(s);
                break; // statements after unconditional return are dead
            }
            other => out.push(other),
        }
    }
    // Prune trailing pure-return external-cond branches that guard zero subsequent statements.
    while let Some(AbsStmt::If {
        cond,
        then_body,
        else_body,
    }) = out.last()
    {
        if !cond_uses_state_field(cond)
            && !has_effect_or_assign(then_body)
            && !has_effect_or_assign(else_body)
        {
            out.pop();
        } else {
            break;
        }
    }
    out
}

/// Ensure every `If` branch containing an `IoCheckpoint` does NOT leave a subsequent `IoCheckpoint`
/// in the trailing sibling slice (preventing `lower_seq` from lowering the same tail label twice).
fn linearize_branch_checkpoints(stmts: &[AbsStmt]) -> Vec<AbsStmt> {
    let mut out = Vec::new();
    for (i, s) in stmts.iter().enumerate() {
        match s {
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let tail = &stmts[i + 1..];
                if (contains_checkpoint(then_body) || contains_checkpoint(else_body))
                    && contains_checkpoint(tail)
                {
                    // Inline tail into both non-returning branches so each branch gets unique labels on render
                    let mut tb = then_body.clone();
                    if !ends_with_abs_return(&tb) {
                        tb.extend_from_slice(tail);
                    }
                    let mut eb = else_body.clone();
                    if !ends_with_abs_return(&eb) {
                        eb.extend_from_slice(tail);
                    }
                    out.push(AbsStmt::If {
                        cond: cond.clone(),
                        then_body: linearize_branch_checkpoints(&tb),
                        else_body: linearize_branch_checkpoints(&eb),
                    });
                    return out;
                }
                out.push(AbsStmt::If {
                    cond: cond.clone(),
                    then_body: linearize_branch_checkpoints(then_body),
                    else_body: linearize_branch_checkpoints(else_body),
                });
            }
            other => out.push(other.clone()),
        }
    }
    out
}

fn ends_with_abs_return(stmts: &[AbsStmt]) -> bool {
    matches!(stmts.last(), Some(AbsStmt::ReturnOk | AbsStmt::ReturnErr(_)))
}

/// Find fields that are acquired (`= true`) before an `IoCheckpoint` and ALWAYS released (`= false`)
/// on the normal `Ok` completion path of every flow that touches them (paired acquire-release).
/// Leaving such a field `true` at `Idle` indicates an error/cancel state tear.
fn find_paired_transient_fields(fsm: &ExtractedFsm) -> Vec<String> {
    let mut paired = Vec::new();
    for fld in &fsm.fields {
        if !matches!(
            fld.domain,
            ExtractedFieldDomain::Bool
                | ExtractedFieldDomain::Presence
                | ExtractedFieldDomain::Occupancy
        ) || fld.init_expr != "false"
        {
            continue;
        }
        let mut saw_paired_around_io = false;
        let mut any_ok_leaves_true = false;
        for flow in &fsm.flows {
            let mut last_val_on_ok: Option<&str> = None;
            let mut set_before_io = false;
            let mut cleared_after_io = false;
            let mut seen_io = false;
            scan_ok_path_field_lifecycle(
                &flow.body,
                &fld.ilvm_name,
                &mut seen_io,
                &mut set_before_io,
                &mut cleared_after_io,
                &mut last_val_on_ok,
            );
            if set_before_io && cleared_after_io {
                saw_paired_around_io = true;
            }
            if last_val_on_ok == Some("true") {
                any_ok_leaves_true = true;
            }
        }
        if saw_paired_around_io && !any_ok_leaves_true {
            paired.push(fld.ilvm_name.clone());
        }
    }
    paired
}

fn scan_ok_path_field_lifecycle<'a>(
    stmts: &'a [AbsStmt],
    field: &str,
    seen_io: &mut bool,
    set_before_io: &mut bool,
    cleared_after_io: &mut bool,
    last_val: &mut Option<&'a str>,
) {
    for s in stmts {
        match s {
            AbsStmt::Assign { ilvm_field, expr } if ilvm_field == field => {
                if !*seen_io && expr == "true" {
                    *set_before_io = true;
                }
                if *seen_io && expr == "false" {
                    *cleared_after_io = true;
                }
                *last_val = Some(expr.as_str());
            }
            AbsStmt::IoCheckpoint { .. } => {
                *seen_io = true;
            }
            AbsStmt::If {
                then_body,
                else_body,
                ..
            } => {
                scan_ok_path_field_lifecycle(
                    then_body,
                    field,
                    seen_io,
                    set_before_io,
                    cleared_after_io,
                    last_val,
                );
                scan_ok_path_field_lifecycle(
                    else_body,
                    field,
                    seen_io,
                    set_before_io,
                    cleared_after_io,
                    last_val,
                );
            }
            _ => {}
        }
    }
}

fn render_extracted_ilvm(fsm: &ExtractedFsm) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "// Auto-extracted by `ilvm fsm-extract` from {}:{} ({}, {})",
        fsm.file,
        fsm.line,
        fsm.type_name,
        fsm.language.as_str()
    );
    let _ = writeln!(
        out,
        "// Control-plane abstraction of pure & impure code (zero TLA+/JVM required)."
    );
    let _ = writeln!(out, "module {} version 1\n", fsm.module_name);

    // 1. Enums
    for (ename, variants) in &fsm.enums {
        let _ = writeln!(out, "type {ename} = enum {{ {} }}", variants.join(", "));
    }
    if !fsm.enums.is_empty() {
        out.push('\n');
    }

    // 2. State schema
    let state_ident = sanitize_pascal_ident(&fsm.type_name, "S");
    let _ = writeln!(out, "state {state_ident} {{");
    for fld in &fsm.fields {
        let ty = match &fld.domain {
            ExtractedFieldDomain::Bool
            | ExtractedFieldDomain::Presence
            | ExtractedFieldDomain::Occupancy => "bool",
            ExtractedFieldDomain::Enum { enum_name, .. } => enum_name.as_str(),
        };
        let _ = writeln!(
            out,
            "  {}: {} = {}, // src: {}",
            fld.ilvm_name, ty, fld.init_expr, fld.source_name
        );
    }
    let has_rust_drop =
        fsm.language == Language::Rust && fsm.flows.iter().any(|f| f.is_drop);
    if fsm.has_teardown {
        let _ = writeln!(out, "  ghost torn_down: bool = false,");
    }
    if has_rust_drop {
        let _ = writeln!(out, "  ghost dropped: bool = false,");
    }
    let _ = writeln!(out, "}}\n");

    // 3. Effects
    let any_io = fsm.flows.iter().any(|f| contains_checkpoint(&f.body));
    let _ = writeln!(out, "effects {{");
    if any_io {
        let _ = writeln!(out, "  mutating io_step() -> ();");
    }
    let _ = writeln!(out, "}}\n");

    // 4. Auto-synthesized Safety Invariants
    if fsm.has_teardown {
        let res_fields: Vec<&ExtractedField> = fsm.fields.iter().filter(|f| f.is_resource).collect();
        if !res_fields.is_empty() {
            let checks: Vec<String> = res_fields
                .iter()
                .map(|f| format!("!{}", f.ilvm_name))
                .collect();
            let _ = writeln!(
                out,
                "invariant INV_TEARDOWN_CLEAN \"Teardown must release all tracked handles and collections\" {{"
            );
            let _ = writeln!(out, "  torn_down => ({})", checks.join(" && "));
            let _ = writeln!(out, "}}\n");
        }
    }

    for paired_field in find_paired_transient_fields(fsm) {
        let inv_id = format!(
            "INV_CANCEL_SAFE_{}",
            paired_field.to_ascii_uppercase()
        );
        let _ = writeln!(
            out,
            "invariant {inv_id} \"In-flight transient state `{paired_field}` must not remain torn after error/cancel\" {{"
        );
        let _ = writeln!(out, "  !{paired_field}");
        let _ = writeln!(out, "}}\n");
    }

    // 4b. User-declared (`@ilvm-invariant` / `--invariant`) and sound mined (`assert!` / `debug_assert!`) invariants
    for inv in &fsm.user_invariants {
        let desc = escape_ilvm_str(&inv.description);
        let _ = writeln!(out, "invariant {} \"{desc}\" {{", inv.id);
        let _ = writeln!(out, "  {}", inv.expr);
        let _ = writeln!(out, "}}\n");
    }

    // 5. Flows
    let mut cp_counter = 0usize;
    for flow in &fsm.flows {
        let params_str: Vec<String> = flow
            .ext_params
            .iter()
            .map(|(p, _)| format!("{p}: bool"))
            .collect();
        let _ = writeln!(
            out,
            "// src: {}() at line {}{}",
            flow.source_name,
            flow.line,
            if flow.is_async { " [async]" } else { "" }
        );
        let req_clause = if has_rust_drop {
            " requires !dropped"
        } else {
            ""
        };
        let _ = writeln!(
            out,
            "flow {}({}){req_clause} {{",
            flow.ilvm_name,
            params_str.join(", ")
        );
        let normalized = linearize_branch_checkpoints(&flow.body);
        let mut mutated_so_far = false;
        // Guarded idempotent teardown (`if !closed { ... }` / `if self._cm is not None: ...`
        // with empty `else`): mark `torn_down = true;` on the active teardown branch rather than
        // unconditionally on the skipped no-op branch.
        let guarded_idempotent_teardown = flow.is_teardown
            && !(has_rust_drop && flow.is_drop)
            && matches!(
                normalized.as_slice(),
                [AbsStmt::If { else_body, .. }] if else_body.is_empty()
            );
        if guarded_idempotent_teardown
            && let [AbsStmt::If { cond, then_body, .. }] = normalized.as_slice()
        {
            let _ = writeln!(out, "  if {} {{", render_cond(cond));
            let mut m_then = false;
            render_stmts(
                then_body,
                4,
                true,
                false,
                &mut m_then,
                &mut cp_counter,
                &mut out,
            );
            if !ends_with_abs_return(then_body) {
                let _ = writeln!(out, "    torn_down = true;");
            }
            let _ = writeln!(out, "  }}");
        } else {
            render_stmts(
                &normalized,
                2,
                flow.is_teardown,
                has_rust_drop && flow.is_drop,
                &mut mutated_so_far,
                &mut cp_counter,
                &mut out,
            );
            if flow.is_teardown && !ends_with_abs_return(&normalized) {
                let _ = writeln!(out, "  torn_down = true;");
            }
            if has_rust_drop && flow.is_drop && !ends_with_abs_return(&normalized) {
                let _ = writeln!(out, "  dropped = true;");
            }
        }
        let _ = writeln!(out, "}}\n");
    }

    out
}

fn render_stmts(
    stmts: &[AbsStmt],
    indent: usize,
    is_teardown: bool,
    is_rust_drop: bool,
    mutated_so_far: &mut bool,
    cp_counter: &mut usize,
    out: &mut String,
) {
    let pad = " ".repeat(indent);
    for s in stmts {
        match s {
            AbsStmt::Assign { ilvm_field, expr } => {
                *mutated_so_far = true;
                let _ = writeln!(out, "{pad}{ilvm_field} = {expr};");
            }
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let _ = writeln!(out, "{pad}if {} {{", render_cond(cond));
                let mut m_then = *mutated_so_far;
                render_stmts(
                    then_body,
                    indent + 2,
                    is_teardown,
                    is_rust_drop,
                    &mut m_then,
                    cp_counter,
                    out,
                );
                if else_body.is_empty() {
                    let _ = writeln!(out, "{pad}}}");
                    *mutated_so_far |= m_then;
                } else {
                    let _ = writeln!(out, "{pad}}} else {{");
                    let mut m_else = *mutated_so_far;
                    render_stmts(
                        else_body,
                        indent + 2,
                        is_teardown,
                        is_rust_drop,
                        &mut m_else,
                        cp_counter,
                        out,
                    );
                    let _ = writeln!(out, "{pad}}}");
                    *mutated_so_far |= m_then || m_else;
                }
            }
            AbsStmt::IoCheckpoint {
                line,
                reason,
                on_error,
                on_cancel,
            } => {
                *cp_counter += 1;
                let lbl = format!("io_{}_L{}", *cp_counter, line);
                let _ = writeln!(out, "{pad}// {reason} @ line {line}");
                let _ = writeln!(out, "{pad}@{lbl}");
                let _ = writeln!(out, "{pad}perform io_step() on {{");
                let _ = write!(out, "{pad}  Rejected  => {{ ");
                render_inline_arm(on_error, "io_err", out);
                let _ = writeln!(out, " }}");
                let _ = write!(out, "{pad}  Ambiguous => {{ ");
                render_inline_arm(on_cancel, "io_cancel", out);
                let _ = writeln!(out, " }}");
                let _ = writeln!(out, "{pad}}};");
            }
            AbsStmt::ReturnOk => {
                if is_teardown && *mutated_so_far {
                    let _ = writeln!(out, "{pad}torn_down = true;");
                }
                if is_rust_drop {
                    let _ = writeln!(out, "{pad}dropped = true;");
                }
                let _ = writeln!(out, "{pad}return Ok(());");
            }
            AbsStmt::ReturnErr(msg) => {
                if is_teardown && *mutated_so_far {
                    let _ = writeln!(out, "{pad}torn_down = true;");
                }
                if is_rust_drop {
                    let _ = writeln!(out, "{pad}dropped = true;");
                }
                let _ = writeln!(out, "{pad}return Err(\"{msg}\");");
            }
        }
    }
}

fn render_inline_arm(stmts: &[AbsStmt], fallback_err: &str, out: &mut String) {
    let mut has_ret = false;
    for s in stmts {
        match s {
            AbsStmt::Assign { ilvm_field, expr } => {
                let _ = write!(out, "{ilvm_field} = {expr}; ");
            }
            AbsStmt::ReturnOk => {
                let _ = write!(out, "return Ok(()); ");
                has_ret = true;
                break;
            }
            AbsStmt::ReturnErr(msg) => {
                let _ = write!(out, "return Err(\"{msg}\"); ");
                has_ret = true;
                break;
            }
            _ => {}
        }
    }
    if !has_ret {
        let _ = write!(out, "return Err(\"{fallback_err}\");");
    }
}

fn render_cond(cond: &AbsCond) -> String {
    match cond {
        AbsCond::FieldBool {
            ilvm_field,
            expected,
        } => {
            if *expected {
                ilvm_field.clone()
            } else {
                format!("!{ilvm_field}")
            }
        }
        AbsCond::FieldEnumEq {
            ilvm_field,
            variant,
        } => format!("{ilvm_field} == {variant}"),
        AbsCond::FieldEnumNe {
            ilvm_field,
            variant,
        } => format!("{ilvm_field} != {variant}"),
        AbsCond::FieldCmp { left, right, eq } => {
            if *eq {
                format!("{left} == {right}")
            } else {
                format!("{left} != {right}")
            }
        }
        AbsCond::Not(inner) => format!("!({})", render_cond(inner)),
        AbsCond::And(l, r) => format!("({} && {})", render_cond(l), render_cond(r)),
        AbsCond::Or(l, r) => format!("({} || {})", render_cond(l), render_cond(r)),
        AbsCond::ExternalParam { param_name, .. } => param_name.clone(),
    }
}

fn byte_offset_to_line(src: &str, offset: usize) -> usize {
    let clamped = offset.min(src.len());
    src[..clamped].bytes().filter(|&b| b == b'\n').count() + 1
}

// ---------------------------------------------------------------------------
// Lightweight Target Invariants: `@ilvm-invariant`, `--invariant`, and sound
// relational `assert!` / `debug_assert!` / `assert` invariant extraction
// ---------------------------------------------------------------------------

fn escape_ilvm_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' | '\r' => out.push(' '),
            other => out.push(other),
        }
    }
    out
}

fn collect_ident_tokens(expr: &str, out: &mut BTreeSet<String>) {
    let bytes = expr.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.insert(expr[start..i].to_string());
        } else {
            i += 1;
        }
    }
}

fn is_valid_inv_id(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// Parse an invariant specification (`[INV_ID ["desc"]]: <expr>` or bare `<expr>`)
/// and resolve source/ILVM field identifiers against `fields` + `enums`.
#[allow(clippy::too_many_arguments)]
fn parse_and_resolve_user_invariant(
    raw: &str,
    default_prefix: &str,
    seq: &mut usize,
    origin: InvariantOrigin,
    line: Option<usize>,
    fields: &[ExtractedField],
    enums: &BTreeMap<String, Vec<String>>,
    has_teardown: bool,
    has_rust_drop: bool,
    existing_ids: &mut BTreeSet<String>,
) -> Result<ExtractedInvariant, String> {
    let trimmed = raw.trim().trim_end_matches(';').trim();
    if trimmed.is_empty() {
        return Err("empty invariant expression".to_string());
    }

    let mut custom_id: Option<String> = None;
    let mut custom_desc: Option<String> = None;
    let mut expr_part = trimmed;

    // Strip optional leading `:` (`@ilvm-invariant: closed => !timer`)
    if let Some(rest) = expr_part.strip_prefix(':') {
        expr_part = rest.trim();
    } else if let Some(colon_pos) = find_header_colon(expr_part) {
        let header = expr_part[..colon_pos].trim();
        let rest = expr_part[colon_pos + 1..].trim();
        if !rest.is_empty() {
            if let Some(q1) = header.find('"') {
                let id_part = header[..q1].trim();
                let desc_part = header[q1 + 1..].trim();
                if let Some(desc) = desc_part.strip_suffix('"') {
                    if is_valid_inv_id(id_part) {
                        custom_id = Some(id_part.to_string());
                    }
                    custom_desc = Some(desc.to_string());
                    expr_part = rest;
                }
            } else if is_valid_inv_id(header) {
                custom_id = Some(header.to_string());
                expr_part = rest;
            }
        }
    }

    let normalized = normalize_and_validate_invariant_expr(
        expr_part,
        fields,
        enums,
        has_teardown,
        has_rust_drop,
    )?;

    let mut id = custom_id.unwrap_or_else(|| {
        let id = format!("{default_prefix}_{}", *seq);
        *seq += 1;
        id
    });
    let base_id = id.clone();
    let mut suffix = 2usize;
    while !existing_ids.insert(id.clone()) {
        id = format!("{base_id}_{suffix}");
        suffix += 1;
    }

    let description = custom_desc.unwrap_or_else(|| match (origin, line) {
        (InvariantOrigin::Annotation, Some(ln)) => {
            format!("User @ilvm-invariant (line {ln}): {expr_part}")
        }
        (InvariantOrigin::Annotation, None) => format!("User @ilvm-invariant: {expr_part}"),
        (InvariantOrigin::CodeAssertion, Some(ln)) => {
            format!("Auto-extracted assertion invariant (line {ln})")
        }
        (InvariantOrigin::CodeAssertion, None) => {
            "Auto-extracted assertion invariant".to_string()
        }
        (InvariantOrigin::CliFlag, _) => format!("CLI --invariant: {expr_part}"),
    });

    Ok(ExtractedInvariant {
        id,
        description,
        expr: normalized,
        origin,
        line,
    })
}

/// Find a header `:` separator (`ID:` or `ID "desc":`) without matching Rust `::` paths.
fn find_header_colon(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut in_quote = false;
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            in_quote = !in_quote;
        } else if !in_quote && bytes[i] == b':' {
            let prev_colon = i > 0 && bytes[i - 1] == b':';
            let next_colon = i + 1 < bytes.len() && bytes[i + 1] == b':';
            if !prev_colon && !next_colon {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

fn lookup_field_by_name<'a>(
    name: &str,
    fields: &'a [ExtractedField],
) -> Option<&'a ExtractedField> {
    let clean = name.trim_start_matches(['_', '#']);
    fields
        .iter()
        .find(|f| f.ilvm_name == name)
        .or_else(|| fields.iter().find(|f| f.source_name == name))
        .or_else(|| {
            fields
                .iter()
                .find(|f| f.source_name.trim_start_matches(['_', '#']) == clean)
        })
        .or_else(|| {
            let low = clean.to_ascii_lowercase();
            fields.iter().find(|f| {
                f.source_name
                    .trim_start_matches(['_', '#'])
                    .to_ascii_lowercase()
                    == low
            })
        })
}

fn normalize_and_validate_invariant_expr(
    raw: &str,
    fields: &[ExtractedField],
    enums: &BTreeMap<String, Vec<String>>,
    has_teardown: bool,
    has_rust_drop: bool,
) -> Result<String, String> {
    if raw.trim().is_empty() {
        return Err("empty invariant expression".to_string());
    }

    // Build known enum variant set
    let mut known_variants: BTreeMap<String, String> = BTreeMap::new();
    for vars in enums.values() {
        for v in vars {
            known_variants.insert(v.clone(), v.clone());
            known_variants.insert(v.to_ascii_lowercase(), v.clone());
        }
    }

    // Tokenize expression cleanly
    #[derive(Debug, Clone, PartialEq, Eq)]
    enum Tok {
        Ident(String),
        Op(String),
        Punct(char),
        Number(String),
    }

    let mut toks: Vec<Tok> = Vec::new();
    let chars: Vec<char> = raw.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c.is_ascii_alphabetic() || c == '_' || c == '#' {
            let start = i;
            i += 1;
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            toks.push(Tok::Ident(chars[start..i].iter().collect()));
            continue;
        }
        if c.is_ascii_digit() {
            let start = i;
            i += 1;
            while i < chars.len() && chars[i].is_ascii_digit() {
                i += 1;
            }
            toks.push(Tok::Number(chars[start..i].iter().collect()));
            continue;
        }
        // Multi-char operators
        let rem: String = chars[i..chars.len().min(i + 3)].iter().collect();
        if rem.starts_with("===") {
            toks.push(Tok::Op("==".to_string()));
            i += 3;
            continue;
        }
        if rem.starts_with("!==") {
            toks.push(Tok::Op("!=".to_string()));
            i += 3;
            continue;
        }
        let two: String = chars[i..chars.len().min(i + 2)].iter().collect();
        if matches!(
            two.as_str(),
            "=>" | "->" | "&&" | "||" | "==" | "!=" | "<=" | ">=" | "::"
        ) {
            let mapped = if two == "->" { "=>".to_string() } else { two };
            toks.push(Tok::Op(mapped));
            i += 2;
            continue;
        }
        if matches!(c, '!' | '(' | ')' | '.' | '<' | '>' | '+' | '-' | ',') {
            toks.push(Tok::Punct(c));
            i += 1;
            continue;
        }
        return Err(format!("unexpected character `{c}` in invariant `{raw}`"));
    }

    // Rewrite cross-language idioms (`self.x`, `this.x`, `.is_none()`, `Enum::Var`, `is None`, `and`/`or`/`not`)
    let mut out_parts: Vec<String> = Vec::new();
    let mut idx = 0;
    while idx < toks.len() {
        // Skip `self.` or `this.`
        if matches!(&toks[idx], Tok::Ident(w) if w == "self" || w == "this")
            && matches!(toks.get(idx + 1), Some(Tok::Punct('.')))
        {
            idx += 2;
            continue;
        }

        // `Enum::Variant` or `Enum.Variant`
        if let Tok::Ident(lhs) = &toks[idx]
            && (matches!(toks.get(idx + 1), Some(Tok::Op(op)) if op == "::")
                || (matches!(toks.get(idx + 1), Some(Tok::Punct('.')))
                    && enums.contains_key(lhs)))
            && let Some(Tok::Ident(var)) = toks.get(idx + 2)
        {
            let resolved = known_variants
                .get(var)
                .or_else(|| known_variants.get(&var.to_ascii_lowercase()))
                .cloned()
                .ok_or_else(|| format!("unknown enum variant `{lhs}::{var}`"))?;
            out_parts.push(resolved);
            idx += 3;
            continue;
        }

        // `<field>.is_none()` / `<field>.is_some()` / `<field>.is_empty()`
        if let Tok::Ident(fname) = &toks[idx]
            && matches!(toks.get(idx + 1), Some(Tok::Punct('.')))
            && let Some(Tok::Ident(m)) = toks.get(idx + 2)
            && matches!(m.as_str(), "is_none" | "is_some" | "is_empty")
        {
            let fld = lookup_field_by_name(fname, fields).ok_or_else(|| {
                format!(
                    "unknown field `{fname}` in `.{m}()` (available fields: {})",
                    format_available_fields(fields, has_teardown, has_rust_drop)
                )
            })?;
            let expr_s = match m.as_str() {
                "is_none" | "is_empty" => format!("!{}", fld.ilvm_name),
                _ => fld.ilvm_name.clone(),
            };
            out_parts.push(expr_s);
            idx += 3;
            if matches!(toks.get(idx), Some(Tok::Punct('(')))
                && matches!(toks.get(idx + 1), Some(Tok::Punct(')')))
            {
                idx += 2;
            }
            continue;
        }

        // `<field> is not None` / `<field> is None` / `<field> == None|null|undefined` / `!= None|null|undefined`
        if let Tok::Ident(fname) = &toks[idx] {
            if matches!(toks.get(idx + 1), Some(Tok::Ident(w)) if w == "is")
                && matches!(toks.get(idx + 2), Some(Tok::Ident(w)) if w == "not")
                && matches!(toks.get(idx + 3), Some(Tok::Ident(w)) if w == "None")
                && let Some(fld) = lookup_field_by_name(fname, fields)
            {
                out_parts.push(fld.ilvm_name.clone());
                idx += 4;
                continue;
            }
            if matches!(toks.get(idx + 1), Some(Tok::Ident(w)) if w == "is")
                && matches!(toks.get(idx + 2), Some(Tok::Ident(w)) if w == "None")
                && let Some(fld) = lookup_field_by_name(fname, fields)
            {
                out_parts.push(format!("!{}", fld.ilvm_name));
                idx += 3;
                continue;
            }
            if let Some(Tok::Op(op)) = toks.get(idx + 1)
                && (op == "==" || op == "!=")
                && matches!(toks.get(idx + 2), Some(Tok::Ident(w)) if matches!(w.as_str(), "None" | "null" | "undefined"))
                && let Some(fld) = lookup_field_by_name(fname, fields)
            {
                if op == "==" {
                    out_parts.push(format!("!{}", fld.ilvm_name));
                } else {
                    out_parts.push(fld.ilvm_name.clone());
                }
                idx += 3;
                continue;
            }
        }

        match &toks[idx] {
            Tok::Ident(w) => match w.as_str() {
                "not" => out_parts.push("!".to_string()),
                "and" => out_parts.push("&&".to_string()),
                "or" => out_parts.push("||".to_string()),
                "True" | "true" => out_parts.push("true".to_string()),
                "False" | "false" => out_parts.push("false".to_string()),
                "torn_down" if has_teardown => out_parts.push("torn_down".to_string()),
                "dropped" if has_rust_drop => out_parts.push("dropped".to_string()),
                _ => {
                    if let Some(fld) = lookup_field_by_name(w, fields) {
                        out_parts.push(fld.ilvm_name.clone());
                    } else if let Some(var) = known_variants.get(w) {
                        out_parts.push(var.clone());
                    } else {
                        return Err(format!(
                            "unknown identifier `{w}` in invariant `{raw}` (available fields: {})",
                            format_available_fields(fields, has_teardown, has_rust_drop)
                        ));
                    }
                }
            },
            Tok::Op(op) => out_parts.push(op.clone()),
            Tok::Punct(ch) => out_parts.push(ch.to_string()),
            Tok::Number(n) => out_parts.push(n.clone()),
        }
        idx += 1;
    }

    let joined = out_parts.join(" ");
    if joined.trim().is_empty() {
        return Err("empty normalized invariant expression".to_string());
    }
    Ok(joined)
}

fn format_available_fields(
    fields: &[ExtractedField],
    has_teardown: bool,
    has_rust_drop: bool,
) -> String {
    let mut names: Vec<String> = fields
        .iter()
        .map(|f| {
            if f.ilvm_name == f.source_name {
                f.ilvm_name.clone()
            } else {
                format!("{} (src: {})", f.ilvm_name, f.source_name)
            }
        })
        .collect();
    if has_teardown {
        names.push("torn_down".to_string());
    }
    if has_rust_drop {
        names.push("dropped".to_string());
    }
    names.join(", ")
}

/// Extract `@ilvm-invariant` comment directives attached to a type definition's leading
/// comment/decorator block or inside the type/impl spans.
#[allow(clippy::too_many_arguments)]
fn collect_annotation_invariants(
    src: &str,
    line_ranges: &[(usize, usize)],
    fields: &[ExtractedField],
    enums: &BTreeMap<String, Vec<String>>,
    has_teardown: bool,
    has_rust_drop: bool,
    seq: &mut usize,
    used_ids: &mut BTreeSet<String>,
    seen_exprs: &mut BTreeSet<String>,
    out: &mut Vec<ExtractedInvariant>,
) -> Result<(), String> {
    let lines: Vec<&str> = src.lines().collect();
    if lines.is_empty() || line_ranges.is_empty() {
        return Ok(());
    }

    let mut scan_lines: BTreeSet<usize> = BTreeSet::new();
    for &(start, end) in line_ranges {
        let s = start.max(1).min(lines.len());
        let e = end.max(s).min(lines.len());
        for ln in s..=e {
            scan_lines.insert(ln);
        }
        // Walk backwards across contiguous leading comments, attributes, or decorators.
        let mut prev = s.saturating_sub(1);
        while prev >= 1 {
            let t = lines[prev - 1].trim();
            let is_leading_meta = t.starts_with("//")
                || t.starts_with("/*")
                || t.starts_with('*')
                || t.ends_with("*/")
                || t.starts_with('#')
                || t.starts_with('@');
            if is_leading_meta {
                scan_lines.insert(prev);
                prev = prev.saturating_sub(1);
            } else {
                break;
            }
        }
    }

    for ln in scan_lines {
        let line_text = lines[ln - 1];
        let Some(directive_body) = extract_comment_directive(line_text, "@ilvm-invariant") else {
            continue;
        };
        let inv = parse_and_resolve_user_invariant(
            directive_body,
            "INV_USER",
            seq,
            InvariantOrigin::Annotation,
            Some(ln),
            fields,
            enums,
            has_teardown,
            has_rust_drop,
            used_ids,
        )
        .map_err(|e| format!("invalid @ilvm-invariant at line {ln}: {e}"))?;
        if seen_exprs.insert(inv.expr.clone()) {
            out.push(inv);
        }
    }
    Ok(())
}

/// Return the payload after `tag` if and only if `tag` appears inside a comment on `line`.
fn extract_comment_directive<'a>(line: &'a str, tag: &str) -> Option<&'a str> {
    let trimmed = line.trim();
    let comment_body = if let Some(rest) = trimmed.strip_prefix("///") {
        rest
    } else if let Some(rest) = trimmed.strip_prefix("//!") {
        rest
    } else if let Some(rest) = trimmed.strip_prefix("//") {
        rest
    } else if let Some(rest) = trimmed.strip_prefix("/*") {
        rest.trim_end_matches("*/")
    } else if let Some(rest) = trimmed.strip_prefix('*') {
        rest.trim_end_matches("*/")
    } else if let Some(rest) = trimmed.strip_prefix('#') {
        rest
    } else if let Some(pos) = line.find("//") {
        &line[pos + 2..]
    } else {
        let pos = line.find('#')?;
        &line[pos + 1..]
    };
    let lower = comment_body.to_ascii_lowercase();
    let tag_pos = lower.find(tag)?;
    let after = comment_body[tag_pos + tag.len()..].trim();
    let after = after.trim_end_matches("*/").trim();
    if after.is_empty() {
        None
    } else {
        Some(after)
    }
}

// ---------------------------------------------------------------------------
// Sound Relational Assertion Mining (`assert!` / `debug_assert!` / `assert`)
// ---------------------------------------------------------------------------

fn cond_has_external_param(cond: &AbsCond) -> bool {
    match cond {
        AbsCond::ExternalParam { .. } => true,
        AbsCond::Not(inner) => cond_has_external_param(inner),
        AbsCond::And(l, r) | AbsCond::Or(l, r) => {
            cond_has_external_param(l) || cond_has_external_param(r)
        }
        _ => false,
    }
}

fn is_relational_safety_shape(cond: &AbsCond) -> bool {
    match cond {
        AbsCond::Or(_, _) | AbsCond::FieldCmp { .. } => true,
        AbsCond::Not(inner) => matches!(inner.as_ref(), AbsCond::And(_, _) | AbsCond::FieldCmp { .. }),
        _ => false,
    }
}

fn eval_abs_cond_on_init(cond: &AbsCond, fields: &[ExtractedField]) -> Option<bool> {
    match cond {
        AbsCond::FieldBool {
            ilvm_field,
            expected,
        } => {
            let fld = fields.iter().find(|f| f.ilvm_name == *ilvm_field)?;
            let init_bool = match fld.init_expr.as_str() {
                "true" => true,
                "false" => false,
                _ => return None,
            };
            Some(init_bool == *expected)
        }
        AbsCond::FieldEnumEq {
            ilvm_field,
            variant,
        } => {
            let fld = fields.iter().find(|f| f.ilvm_name == *ilvm_field)?;
            Some(fld.init_expr == *variant)
        }
        AbsCond::FieldEnumNe {
            ilvm_field,
            variant,
        } => {
            let fld = fields.iter().find(|f| f.ilvm_name == *ilvm_field)?;
            Some(fld.init_expr != *variant)
        }
        AbsCond::FieldCmp { left, right, eq } => {
            let fl = fields.iter().find(|f| f.ilvm_name == *left)?;
            let fr = fields.iter().find(|f| f.ilvm_name == *right)?;
            Some((fl.init_expr == fr.init_expr) == *eq)
        }
        AbsCond::Not(inner) => Some(!eval_abs_cond_on_init(inner, fields)?),
        AbsCond::And(l, r) => {
            Some(eval_abs_cond_on_init(l, fields)? && eval_abs_cond_on_init(r, fields)?)
        }
        AbsCond::Or(l, r) => {
            Some(eval_abs_cond_on_init(l, fields)? || eval_abs_cond_on_init(r, fields)?)
        }
        AbsCond::ExternalParam { .. } => None,
    }
}

fn render_invariant_cond(cond: &AbsCond) -> String {
    match cond {
        // Render `!a || b` cleanly as `a => b`
        AbsCond::Or(l, r) => match l.as_ref() {
            AbsCond::Not(lhs) => format!("{} => {}", render_cond(lhs), render_cond(r)),
            AbsCond::FieldBool {
                ilvm_field,
                expected: false,
            } => format!("{ilvm_field} => {}", render_cond(r)),
            _ => render_cond(cond),
        },
        _ => render_cond(cond),
    }
}

#[allow(clippy::too_many_arguments)]
fn push_mined_assertion_cond(
    cond: &AbsCond,
    line: usize,
    in_inv_method: bool,
    fields: &[ExtractedField],
    seq: &mut usize,
    used_ids: &mut BTreeSet<String>,
    seen_exprs: &mut BTreeSet<String>,
    out: &mut Vec<ExtractedInvariant>,
) {
    if in_inv_method
        && let AbsCond::And(l, r) = cond
    {
        push_mined_assertion_cond(l, line, true, fields, seq, used_ids, seen_exprs, out);
        push_mined_assertion_cond(r, line, true, fields, seq, used_ids, seen_exprs, out);
        return;
    }

    if cond_has_external_param(cond) {
        return;
    }
    let mut ref_fields = BTreeSet::new();
    collect_referenced_fields_cond(cond, &mut ref_fields);
    if !in_inv_method && (ref_fields.len() < 2 || !is_relational_safety_shape(cond)) {
        return;
    }
    if ref_fields.is_empty() {
        return;
    }
    // Soundness guard: only auto-promote assertions that actually hold in `Init`
    // (rejects method preconditions like `assert!(self.open && !self.closed)`).
    if eval_abs_cond_on_init(cond, fields) != Some(true) {
        return;
    }

    let expr_str = render_invariant_cond(cond);
    if !seen_exprs.insert(expr_str.clone()) {
        return;
    }
    let mut id = format!("INV_ASSERT_{}", *seq);
    *seq += 1;
    let base = id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base}_{suffix}");
        suffix += 1;
    }
    out.push(ExtractedInvariant {
        id,
        description: format!("Auto-extracted assertion invariant (line {line})"),
        expr: expr_str,
        origin: InvariantOrigin::CodeAssertion,
        line: Some(line),
    });
}

fn collect_rust_impl_spans_and_asserts(
    items: &[Item],
    target_type: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    spans_out: &mut Vec<(usize, usize)>,
    asserts_out: &mut Vec<(AbsCond, usize, bool)>,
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
                if base_self != target_type {
                    continue;
                }
                let start = imp.span().start().line;
                let end = imp.span().end().line.max(start);
                spans_out.push((start, end));
                for assoc in &imp.items {
                    let ImplItem::Fn(method) = assoc else {
                        continue;
                    };
                    let mname = method.sig.ident.to_string();
                    let in_inv_method = mname.to_ascii_lowercase().contains("invariant");
                    let mut guard_aliases = BTreeSet::new();
                    collect_rust_asserts_block(
                        &method.block,
                        field_map,
                        wrapper_fields,
                        &mut guard_aliases,
                        in_inv_method,
                        asserts_out,
                    );
                }
            }
            Item::Mod(m) => {
                if let Some((_, sub)) = &m.content {
                    collect_rust_impl_spans_and_asserts(
                        sub,
                        target_type,
                        field_map,
                        wrapper_fields,
                        spans_out,
                        asserts_out,
                    );
                }
            }
            _ => {}
        }
    }
}

fn extract_rust_pure_cond(
    expr: &Expr,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    guard_aliases: &BTreeSet<String>,
) -> Option<AbsCond> {
    // Handle field-vs-field comparisons (`self.a == self.b`, `self.a != self.b`)
    if let Expr::Binary(eb) = expr
        && matches!(eb.op, syn::BinOp::Eq(_) | syn::BinOp::Ne(_))
        && let Some(lf) = rust_field_access(&eb.left, wrapper_fields, guard_aliases)
        && let Some(rf) = rust_field_access(&eb.right, wrapper_fields, guard_aliases)
        && lf != rf
        && let (Some(fl), Some(fr)) = (field_map.get(&lf), field_map.get(&rf))
    {
        return Some(AbsCond::FieldCmp {
            left: fl.ilvm_name.clone(),
            right: fr.ilvm_name.clone(),
            eq: matches!(eb.op, syn::BinOp::Eq(_)),
        });
    }
    let mut binder = ExtCondBinder::new();
    let cond = extract_rust_cond(expr, field_map, wrapper_fields, guard_aliases, &mut binder)?;
    if cond_has_external_param(&cond) {
        None
    } else {
        Some(cond)
    }
}

fn extract_rust_macro_assert(
    mac: &syn::Macro,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    guard_aliases: &BTreeSet<String>,
) -> Option<(AbsCond, usize)> {
    let mname = mac.path.segments.last()?.ident.to_string();
    let line = mac.path.span().start().line;
    let args: syn::punctuated::Punctuated<Expr, syn::Token![,]> =
        mac.parse_body_with(syn::punctuated::Punctuated::parse_terminated).ok()?;
    match mname.as_str() {
        "assert" | "debug_assert" => {
            let arg0 = args.first()?;
            let cond = extract_rust_pure_cond(arg0, field_map, wrapper_fields, guard_aliases)?;
            Some((cond, line))
        }
        "assert_eq" | "debug_assert_eq" | "assert_ne" | "debug_assert_ne" => {
            let is_eq = mname.ends_with("_eq");
            let mut iter = args.iter();
            let lhs = iter.next()?;
            let rhs = iter.next()?;
            if let (Some(lf), Some(rf)) = (
                rust_field_access(lhs, wrapper_fields, guard_aliases),
                rust_field_access(rhs, wrapper_fields, guard_aliases),
            ) && lf != rf
                && let (Some(fl), Some(fr)) = (field_map.get(&lf), field_map.get(&rf))
            {
                return Some((
                    AbsCond::FieldCmp {
                        left: fl.ilvm_name.clone(),
                        right: fr.ilvm_name.clone(),
                        eq: is_eq,
                    },
                    line,
                ));
            }
            if let Some(lf) = rust_field_access(lhs, wrapper_fields, guard_aliases)
                && let Some(fld) = field_map.get(&lf)
                && let Some(val) = rust_rhs_for_field(rhs, fld)
            {
                let cond = match &fld.domain {
                    ExtractedFieldDomain::Enum { .. } => {
                        if is_eq {
                            AbsCond::FieldEnumEq {
                                ilvm_field: fld.ilvm_name.clone(),
                                variant: val,
                            }
                        } else {
                            AbsCond::FieldEnumNe {
                                ilvm_field: fld.ilvm_name.clone(),
                                variant: val,
                            }
                        }
                    }
                    _ => AbsCond::FieldBool {
                        ilvm_field: fld.ilvm_name.clone(),
                        expected: if is_eq { val == "true" } else { val != "true" },
                    },
                };
                return Some((cond, line));
            }
            None
        }
        _ => None,
    }
}

fn collect_rust_asserts_block(
    block: &Block,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    guard_aliases: &mut BTreeSet<String>,
    in_inv_method: bool,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Local(local) => {
                if let Some(init) = &local.init
                    && let Pat::Ident(pi) = &local.pat
                    && rust_expr_locks_wrapper(&init.expr, wrapper_fields)
                {
                    guard_aliases.insert(pi.ident.to_string());
                }
            }
            Stmt::Macro(sm) => {
                if let Some((cond, line)) =
                    extract_rust_macro_assert(&sm.mac, field_map, wrapper_fields, guard_aliases)
                {
                    out.push((cond, line, in_inv_method));
                }
            }
            Stmt::Expr(expr, _) => {
                collect_rust_asserts_expr(
                    expr,
                    field_map,
                    wrapper_fields,
                    guard_aliases,
                    in_inv_method,
                    out,
                );
            }
            _ => {}
        }
    }
}

fn collect_rust_asserts_expr(
    expr: &Expr,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    guard_aliases: &mut BTreeSet<String>,
    in_inv_method: bool,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    match expr {
        Expr::Macro(em) => {
            if let Some((cond, line)) =
                extract_rust_macro_assert(&em.mac, field_map, wrapper_fields, guard_aliases)
            {
                out.push((cond, line, in_inv_method));
            }
        }
        Expr::If(eif) => {
            let pure_assert_then = !eif.then_branch.stmts.is_empty()
                && eif.then_branch.stmts.iter().all(|s| {
                    matches!(
                        s,
                        Stmt::Macro(sm)
                            if sm.mac.path.segments.last().is_some_and(|seg| matches!(
                                seg.ident.to_string().as_str(),
                                "assert"
                                    | "debug_assert"
                                    | "assert_eq"
                                    | "debug_assert_eq"
                                    | "assert_ne"
                                    | "debug_assert_ne"
                            ))
                    )
                });
            if eif.else_branch.is_none()
                && pure_assert_then
                && let Some(guard_cond) =
                    extract_rust_pure_cond(&eif.cond, field_map, wrapper_fields, guard_aliases)
            {
                let mut inner_asserts = Vec::new();
                collect_rust_asserts_block(
                    &eif.then_branch,
                    field_map,
                    wrapper_fields,
                    guard_aliases,
                    true,
                    &mut inner_asserts,
                );
                for (b_cond, line, _) in inner_asserts {
                    let imp = AbsCond::Or(
                        Box::new(AbsCond::Not(Box::new(guard_cond.clone()))),
                        Box::new(b_cond),
                    );
                    out.push((imp, line, in_inv_method));
                }
            } else {
                collect_rust_asserts_block(
                    &eif.then_branch,
                    field_map,
                    wrapper_fields,
                    guard_aliases,
                    in_inv_method,
                    out,
                );
                if let Some((_, else_expr)) = &eif.else_branch {
                    collect_rust_asserts_expr(
                        else_expr,
                        field_map,
                        wrapper_fields,
                        guard_aliases,
                        in_inv_method,
                        out,
                    );
                }
            }
        }
        Expr::Block(eb) => {
            collect_rust_asserts_block(
                &eb.block,
                field_map,
                wrapper_fields,
                guard_aliases,
                in_inv_method,
                out,
            );
        }
        _ => {}
    }
}

fn collect_ts_class_asserts(
    cls: &oxc_ast::ast::Class<'_>,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    for elem in &cls.body.body {
        let ClassElement::MethodDefinition(md) = elem else {
            continue;
        };
        let Some(mname) = ts_prop_key_name(&md.key) else {
            continue;
        };
        let Some(body) = &md.value.body else {
            continue;
        };
        let in_inv_method = mname.to_ascii_lowercase().contains("invariant");
        collect_ts_asserts_stmts(&body.statements, src, field_map, in_inv_method, out);
    }
}

fn extract_ts_pure_cond(
    expr: &Expression<'_>,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
) -> Option<AbsCond> {
    if let Expression::BinaryExpression(bin) = expr
        && matches!(
            bin.operator,
            BinaryOperator::Equality
                | BinaryOperator::StrictEquality
                | BinaryOperator::Inequality
                | BinaryOperator::StrictInequality
        )
        && let (Some(lf), Some(rf)) = (ts_expr_this_prop(&bin.left), ts_expr_this_prop(&bin.right))
        && lf != rf
        && let (Some(fl), Some(fr)) = (field_map.get(&lf), field_map.get(&rf))
    {
        let is_eq = matches!(
            bin.operator,
            BinaryOperator::Equality | BinaryOperator::StrictEquality
        );
        return Some(AbsCond::FieldCmp {
            left: fl.ilvm_name.clone(),
            right: fr.ilvm_name.clone(),
            eq: is_eq,
        });
    }
    let mut binder = ExtCondBinder::new();
    let cond = extract_ts_cond(expr, src, field_map, &mut binder)?;
    if cond_has_external_param(&cond) {
        None
    } else {
        Some(cond)
    }
}

fn extract_ts_assert_call(
    call: &CallExpression<'_>,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
) -> Option<(AbsCond, usize)> {
    let is_assert = match &call.callee {
        Expression::Identifier(id) => matches!(id.name.as_str(), "assert" | "invariant"),
        Expression::StaticMemberExpression(mem) => {
            matches!(mem.property.name.as_str(), "assert" | "ok")
                && matches!(&mem.object, Expression::Identifier(id) if matches!(id.name.as_str(), "console" | "assert"))
        }
        _ => false,
    };
    if !is_assert {
        return None;
    }
    let first_arg = call.arguments.first()?.as_expression()?;
    let cond = extract_ts_pure_cond(first_arg, src, field_map)?;
    Some((cond, byte_offset_to_line(src, call.span.start as usize)))
}

fn collect_ts_asserts_stmts(
    stmts: &[Statement<'_>],
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    in_inv_method: bool,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    for st in stmts {
        match st {
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = &es.expression
                    && let Some((cond, line)) = extract_ts_assert_call(call, src, field_map)
                {
                    out.push((cond, line, in_inv_method));
                }
            }
            Statement::BlockStatement(blk) => {
                collect_ts_asserts_stmts(&blk.body, src, field_map, in_inv_method, out);
            }
            Statement::IfStatement(ifs) => {
                let pure_assert_then = match &ifs.consequent {
                    Statement::ExpressionStatement(es) => matches!(
                        &es.expression,
                        Expression::CallExpression(call)
                            if extract_ts_assert_call(call, src, field_map).is_some()
                    ),
                    Statement::BlockStatement(blk) => {
                        !blk.body.is_empty()
                            && blk.body.iter().all(|s| {
                                matches!(
                                    s,
                                    Statement::ExpressionStatement(es)
                                        if matches!(
                                            &es.expression,
                                            Expression::CallExpression(call)
                                                if extract_ts_assert_call(call, src, field_map).is_some()
                                        )
                                )
                            })
                    }
                    _ => false,
                };
                if ifs.alternate.is_none()
                    && pure_assert_then
                    && let Some(guard_cond) = extract_ts_pure_cond(&ifs.test, src, field_map)
                {
                    let mut inner = Vec::new();
                    collect_ts_asserts_stmts(
                        std::slice::from_ref(&ifs.consequent),
                        src,
                        field_map,
                        true,
                        &mut inner,
                    );
                    for (b_cond, line, _) in inner {
                        let imp = AbsCond::Or(
                            Box::new(AbsCond::Not(Box::new(guard_cond.clone()))),
                            Box::new(b_cond),
                        );
                        out.push((imp, line, in_inv_method));
                    }
                } else {
                    collect_ts_asserts_stmts(
                        std::slice::from_ref(&ifs.consequent),
                        src,
                        field_map,
                        in_inv_method,
                        out,
                    );
                    if let Some(alt) = &ifs.alternate {
                        collect_ts_asserts_stmts(
                            std::slice::from_ref(alt),
                            src,
                            field_map,
                            in_inv_method,
                            out,
                        );
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_py_class_asserts(
    cls: &py::StmtClassDef,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    for item in &cls.body {
        let (mname, body) = match item {
            PyStmt::FunctionDef(f) => (f.name.as_str(), &f.body),
            PyStmt::AsyncFunctionDef(f) => (f.name.as_str(), &f.body),
            _ => continue,
        };
        let in_inv_method = mname.to_ascii_lowercase().contains("invariant");
        collect_py_asserts_stmts(body, src, field_map, in_inv_method, out);
    }
}

fn extract_py_pure_cond(
    expr: &PyExpr,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
) -> Option<AbsCond> {
    if let PyExpr::Compare(cmp) = expr
        && cmp.ops.len() == 1
        && cmp.comparators.len() == 1
        && matches!(cmp.ops[0], py::CmpOp::Eq | py::CmpOp::NotEq)
        && let (Some(lf), Some(rf)) = (py_expr_self_attr(&cmp.left), py_expr_self_attr(&cmp.comparators[0]))
        && lf != rf
        && let (Some(fl), Some(fr)) = (field_map.get(&lf), field_map.get(&rf))
    {
        return Some(AbsCond::FieldCmp {
            left: fl.ilvm_name.clone(),
            right: fr.ilvm_name.clone(),
            eq: matches!(cmp.ops[0], py::CmpOp::Eq),
        });
    }
    let mut binder = ExtCondBinder::new();
    let cond = extract_py_cond(expr, src, field_map, &mut binder)?;
    if cond_has_external_param(&cond) {
        None
    } else {
        Some(cond)
    }
}

fn collect_py_asserts_stmts(
    stmts: &[PyStmt],
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    in_inv_method: bool,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    for st in stmts {
        match st {
            PyStmt::Assert(sa) => {
                if let Some(cond) = extract_py_pure_cond(&sa.test, src, field_map) {
                    out.push((
                        cond,
                        byte_offset_to_line(src, sa.range.start().to_usize()),
                        in_inv_method,
                    ));
                }
            }
            PyStmt::If(pif) => {
                let pure_assert_then = !pif.body.is_empty()
                    && pif.body.iter().all(|s| matches!(s, PyStmt::Assert(_)));
                if pif.orelse.is_empty()
                    && pure_assert_then
                    && let Some(guard_cond) = extract_py_pure_cond(&pif.test, src, field_map)
                {
                    let mut inner = Vec::new();
                    collect_py_asserts_stmts(&pif.body, src, field_map, true, &mut inner);
                    for (b_cond, line, _) in inner {
                        let imp = AbsCond::Or(
                            Box::new(AbsCond::Not(Box::new(guard_cond.clone()))),
                            Box::new(b_cond),
                        );
                        out.push((imp, line, in_inv_method));
                    }
                } else {
                    collect_py_asserts_stmts(&pif.body, src, field_map, in_inv_method, out);
                    collect_py_asserts_stmts(&pif.orelse, src, field_map, in_inv_method, out);
                }
            }
            _ => {}
        }
    }
}
