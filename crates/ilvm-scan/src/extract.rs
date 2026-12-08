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

use crate::detect_language;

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

use crate::go_ast::classify_go_field_type;
use crate::go_parser::{GoExpr, GoFile, GoFuncDecl, GoStmt, parse_go_file};
use crate::java_ast::classify_java_field_type;
use crate::java_parser::{JavaClassDecl, JavaExpr, JavaFile, JavaStmt, parse_java_file};
use crate::model::{AstStateField, Language, ScanOptions, TypeStateMatrix};
use crate::scan_sources_with_options;
use crate::ts_closure::{
    ClosureSlot, collect_closure_slots, collect_ts_enums_from_program,
    collect_top_level_units, match_ts_enum_expr_variant, parse_inline_string_union_from_str,
    resolve_ts_enum_type_name,
};
use crate::workspace::{
    go_base_type_name, go_package_key, java_simple_type_name, normalize_rel_path,
    peel_rust_wrapper_inner_type, py_file_stem, resolve_py_import_file, resolve_ts_relative_import,
    rust_same_module_family, ts_file_stem,
};

const MAX_EXT_PARAMS_PER_FLOW: usize = 4;
const MAX_CHECKPOINTS_PER_FLOW: usize = 4;
const MAX_INLINED_STMTS: usize = 48;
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

/// User-declared temporal liveness property (`// @ilvm-eventually` / `# @ilvm-eventually`),
/// formally checked by `ilvm-core`'s exact Tarjan SCC + Emerson-Lei WF/SF Streett engine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractedLiveness {
    pub id: String,
    pub description: String,
    /// `"strong_fair"` (default), `"weak_fair"`, or `"unfair"`.
    pub fairness: String,
    pub trigger: Option<String>,
    pub goal: String,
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
    /// True for Rust direct methods taking `self` / `mut self` by value WITHOUT returning `Self`
    /// (so Rust's affine ownership checker forbids calling any subsequent method after this call).
    pub consumes_self_terminally: bool,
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
    pub user_liveness: Vec<ExtractedLiveness>,
    /// Presence fields populated via idempotent adoption (`get_or_insert` / `get_or_insert_with`).
    pub adopted_fields: BTreeSet<String>,
    /// Presence fields blindly overwritten (`= Some(...)` / `.replace` / `.insert` / `.set`).
    pub overwritten_presence_fields: BTreeSet<String>,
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

    let matrix_opt = report
        .matrices
        .iter()
        .find(|m| m.type_name == target_type)
        .cloned()
        .or_else(|| find_fallback_type_matrix(&all_files, target_type));

    let Some(matrix) = matrix_opt else {
        // Fallback: check TypeScript pure-function discriminated-union reducers & transition tables
        for &(path, src) in &all_files {
            if detect_language(path) == Some(Language::TypeScript) {
                let mut pure_fsms =
                    crate::ts_pure_fsm::extract_ts_pure_fsms_from_file(path, src, Some(target_type));
                if let Some(fsm) = pure_fsms.pop() {
                    return Ok(fsm);
                }
            }
        }
        let mut available: Vec<&str> = report
            .matrices
            .iter()
            .map(|m| m.type_name.as_str())
            .collect();
        available.sort_unstable();
        available.dedup();
        return Err(format!(
            "type `{target_type}` not found in scanned workspace (discovered stateful types: {})",
            if available.is_empty() {
                "none".to_string()
            } else {
                available.into_iter().take(12).collect::<Vec<_>>().join(", ")
            }
        ));
    };

    let rust_pre_index = if matrix.language == Language::Rust {
        Some(build_rust_workspace_pre_index(&all_files))
    } else {
        None
    };
    extract_for_matrix(&all_files, &matrix, rust_pre_index.as_ref())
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

    let has_rust_files = all_files.iter().any(|(p, _)| p.ends_with(".rs"));
    let rust_pre_index = if has_rust_files {
        Some(build_rust_workspace_pre_index(&all_files))
    } else {
        None
    };

    let mut seen_types = BTreeSet::new();
    let mut candidate_matrices: Vec<TypeStateMatrix> = Vec::new();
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
        candidate_matrices.push(m.clone());
    }

    // Extract candidate matrices in bounded Rust batches on short-lived worker threads so
    // `proc-macro2`'s thread-local `u32` `SOURCE_MAP` never overflows even on 10k+ file monorepos,
    // while keeping 100% deterministic output order and full cross-crate enum resolution.
    let mut out = Vec::new();
    const RUST_EXTRACT_BATCH_MATRICES: usize = 64;
    let mut idx = 0usize;
    while idx < candidate_matrices.len() {
        let m = &candidate_matrices[idx];
        if m.language == Language::Rust {
            let start = idx;
            while idx < candidate_matrices.len()
                && candidate_matrices[idx].language == Language::Rust
                && idx - start < RUST_EXTRACT_BATCH_MATRICES
            {
                idx += 1;
            }
            let batch = &candidate_matrices[start..idx];
            let batch_out = run_on_isolated_rust_thread(batch.len() >= 8, || {
                let mut local = Vec::new();
                for bm in batch {
                    if let Ok(fsm) = extract_for_matrix(&all_files, bm, rust_pre_index.as_ref())
                        && !fsm.fields.is_empty()
                        && !fsm.flows.is_empty()
                    {
                        local.push(fsm);
                    }
                }
                local
            });
            out.extend(batch_out);
        } else {
            if let Ok(fsm) = extract_for_matrix(&all_files, m, rust_pre_index.as_ref())
                && !fsm.fields.is_empty()
                && !fsm.flows.is_empty()
            {
                out.push(fsm);
            }
            idx += 1;
        }
    }

    // Also auto-discover any type carrying an explicit `@ilvm-invariant` or `@ilvm-eventually`
    // annotation even if it has only 1–2 boolean fields (so `ilvm fsm-check <dir>` and
    // `--diff-base` always check annotated types).
    let annotated_files: Vec<(&str, &str)> = all_files
        .iter()
        .copied()
        .filter(|(_, src)| {
            src.contains("@ilvm-invariant")
                || src.contains("@ILVM-INVARIANT")
                || src.contains("@ilvm-eventually")
                || src.contains("@ILVM-EVENTUALLY")
        })
        .collect();
    if !annotated_files.is_empty() {
        let extra = run_on_isolated_rust_thread(annotated_files.len() >= 8, || {
            let mut local = Vec::new();
            for &(path, src) in &annotated_files {
                for tname in collect_declared_type_names_in_file(path, src) {
                    let key = (path.to_string(), tname.clone());
                    if seen_types.contains(&key) {
                        continue;
                    }
                    if let Some(m) = find_fallback_type_matrix(&[(path, src)], &tname)
                        && let Ok(fsm) =
                            extract_for_matrix(&all_files, &m, rust_pre_index.as_ref())
                        && (!fsm.user_invariants.is_empty() || !fsm.user_liveness.is_empty())
                        && !fsm.fields.is_empty()
                        && !fsm.flows.is_empty()
                    {
                        local.push((key, fsm));
                    }
                }
            }
            local
        });
        for (key, fsm) in extra {
            if seen_types.insert(key) {
                out.push(fsm);
            }
        }
    }

    // Also auto-discover TypeScript pure-function discriminated-union reducers & transition tables
    // (Sans-I/O functional cores like `(state: Union, action: Union) => nextState`).
    for &(path, src) in &all_files {
        if detect_language(path) == Some(Language::TypeScript) {
            for fsm in crate::ts_pure_fsm::extract_ts_pure_fsms_from_file(path, src, None) {
                let key = (fsm.file.clone(), fsm.type_name.clone());
                if seen_types.insert(key) {
                    out.push(fsm);
                }
            }
        }
    }
    out
}

/// Run a Rust `syn`-parsing closure on a fresh 16 MiB-stack scoped worker thread when `isolate`
/// is true, ensuring `proc-macro2`'s thread-local `u32` `SOURCE_MAP` is reclaimed on exit.
fn run_on_isolated_rust_thread<R: Send>(isolate: bool, f: impl FnOnce() -> R + Send) -> R {
    if !isolate {
        return f();
    }
    let mut f_opt = Some(f);
    let scoped = std::thread::scope(|s| {
        let work = f_opt.take().expect("work closure");
        match std::thread::Builder::new()
            .name("ilvm-rust-extract".to_string())
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(s, work)
        {
            Ok(handle) => handle.join().ok(),
            Err(_) => None,
        }
    });
    if let Some(res) = scoped {
        return res;
    }
    unreachable!("isolated rust extraction thread failed")
}

/// Workspace-wide pre-built Rust index (100% owned data, zero `proc_macro2::Span` retained).
/// Built in a single byte-budgeted pass over all `.rs` files so `extract_rust_fsm` preserves
/// full cross-crate enum resolution in $O(1)$ per type without re-parsing the entire workspace.
struct RustWorkspacePreIndex {
    workspace_enums: BTreeMap<String, Vec<String>>,
    rust_files: Vec<(usize, String)>,
}

fn build_rust_workspace_pre_index(all_files: &[(&str, &str)]) -> RustWorkspacePreIndex {
    let mut rust_files: Vec<(usize, String)> = Vec::new();
    let mut enum_candidate_indices: Vec<usize> = Vec::new();
    for (idx, &(path, src)) in all_files.iter().enumerate() {
        if !path.ends_with(".rs") {
            continue;
        }
        rust_files.push((idx, normalize_rel_path(path)));
        // Sound lexical pre-filter: a Rust file cannot declare `Item::Enum` without the token `enum`.
        if src.contains("enum") {
            enum_candidate_indices.push(idx);
        }
    }

    let mut workspace_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    // Parse in <= 128 MiB batches on fresh worker threads so `proc-macro2`'s thread-local
    // `u32` `SOURCE_MAP` can never overflow even on multi-gigabyte monorepos.
    const BATCH_MAX_BYTES: usize = 128 * 1024 * 1024;
    let mut pos = 0usize;
    while pos < enum_candidate_indices.len() {
        let start = pos;
        let mut batch_bytes = 0usize;
        while pos < enum_candidate_indices.len() {
            let flen = all_files[enum_candidate_indices[pos]].1.len();
            if pos > start && batch_bytes + flen > BATCH_MAX_BYTES {
                break;
            }
            batch_bytes += flen;
            pos += 1;
        }
        let batch = &enum_candidate_indices[start..pos];
        let isolate = batch.len() >= 16 || batch_bytes >= 512 * 1024;
        let batch_enums = run_on_isolated_rust_thread(isolate, || {
            let mut local_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
            for &fi in batch {
                let (_, src) = all_files[fi];
                if let Ok(f) = syn::parse_file(src) {
                    collect_rust_enums(&f.items, &mut local_enums);
                }
            }
            local_enums
        });
        for (ename, vars) in batch_enums {
            workspace_enums.entry(ename).or_insert(vars);
        }
    }

    RustWorkspacePreIndex {
        workspace_enums,
        rust_files,
    }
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
    } else if path.ends_with(".go")
        && let Ok(gf) = parse_go_file(src)
    {
        for st in &gf.structs {
            names.push(st.name.clone());
        }
    } else if path.ends_with(".java")
        && let Ok(jf) = parse_java_file(src)
    {
        for cls in &jf.classes {
            if !cls.is_record {
                names.push(cls.name.clone());
            }
        }
    }
    names
}

fn extract_for_matrix(
    all_files: &[(&str, &str)],
    matrix: &TypeStateMatrix,
    rust_pre_index: Option<&RustWorkspacePreIndex>,
) -> Result<ExtractedFsm, String> {
    let mut fsm = match matrix.language {
        Language::Rust => extract_rust_fsm(all_files, matrix, rust_pre_index)?,
        Language::TypeScript => extract_ts_fsm(all_files, matrix)?,
        Language::Python => extract_py_fsm(all_files, matrix)?,
        Language::Go => extract_go_fsm(all_files, matrix)?,
        Language::Java => extract_java_fsm(all_files, matrix)?,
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

/// Reusable container/cache/subscription reset methods (`clear`, `reset*`, `flush`, `evict`,
/// `prune`, `onUnsubscribe`/`unsubscribe`, `pause`, `release`, `idle`, `detach`, `deactivate`)
/// OR conditional-only resource releases (`if (cond_k) { ... }`) that do NOT set any boolean or
/// enum terminal latch are reusable/re-entrant lifecycle transitions — NOT permanent one-way
/// destruction. Demoting them prevents false `TERMINAL_RESURRECTION` alarms on frontend
/// subscribables (`TanStack/query` `QueryObserver`), backend pooled slots (`PooledSlot.release`),
/// and keep-alive connections (`Conn.idle`), while preserving `TERMINAL_RESURRECTION` on genuine
/// irreversible teardowns (`close`/`destroy`/`dispose` or latch-setting transitions).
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
        let is_reusable_reset = matches!(
            low.as_str(),
            "clear"
                | "reset"
                | "flush"
                | "evict"
                | "prune"
                | "onunsubscribe"
                | "unsubscribe"
                | "pause"
                | "release"
                | "idle"
                | "detach"
                | "deactivate"
        ) || low.starts_with("clear_")
            || low.starts_with("reset")
            || low.starts_with("onunsubscribe")
            || low.starts_with("unsubscribe");
        // Purely structural re-entrant check: a non-latching teardown whose entire body is guarded
        // by a pure external condition (`if (cond_1) { clear... }` or `if !(cond_1) { clear... }`,
        // e.g. subscriber count == 0) is a conditional resource release rather than an unconditional
        // permanent object destruction.
        let is_conditional_only_release = fl.body.len() == 1
            && matches!(
                &fl.body[0],
                AbsStmt::If {
                    cond,
                    else_body,
                    ..
                } if !cond_uses_state_field(cond) && else_body.is_empty()
            );
        if !is_reusable_reset && !is_conditional_only_release {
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

    // Structural hibernation subsumption (100% alpha-invariant, zero wordlists):
    // If a non-teardown flow executes a teardown's exact body inside a pure-external conditional
    // (`if (!hasListeners()) { <destroy body> }`), that teardown is a reusable hibernation/reset
    // subroutine rather than an irreversible once-in-a-lifetime destruction (provided it sets no
    // terminal bool/enum latch).
    let conditional_release_bodies: Vec<Vec<AbsStmt>> = fsm
        .flows
        .iter()
        .filter(|fl| !fl.is_teardown)
        .filter_map(|fl| {
            if fl.body.len() == 1
                && let AbsStmt::If {
                    cond,
                    then_body,
                    else_body,
                } = &fl.body[0]
                && !cond_uses_state_field(cond)
                && else_body.is_empty()
                && !then_body.is_empty()
            {
                Some(then_body.clone())
            } else {
                None
            }
        })
        .collect();
    if !conditional_release_bodies.is_empty() {
        for fl in &mut fsm.flows {
            if !fl.is_teardown || fl.is_drop || fl.body.is_empty() {
                continue;
            }
            if flow_writes_any_field(&fl.body, &latch_fields) {
                continue;
            }
            if conditional_release_bodies.contains(&fl.body) {
                fl.is_teardown = false;
                if let Some(stripped) = fl.ilvm_name.strip_prefix("teardown_") {
                    fl.ilvm_name = stripped.to_string();
                }
                demoted_any = true;
            }
        }
    }

    // Structural latch dominance (100% alpha-invariant, zero wordlists):
    // When a type already has at least one teardown flow that sets an explicit terminal bool/enum
    // latch (e.g., `dispose()` sets `_isDisposed = true`), any sibling teardown flow on the same
    // type that sets NO latch (e.g., `cancel()` only clears the active timer handle) is a reusable
    // resource reset rather than an irreversible terminal teardown.
    let any_teardown_sets_latch = fsm
        .flows
        .iter()
        .any(|fl| fl.is_teardown && flow_writes_any_field(&fl.body, &latch_fields));
    if any_teardown_sets_latch {
        for fl in &mut fsm.flows {
            if !fl.is_teardown || fl.is_drop {
                continue;
            }
            if !flow_writes_any_field(&fl.body, &latch_fields) {
                fl.is_teardown = false;
                if let Some(stripped) = fl.ilvm_name.strip_prefix("teardown_") {
                    fl.ilvm_name = stripped.to_string();
                }
                demoted_any = true;
            }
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

pub(crate) fn sanitize_lower_ident(raw: &str, prefix: &str) -> String {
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

pub(crate) fn to_snake_module(raw: &str) -> String {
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
        if !src.contains(target_type) {
            continue;
        }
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
            || path.ends_with(".cts")
            || path.ends_with(".js")
            || path.ends_with(".jsx")
            || path.ends_with(".mjs")
            || path.ends_with(".cjs")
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
            // Also support top-level closure / Hooks / Vue composable StateUnits when `--type <fn>` is passed.
            let mut units = Vec::new();
            collect_top_level_units(&parsed.program.body, &mut units);
            if let Some(unit) = units.into_iter().find(|u| u.name == target_type) {
                let ts_enums = collect_ts_enums_from_program(&parsed.program.body);
                let slots = collect_closure_slots(unit.stmts, src, &ts_enums, true);
                let state_fields = slots
                    .into_values()
                    .map(|s| {
                        let mut f = AstStateField {
                            name: s.name,
                            ty: s.ty,
                            kind: s.kind.to_string(),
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
                    line: byte_offset_to_line(src, unit.start_offset as usize),
                    language: Language::TypeScript,
                    type_name: target_type.to_string(),
                    suppressed_clippy_bools: false,
                    has_teardown_method: false,
                    state_fields,
                    methods: Vec::new(),
                    combo_states: 1,
                });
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
        } else if path.ends_with(".go") {
            let Ok(gf) = parse_go_file(src) else {
                continue;
            };
            for st in &gf.structs {
                if st.name == target_type {
                    let mut state_fields = Vec::new();
                    for f in &st.fields {
                        if let Some(ref fname) = f.name
                            && let Some(kind) = classify_go_field_type(&f.ty, &gf.enums)
                        {
                            let mut sf = AstStateField {
                                name: fname.clone(),
                                ty: f.ty.clone(),
                                kind: kind.to_string(),
                                populated_in: BTreeSet::new(),
                                cleared_in: BTreeSet::new(),
                                read_in: BTreeSet::new(),
                                guarded_in: BTreeSet::new(),
                            };
                            sf.populated_in.insert("<ast>".to_string());
                            sf.guarded_in.insert("<ast>".to_string());
                            state_fields.push(sf);
                        }
                    }
                    return Some(TypeStateMatrix {
                        file: path.to_string(),
                        line: st.line,
                        language: Language::Go,
                        type_name: target_type.to_string(),
                        suppressed_clippy_bools: false,
                        has_teardown_method: false,
                        state_fields,
                        methods: Vec::new(),
                        combo_states: 1,
                    });
                }
            }
        } else if path.ends_with(".java") {
            let Ok(jf) = parse_java_file(src) else {
                continue;
            };
            for cls in &jf.classes {
                if cls.name == target_type {
                    let mut state_fields = Vec::new();
                    for f in &cls.fields {
                        if f.is_static {
                            continue;
                        }
                        if let Some(kind) = classify_java_field_type(
                            &f.ty,
                            f.init.as_ref(),
                            &jf.enums,
                            &cls.nested_enums,
                            &jf.enums,
                        ) {
                            let mut sf = AstStateField {
                                name: f.name.clone(),
                                ty: f.ty.clone(),
                                kind: kind.to_string(),
                                populated_in: BTreeSet::new(),
                                cleared_in: BTreeSet::new(),
                                read_in: BTreeSet::new(),
                                guarded_in: BTreeSet::new(),
                            };
                            sf.populated_in.insert("<ast>".to_string());
                            sf.guarded_in.insert("<ast>".to_string());
                            state_fields.push(sf);
                        }
                    }
                    return Some(TypeStateMatrix {
                        file: path.to_string(),
                        line: cls.line,
                        language: Language::Java,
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
    rust_pre_index: Option<&RustWorkspacePreIndex>,
) -> Result<ExtractedFsm, String> {
    // 1. Reuse workspace-wide enum index (zero cross-crate recall loss) and parse ONLY the
    //    target file + its Rust module family instead of re-parsing the entire workspace per type.
    let owned_index;
    let pre_index = match rust_pre_index {
        Some(idx) => idx,
        None => {
            owned_index = build_rust_workspace_pre_index(all_files);
            &owned_index
        }
    };
    let workspace_enums = &pre_index.workspace_enums;
    let target_file_norm = normalize_rel_path(&matrix.file);

    let mut parsed_files: Vec<(&str, syn::File)> = Vec::new();
    for &(file_idx, ref p_norm) in &pre_index.rust_files {
        if *p_norm != target_file_norm && !rust_same_module_family(p_norm, &target_file_norm) {
            continue;
        }
        let (path, src) = all_files[file_idx];
        let Ok(f) = syn::parse_file(src) else {
            continue;
        };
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

    // 3. Collect outer wrapper structs in the same module family that wrap `matrix.type_name`
    //    inside `Mutex<T>` / `Arc<Mutex<T>>` / `RwLock<T>` / `RefCell<T>` (e.g., `JwtBearerGrant`
    //    holding `cache: Mutex<Cache>`) so wrapper methods mutating `Cache` are faithfully modeled.
    let mut outer_wrappers: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (_, f) in &parsed_files {
        collect_rust_outer_wrappers(&f.items, &matrix.type_name, &mut outer_wrappers);
    }

    // 4. Collect all matching `impl` / `impl Drop` blocks (and outer wrapper `impl`s) across same module family
    let mut flows: Vec<ExtractedFlow> = Vec::new();
    let mut has_teardown = false;
    let mut init_overrides: BTreeMap<String, String> = BTreeMap::new();
    let mut used_flow_names: BTreeSet<String> = BTreeSet::new();
    let mut ctor_candidates: Vec<(String, Vec<ExtractedParam>)> = Vec::new();
    let mut impls_default = derives_default;
    let mut adopted_fields: BTreeSet<String> = BTreeSet::new();
    let mut overwritten_presence_fields: BTreeSet<String> = BTreeSet::new();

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
            &outer_wrappers,
            &matrix_methods,
            &mut init_overrides,
            &mut flows,
            &mut has_teardown,
            &mut used_flow_names,
            &mut ctor_candidates,
            &mut impls_default,
            &mut adopted_fields,
            &mut overwritten_presence_fields,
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

    // Collect `@ilvm-invariant` / `@ilvm-eventually` comment annotations and sound relational
    // `assert!` / `debug_assert!` invariants across the target struct and all matching `impl` blocks.
    let mut user_invariants: Vec<ExtractedInvariant> = Vec::new();
    let mut user_liveness: Vec<ExtractedLiveness> = Vec::new();
    let mut used_inv_ids: BTreeSet<String> = BTreeSet::new();
    let mut seen_inv_exprs: BTreeSet<String> = BTreeSet::new();
    let mut inv_seq = 1usize;
    let mut live_seq = 1usize;
    let has_rust_lifetime_end = flows
        .iter()
        .any(|f| f.is_drop || f.consumes_self_terminally);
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
                has_rust_lifetime_end,
                &mut inv_seq,
                &mut live_seq,
                &mut used_inv_ids,
                &mut seen_inv_exprs,
                &mut user_invariants,
                &mut user_liveness,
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
    for lv in &user_liveness {
        if let Some(trig) = &lv.trigger {
            collect_ident_tokens(trig, &mut referenced_fields);
        }
        collect_ident_tokens(&lv.goal, &mut referenced_fields);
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
        user_liveness,
        adopted_fields,
        overwritten_presence_fields,
        ilvm_source: String::new(),
    })
}

fn collect_rust_outer_wrappers(
    items: &[Item],
    target_type: &str,
    out: &mut BTreeMap<String, BTreeSet<String>>,
) {
    for item in items {
        match item {
            Item::Struct(st) if st.ident != target_type => {
                if let syn::Fields::Named(named) = &st.fields {
                    for fld in &named.named {
                        let Some(ident) = &fld.ident else { continue };
                        let ty_str = compact_rust_type(&fld.ty);
                        if peel_rust_wrapper_inner_type(&ty_str).as_deref() == Some(target_type) {
                            out.entry(st.ident.to_string())
                                .or_default()
                                .insert(ident.to_string());
                        }
                    }
                }
            }
            Item::Mod(m) => {
                if let Some((_, sub)) = &m.content {
                    collect_rust_outer_wrappers(sub, target_type, out);
                }
            }
            _ => {}
        }
    }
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

/// True if a method returns `Self` / `target_type` directly OR wrapped in `Result<Self, _>` /
/// `Option<Self>` (fluent/fallible builder that hands ownership back to the caller).
fn rust_sig_returns_self_or_wrapped(output: &syn::ReturnType, target_type: &str) -> bool {
    let syn::ReturnType::Type(_, ty) = output else {
        return false;
    };
    let s = compact_rust_type(ty);
    if s == "Self" || s == target_type {
        return true;
    }
    if let Some((_, inner)) = s.split_once('<')
        && let Some(inner) = inner.strip_suffix('>')
    {
        let first_arg = inner.split(',').next().unwrap_or("").trim();
        let first_base = first_arg
            .split('<')
            .next()
            .unwrap_or(first_arg)
            .rsplit("::")
            .next()
            .unwrap_or(first_arg)
            .trim();
        if first_base == "Self" || first_base == target_type {
            return true;
        }
    }
    false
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

struct RustLowerState<'a> {
    guard_aliases: BTreeSet<String>,
    binder: ExtCondBinder,
    cp_count: usize,
    adopted_fields: &'a mut BTreeSet<String>,
    overwritten_presence_fields: &'a mut BTreeSet<String>,
}

#[allow(clippy::too_many_arguments)]
fn collect_rust_impls(
    items: &[Item],
    target_type: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    outer_wrappers: &BTreeMap<String, BTreeSet<String>>,
    matrix_methods: &BTreeMap<&str, &crate::model::MethodFieldSummary>,
    init_overrides: &mut BTreeMap<String, String>,
    flows: &mut Vec<ExtractedFlow>,
    has_teardown: &mut bool,
    used_flow_names: &mut BTreeSet<String>,
    ctor_candidates: &mut Vec<(String, Vec<ExtractedParam>)>,
    impls_default: &mut bool,
    adopted_fields: &mut BTreeSet<String>,
    overwritten_presence_fields: &mut BTreeSet<String>,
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
                let (is_outer_wrapper, active_wrapper_fields): (bool, &BTreeSet<String>) =
                    if base_self == target_type {
                        (false, wrapper_fields)
                    } else if let Some(outer_wfs) = outer_wrappers.get(base_self) {
                        (true, outer_wfs)
                    } else {
                        continue;
                    };
                let is_drop_impl = !is_outer_wrapper
                    && imp.trait_.as_ref().is_some_and(|(_, path, _)| {
                        path.segments.last().is_some_and(|s| s.ident == "Drop")
                    });
                let is_default_impl = !is_outer_wrapper
                    && imp.trait_.as_ref().is_some_and(|(_, path, _)| {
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
                        if !is_outer_wrapper {
                            // Constructor: inspect struct literal initializers for `Self { ... }`
                            extract_rust_ctor_inits(&method.block, field_map, init_overrides);
                            if imp.trait_.is_none()
                                && rust_sig_returns_self(&method.sig.output, target_type)
                            {
                                let (_, _, cparams) = extract_rust_fn_params(&method.sig);
                                ctor_candidates.push((mname, cparams));
                            }
                        }
                        continue;
                    }

                    let qual_name = format!("{base_self}::{mname}");
                    let meta = if is_outer_wrapper {
                        matrix_methods
                            .get(qual_name.as_str())
                            .or_else(|| matrix_methods.get(mname.as_str()))
                            .copied()
                    } else {
                        matrix_methods.get(mname.as_str()).copied()
                    };
                    if meta.is_some_and(|m| m.is_constructor || m.is_fluent_builder_step) {
                        continue;
                    }

                    let is_teardown = is_drop_impl || meta.is_some_and(|m| m.is_teardown);
                    let mut state = RustLowerState {
                        guard_aliases: BTreeSet::new(),
                        binder: ExtCondBinder::new(),
                        cp_count: 0,
                        adopted_fields,
                        overwritten_presence_fields,
                    };
                    let mut body = Vec::new();
                    lower_rust_block(
                        &method.block,
                        field_map,
                        active_wrapper_fields,
                        &mut state,
                        &mut body,
                    );
                    let body = prune_noop_stmts(body);
                    // Outer wrapper methods are only pulled into the inner struct's FSM if they
                    // actually mutate at least one tracked field of the inner struct.
                    if is_outer_wrapper {
                        if !has_field_assign(&body) {
                            continue;
                        }
                    } else if !has_effect_or_assign(&body) && !is_drop_impl {
                        continue;
                    }
                    let ext_params = retain_used_ext_params(&body, state.binder.params);
                    let (is_mut_self, consumes_self, params) = extract_rust_fn_params(&method.sig);
                    let consumes_self_terminally = !is_outer_wrapper
                        && consumes_self
                        && !rust_sig_returns_self_or_wrapped(&method.sig.output, target_type);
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
                        source_name: if is_outer_wrapper { qual_name } else { mname },
                        ilvm_name,
                        line: method.sig.ident.span().start().line,
                        is_async: method.sig.asyncness.is_some(),
                        is_teardown,
                        is_drop: is_drop_impl,
                        is_mut_self,
                        consumes_self,
                        consumes_self_terminally,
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
                        outer_wrappers,
                        matrix_methods,
                        init_overrides,
                        flows,
                        has_teardown,
                        used_flow_names,
                        ctor_candidates,
                        impls_default,
                        adopted_fields,
                        overwritten_presence_fields,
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
    state: &mut RustLowerState<'_>,
    out: &mut Vec<AbsStmt>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Local(local) => {
                if let Some(init) = &local.init {
                    let locks_wrapper = rust_expr_locks_wrapper(&init.expr, wrapper_fields);
                    if let Pat::Ident(pi) = &local.pat
                        && locks_wrapper
                    {
                        state.guard_aliases.insert(pi.ident.to_string());
                    }
                    // Acquiring the lock at method entry before any state mutation cannot leave
                    // torn state on cancel; skip emitting a redundant pre-mutation checkpoint so
                    // real post-mutation `.await` checkpoints stay within budget.
                    if !(locks_wrapper && out.is_empty()) {
                        lower_rust_expr(&init.expr, field_map, wrapper_fields, state, out);
                    }
                    if let Some((_, diverge)) = &init.diverge {
                        let mut div_body = Vec::new();
                        lower_rust_expr(diverge, field_map, wrapper_fields, state, &mut div_body);
                        if !div_body.is_empty()
                            && let Some(c) = state
                                .binder
                                .bind(format!("let_else_L{}", diverge.span().start().line))
                        {
                            out.push(AbsStmt::If {
                                cond: c,
                                then_body: div_body,
                                else_body: Vec::new(),
                            });
                        }
                    }
                }
            }
            Stmt::Expr(expr, _) => {
                lower_rust_expr(expr, field_map, wrapper_fields, state, out);
            }
            _ => {}
        }
    }
}

fn lower_rust_expr(
    expr: &Expr,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    state: &mut RustLowerState<'_>,
    out: &mut Vec<AbsStmt>,
) {
    match expr {
        Expr::Assign(assign) => {
            // Evaluate RHS side effects (e.g., `self.x = io().await?`) first
            lower_rust_expr(&assign.right, field_map, wrapper_fields, state, out);
            if let Some(fname) =
                rust_field_access(&assign.left, wrapper_fields, &state.guard_aliases)
                && let Some(fld) = field_map.get(&fname)
                && let Some(val) = rust_rhs_for_field(&assign.right, fld)
            {
                if matches!(fld.domain, ExtractedFieldDomain::Presence) && val == "true" {
                    state
                        .overwritten_presence_fields
                        .insert(fld.ilvm_name.clone());
                }
                out.push(AbsStmt::Assign {
                    ilvm_field: fld.ilvm_name.clone(),
                    expr: val,
                });
            }
        }
        Expr::MethodCall(mc) => {
            // Check receiver & args first for nested `.await` / `?`
            lower_rust_expr(&mc.receiver, field_map, wrapper_fields, state, out);
            for arg in &mc.args {
                lower_rust_expr(arg, field_map, wrapper_fields, state, out);
            }
            let mname = mc.method.to_string();
            if let Some(fname) =
                rust_field_access(&mc.receiver, wrapper_fields, &state.guard_aliases)
                && let Some(fld) = field_map.get(&fname)
            {
                match (&fld.domain, mname.as_str()) {
                    (ExtractedFieldDomain::Presence, "take" | "abort" | "cancel" | "close") => {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "false".to_string(),
                        });
                    }
                    (ExtractedFieldDomain::Presence, "get_or_insert" | "get_or_insert_with") => {
                        state.adopted_fields.insert(fld.ilvm_name.clone());
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "true".to_string(),
                        });
                    }
                    (ExtractedFieldDomain::Presence, "replace" | "insert" | "set") => {
                        state
                            .overwritten_presence_fields
                            .insert(fld.ilvm_name.clone());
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
            let cond = extract_rust_cond(
                &eif.cond,
                field_map,
                wrapper_fields,
                &state.guard_aliases,
                &mut state.binder,
            );
            let mut cond_effects = Vec::new();
            if let Expr::Let(el) = &*eif.cond {
                lower_rust_expr(&el.expr, field_map, wrapper_fields, state, &mut cond_effects);
            }
            let mut then_body = Vec::new();
            lower_rust_block(&eif.then_branch, field_map, wrapper_fields, state, &mut then_body);
            let mut else_body = Vec::new();
            if let Some((_, else_expr)) = &eif.else_branch {
                lower_rust_expr(else_expr, field_map, wrapper_fields, state, &mut else_body);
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
            if let Some(fname) = rust_field_access(&em.expr, wrapper_fields, &state.guard_aliases)
                && let Some(fld) = field_map.get(&fname)
            {
                let mut chain: Option<AbsStmt> = None;
                for arm in em.arms.iter().rev() {
                    let mut arm_body = Vec::new();
                    lower_rust_expr(&arm.body, field_map, wrapper_fields, state, &mut arm_body);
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
                            if let Some(c) = state.binder.bind(format!("match_default_{fname}")) {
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
                    lower_rust_expr(&arm.body, field_map, wrapper_fields, state, &mut arm_body);
                    if has_effect_or_assign(&arm_body) {
                        stateful_arms.push(arm_body);
                    }
                }
                if stateful_arms.len() == 1 {
                    out.extend(stateful_arms.remove(0));
                } else if stateful_arms.len() >= 2
                    && let Some(c) = state
                        .binder
                        .bind(format!("match_{}", em.expr.span().start().line))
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
            lower_rust_block(&eb.block, field_map, wrapper_fields, state, out);
        }
        Expr::Loop(el) => {
            lower_rust_block(&el.body, field_map, wrapper_fields, state, out);
        }
        Expr::While(ew) => {
            let cond = extract_rust_cond(
                &ew.cond,
                field_map,
                wrapper_fields,
                &state.guard_aliases,
                &mut state.binder,
            );
            let mut body = Vec::new();
            lower_rust_block(&ew.body, field_map, wrapper_fields, state, &mut body);
            if let Some(c) = cond {
                if branch_is_meaningful(&c, &body, &[]) {
                    out.push(AbsStmt::If {
                        cond: c,
                        then_body: body,
                        else_body: Vec::new(),
                    });
                }
            } else {
                out.extend(body);
            }
        }
        Expr::ForLoop(ef) => {
            lower_rust_expr(&ef.expr, field_map, wrapper_fields, state, out);
            lower_rust_block(&ef.body, field_map, wrapper_fields, state, out);
        }
        Expr::Await(ea) => {
            lower_rust_expr(&ea.base, field_map, wrapper_fields, state, out);
            if state.cp_count < MAX_CHECKPOINTS_PER_FLOW {
                state.cp_count += 1;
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
            lower_rust_expr(&et.expr, field_map, wrapper_fields, state, out);
            if !is_guarded && !inner_is_await && state.cp_count < MAX_CHECKPOINTS_PER_FLOW {
                state.cp_count += 1;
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
                lower_rust_expr(inner, field_map, wrapper_fields, state, out);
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
                lower_rust_expr(arg, field_map, wrapper_fields, state, out);
            }
        }
        Expr::Paren(ep) => lower_rust_expr(&ep.expr, field_map, wrapper_fields, state, out),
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
            let at_cap = binder.params.len() >= MAX_EXT_PARAMS_PER_FLOW;
            let inner =
                extract_rust_cond(&eu.expr, field_map, wrapper_fields, guard_aliases, binder)?;
            // If `binder` already hit `MAX_EXT_PARAMS_PER_FLOW` and reused the last parameter
            // for an unrelated external expression, avoid negating it so two independent
            // overflow guards cannot synthetically become `cond_k` and `!cond_k` (dead code).
            if at_cap && matches!(inner, AbsCond::ExternalParam { .. }) {
                return Some(inner);
            }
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
    // Collect workspace TS enums (`enum`, string-literal unions, and `as const` object enums)
    // and object-type schemas (`interface` / `type Foo = { ... }`) for CEGAR constructor/factory synthesis.
    let mut workspace_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut ts_object_schemas: BTreeMap<String, String> = BTreeMap::new();
    for &(p, s) in all_files {
        if p.ends_with(".ts")
            || p.ends_with(".tsx")
            || p.ends_with(".mts")
            || p.ends_with(".cts")
            || p.ends_with(".js")
            || p.ends_with(".jsx")
            || p.ends_with(".mjs")
            || p.ends_with(".cjs")
        {
            let alloc = Allocator::default();
            let st = SourceType::from_path(p).unwrap_or_else(|_| SourceType::ts());
            let parsed_f = Parser::new(&alloc, s, st).parse();
            for (ename, vars) in collect_ts_enums_from_program(&parsed_f.program.body) {
                workspace_enums.entry(ename).or_insert(vars);
            }
            for (tname, schema) in collect_ts_object_type_schemas(&parsed_f.program.body, s) {
                ts_object_schemas.entry(tname).or_insert(schema);
            }
        }
    }

    // Also synthesize enums for inline string-literal union field types (`status: 'idle' | 'loading'`)
    let mut extra_enum_fields: Vec<(String, String)> = Vec::new();
    for sf in &matrix.state_fields {
        if sf.kind == "enum" {
            if let Some(ename) = resolve_ts_enum_type_name(&sf.ty, &workspace_enums) {
                extra_enum_fields.push((sf.name.clone(), ename));
            } else if let Some(vars) = parse_inline_string_union_from_str(&sf.ty) {
                let synth_name = format!(
                    "{}{}Enum",
                    to_pascal_ident(&matrix.type_name),
                    to_pascal_ident(&sf.name)
                );
                workspace_enums.insert(synth_name.clone(), vars);
                extra_enum_fields.push((sf.name.clone(), synth_name));
            }
        }
    }

    let mut fields = build_extracted_fields(&matrix.state_fields, &workspace_enums, &extra_enum_fields);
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
    let used_enums: BTreeMap<String, Vec<String>> = fields
        .iter()
        .filter_map(|f| match &f.domain {
            ExtractedFieldDomain::Enum {
                enum_name,
                variants,
            } => Some((enum_name.clone(), variants.clone())),
            _ => None,
        })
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
                if !matches!(md.kind, oxc_ast::ast::MethodDefinitionKind::Method)
                    || md.value.generator
                {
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
                if !ctx.deferred_settlements.is_empty() && !ends_with_terminal_return(&abs_body) {
                    abs_body.append(&mut ctx.deferred_settlements);
                }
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
                    ts_ctor_params =
                        extract_ts_params_with_schemas(&md.value.params, src, &ts_object_schemas);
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
                if !ctx.deferred_settlements.is_empty() && !ends_with_terminal_return(&abs_body) {
                    abs_body.append(&mut ctx.deferred_settlements);
                }
                let abs_body = prune_noop_stmts(abs_body);
                if !has_effect_or_assign(&abs_body) {
                    continue;
                }
                let is_teardown = meta
                    .map(|m| m.is_teardown)
                    .unwrap_or_else(|| is_structural_teardown_body(&abs_body, &fields));
                let ext_params = retain_used_ext_params(&abs_body, binder.params);
                let params =
                    extract_ts_params_with_schemas(&md.value.params, src, &ts_object_schemas);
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
                    consumes_self_terminally: false,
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
        let mut user_liveness: Vec<ExtractedLiveness> = Vec::new();
        let mut used_inv_ids: BTreeSet<String> = BTreeSet::new();
        let mut seen_inv_exprs: BTreeSet<String> = BTreeSet::new();
        let mut inv_seq = 1usize;
        let mut live_seq = 1usize;
        let cls_start = byte_offset_to_line(src, cls.span.start as usize);
        let cls_end = byte_offset_to_line(src, cls.span.end as usize).max(cls_start);
        collect_annotation_invariants(
            src,
            &[(cls_start, cls_end)],
            &fields,
            &used_enums,
            has_teardown,
            false,
            &mut inv_seq,
            &mut live_seq,
            &mut used_inv_ids,
            &mut seen_inv_exprs,
            &mut user_invariants,
            &mut user_liveness,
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
        for lv in &user_liveness {
            if let Some(trig) = &lv.trigger {
                collect_ident_tokens(trig, &mut ts_ref_fields);
            }
            collect_ident_tokens(&lv.goal, &mut ts_ref_fields);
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
            enums: used_enums,
            fields,
            has_teardown,
            ctor_name: Some("constructor".to_string()),
            ctor_params: ts_ctor_params,
            is_default_constructible: ts_default_ok,
            flows,
            user_invariants,
            user_liveness,
            adopted_fields: BTreeSet::new(),
            overwritten_presence_fields: BTreeSet::new(),
            ilvm_source: String::new(),
        });
    }

    // Fallback: extract top-level closure factory / React Hook / Vue composable `StateUnit`
    let mut top_units = Vec::new();
    collect_top_level_units(&parsed.program.body, &mut top_units);
    if let Some(unit) = top_units.into_iter().find(|u| u.name == matrix.type_name) {
        return extract_ts_closure_unit_fsm(
            src,
            &parsed.program.body,
            matrix,
            &unit,
            &workspace_enums,
            &ts_object_schemas,
            used_enums,
            fields,
            field_map,
            &matrix_methods,
        );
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
        enums: used_enums,
        fields,
        has_teardown,
        ctor_name: Some("constructor".to_string()),
        ctor_params: Vec::new(),
        is_default_constructible: true,
        flows,
        user_invariants: Vec::new(),
        user_liveness: Vec::new(),
        adopted_fields: BTreeSet::new(),
        overwritten_presence_fields: BTreeSet::new(),
        ilvm_source: String::new(),
    })
}

fn collect_ts_object_type_schemas(
    stmts: &[Statement<'_>],
    src: &str,
) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for stmt in stmts {
        let decl_opt = match stmt {
            Statement::TSInterfaceDeclaration(i) => {
                if let Some(schema) = render_ts_signature_members(&i.body.body, src) {
                    out.insert(i.id.name.to_string(), schema);
                }
                None
            }
            Statement::TSTypeAliasDeclaration(ta) => {
                if let oxc_ast::ast::TSType::TSTypeLiteral(tl) = &ta.type_annotation
                    && let Some(schema) = render_ts_signature_members(&tl.members, src)
                {
                    out.insert(ta.id.name.to_string(), schema);
                }
                None
            }
            Statement::ExportDeclaration(e) => Some(&e.declaration),
            _ => None,
        };
        if let Some(decl) = decl_opt {
            match decl {
                oxc_ast::ast::Declaration::TSInterfaceDeclaration(i) => {
                    if let Some(schema) = render_ts_signature_members(&i.body.body, src) {
                        out.insert(i.id.name.to_string(), schema);
                    }
                }
                oxc_ast::ast::Declaration::TSTypeAliasDeclaration(ta) => {
                    if let oxc_ast::ast::TSType::TSTypeLiteral(tl) = &ta.type_annotation
                        && let Some(schema) = render_ts_signature_members(&tl.members, src)
                    {
                        out.insert(ta.id.name.to_string(), schema);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

fn render_ts_signature_members(
    members: &[oxc_ast::ast::TSSignature<'_>],
    src: &str,
) -> Option<String> {
    let mut fields = Vec::new();
    for m in members {
        match m {
            oxc_ast::ast::TSSignature::TSPropertySignature(ps) => {
                if ps.optional {
                    continue;
                }
                let Some(k) = ts_prop_key_name(&ps.key) else {
                    continue;
                };
                let ty = ps
                    .type_annotation
                    .as_ref()
                    .and_then(|ta| {
                        let sp = oxc_span::GetSpan::span(&ta.type_annotation);
                        src.get(sp.start as usize..sp.end as usize)
                    })
                    .map(|s| s.split_whitespace().collect::<Vec<_>>().join(" "))
                    .unwrap_or_else(|| "any".to_string());
                fields.push(format!("{k}: {ty}"));
            }
            oxc_ast::ast::TSSignature::TSMethodSignature(ms) => {
                if ms.optional {
                    continue;
                }
                let Some(k) = ts_prop_key_name(&ms.key) else {
                    continue;
                };
                let ret_ty = ms
                    .return_type
                    .as_ref()
                    .and_then(|ta| {
                        let sp = oxc_span::GetSpan::span(&ta.type_annotation);
                        src.get(sp.start as usize..sp.end as usize)
                    })
                    .map(|s| s.split_whitespace().collect::<Vec<_>>().join(" "))
                    .unwrap_or_else(|| "void".to_string());
                fields.push(format!("{k}: () => {ret_ty}"));
            }
            _ => {}
        }
        if fields.len() >= 12 {
            break;
        }
    }
    Some(format!("{{ {} }}", fields.join("; ")))
}

fn resolve_ts_schema_type(raw_ty: &str, schemas: &BTreeMap<String, String>) -> String {
    let trimmed = raw_ty.trim();
    if let Some(schema) = schemas.get(trimmed) {
        return schema.clone();
    }
    for wrapper in ["Readonly<", "Partial<", "Required<"] {
        if let Some(inner) = trimmed
            .strip_prefix(wrapper)
            .and_then(|rest| rest.strip_suffix('>'))
            && let Some(schema) = schemas.get(inner.trim())
        {
            return schema.clone();
        }
    }
    trimmed.to_string()
}

fn find_ts_top_level_fn_params(
    stmts: &[Statement<'_>],
    target_name: &str,
    src: &str,
    schemas: &BTreeMap<String, String>,
) -> Vec<ExtractedParam> {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f)
                if f.id.as_ref().is_some_and(|i| i.name.as_str() == target_name) =>
            {
                return extract_ts_params_with_schemas(&f.params, src, schemas);
            }
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let oxc_ast::ast::BindingPattern::BindingIdentifier(id) = &decl.id
                        && id.name.as_str() == target_name
                        && let Some(init) = &decl.init
                    {
                        match init {
                            Expression::ArrowFunctionExpression(af) => {
                                return extract_ts_params_with_schemas(&af.params, src, schemas);
                            }
                            Expression::FunctionExpression(fe) => {
                                return extract_ts_params_with_schemas(&fe.params, src, schemas);
                            }
                            _ => {}
                        }
                    }
                }
            }
            Statement::ExportDeclaration(e) => match &e.declaration {
                oxc_ast::ast::Declaration::FunctionDeclaration(f)
                    if f.id.as_ref().is_some_and(|i| i.name.as_str() == target_name) =>
                {
                    return extract_ts_params_with_schemas(&f.params, src, schemas);
                }
                oxc_ast::ast::Declaration::VariableDeclaration(vd) => {
                    for decl in &vd.declarations {
                        if let oxc_ast::ast::BindingPattern::BindingIdentifier(id) = &decl.id
                            && id.name.as_str() == target_name
                            && let Some(init) = &decl.init
                        {
                            match init {
                                Expression::ArrowFunctionExpression(af) => {
                                    return extract_ts_params_with_schemas(
                                        &af.params, src, schemas,
                                    );
                                }
                                Expression::FunctionExpression(fe) => {
                                    return extract_ts_params_with_schemas(
                                        &fe.params, src, schemas,
                                    );
                                }
                                _ => {}
                            }
                        }
                    }
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(e) => {
                if let oxc_ast::ast::ExportDefaultDeclarationKind::FunctionDeclaration(f) =
                    &e.declaration
                    && f.id.as_ref().is_some_and(|i| i.name.as_str() == target_name)
                {
                    return extract_ts_params_with_schemas(&f.params, src, schemas);
                }
            }
            _ => {}
        }
    }
    Vec::new()
}

#[allow(dead_code)]
fn extract_ts_params(
    params: &oxc_ast::ast::FormalParameters<'_>,
    src: &str,
) -> Vec<ExtractedParam> {
    extract_ts_params_with_schemas(params, src, &BTreeMap::new())
}

fn extract_ts_params_with_schemas(
    params: &oxc_ast::ast::FormalParameters<'_>,
    src: &str,
    schemas: &BTreeMap<String, String>,
) -> Vec<ExtractedParam> {
    let mut out = Vec::new();
    for (idx, p) in params.items.iter().enumerate() {
        let is_obj_pattern = matches!(&p.pattern, oxc_ast::ast::BindingPattern::ObjectPattern(_));
        let name = match &p.pattern {
            oxc_ast::ast::BindingPattern::BindingIdentifier(id) => id.name.to_string(),
            _ => format!("arg_{idx}"),
        };
        let raw_ty = p
            .type_annotation
            .as_ref()
            .and_then(|ta| {
                let sp = oxc_span::GetSpan::span(ta.as_ref());
                src.get(sp.start as usize..sp.end as usize)
            })
            .map(|s| s.trim().trim_start_matches(':').trim().to_string())
            .unwrap_or_else(|| {
                if is_obj_pattern {
                    "{}".to_string()
                } else {
                    "any".to_string()
                }
            });
        let ty = resolve_ts_schema_type(&raw_ty, schemas);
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

enum LocalTsCallback<'a> {
    Stmts(&'a [Statement<'a>]),
    Expr(&'a Expression<'a>),
}

#[derive(Default)]
struct TsTryCtx<'a> {
    catch_stack: Vec<Vec<AbsStmt>>,
    finally_stack: Vec<Vec<AbsStmt>>,
    deferred_settlements: Vec<AbsStmt>,
    in_cleanup: bool,
    local_callbacks: BTreeMap<String, LocalTsCallback<'a>>,
}

impl<'a> TsTryCtx<'a> {
    fn error_cleanup(&self) -> Vec<AbsStmt> {
        let mut out = Vec::new();
        if let Some(c) = self.catch_stack.last() {
            out.extend(c.clone());
        }
        for f in self.finally_stack.iter().rev() {
            out.extend(f.clone());
        }
        out.extend(self.deferred_settlements.clone());
        out.push(AbsStmt::ReturnErr("thrown".to_string()));
        out
    }

    fn cancel_cleanup(&self) -> Vec<AbsStmt> {
        let mut out = Vec::new();
        // In JS/TS, `catch (err)` catches ALL rejected promises and abort errors (unlike Python
        // `BaseException` CancelledError or Rust Future::drop); include the active `catch` arm
        // alongside `finally` so guarded JS `try { await ... } catch { rollback(); }` is modeled faithfully.
        if let Some(c) = self.catch_stack.last() {
            out.extend(c.clone());
        }
        for f in self.finally_stack.iter().rev() {
            out.extend(f.clone());
        }
        out.extend(self.deferred_settlements.clone());
        out.push(AbsStmt::ReturnErr("cancelled".to_string()));
        out
    }
}

fn ends_with_terminal_return(stmts: &[AbsStmt]) -> bool {
    matches!(
        stmts.last(),
        Some(AbsStmt::ReturnOk | AbsStmt::ReturnErr(_))
    )
}

fn ts_local_callback<'a>(expr: &'a Expression<'a>) -> Option<LocalTsCallback<'a>> {
    match expr {
        Expression::ParenthesizedExpression(p) => ts_local_callback(&p.expression),
        Expression::ArrowFunctionExpression(af) => match &af.body {
            oxc_ast::ast::ArrowFunctionBody::FunctionBody(fb) => {
                Some(LocalTsCallback::Stmts(&fb.statements))
            }
            other => other.as_expression().map(LocalTsCallback::Expr),
        },
        Expression::FunctionExpression(fe) => fe
            .body
            .as_ref()
            .map(|fb| LocalTsCallback::Stmts(&fb.statements)),
        _ => None,
    }
}

fn is_ts_literal_expr(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::ParenthesizedExpression(p) => is_ts_literal_expr(&p.expression),
        Expression::NullLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::NumericLiteral(_) => true,
        Expression::Identifier(id) if id.name == "undefined" => true,
        _ => false,
    }
}

/// Extract the tracked `this.<field>` name from a direct read, optional-chained property read
/// (`this.pending?.id`), or collection `.get(...)` lookup (`this.inflight.get(k)`).
fn ts_identity_guard_field(
    expr: &Expression<'_>,
    field_map: &BTreeMap<String, ExtractedField>,
) -> Option<String> {
    match expr {
        Expression::ParenthesizedExpression(p) => ts_identity_guard_field(&p.expression, field_map),
        Expression::ChainExpression(ce) => match &ce.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(sm) => {
                ts_expr_this_prop(&sm.object)
                    .filter(|f| field_map.contains_key(f))
                    .or_else(|| ts_identity_guard_field(&sm.object, field_map))
            }
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                if let Some(mem) = call.callee.as_member_expression()
                    && matches!(mem, MemberExpression::StaticMemberExpression(s) if s.property.name == "get")
                {
                    ts_expr_this_prop(mem.object()).filter(|f| field_map.contains_key(f))
                } else {
                    None
                }
            }
            _ => None,
        },
        Expression::StaticMemberExpression(sm) => ts_expr_this_prop(expr)
            .filter(|f| field_map.contains_key(f))
            .or_else(|| ts_expr_this_prop(&sm.object).filter(|f| field_map.contains_key(f))),
        Expression::PrivateFieldExpression(_) => {
            ts_expr_this_prop(expr).filter(|f| field_map.contains_key(f))
        }
        Expression::CallExpression(call) => {
            if let Some(mem) = call.callee.as_member_expression()
                && matches!(mem, MemberExpression::StaticMemberExpression(s) if s.property.name == "get")
            {
                ts_expr_this_prop(mem.object()).filter(|f| field_map.contains_key(f))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_ts_identity_cleanup_guard(
    test: &Expression<'_>,
    field_map: &BTreeMap<String, ExtractedField>,
    then_body: &[AbsStmt],
    else_body: &[AbsStmt],
) -> bool {
    if !else_body.is_empty() || then_body.is_empty() {
        return false;
    }
    let inner = match test {
        Expression::ParenthesizedExpression(p) => &p.expression,
        other => other,
    };
    let Expression::BinaryExpression(be) = inner else {
        return false;
    };
    if !matches!(
        be.operator,
        BinaryOperator::StrictEquality | BinaryOperator::Equality
    ) {
        return false;
    }
    let matched_field = if let Some(f) = ts_identity_guard_field(&be.left, field_map)
        && !is_ts_literal_expr(&be.right)
    {
        Some(f)
    } else if let Some(f) = ts_identity_guard_field(&be.right, field_map)
        && !is_ts_literal_expr(&be.left)
    {
        Some(f)
    } else {
        None
    };
    let Some(fname) = matched_field else {
        return false;
    };
    let Some(fld) = field_map.get(&fname) else {
        return false;
    };
    if !matches!(
        fld.domain,
        ExtractedFieldDomain::Presence | ExtractedFieldDomain::Occupancy
    ) {
        return false;
    }
    then_body.iter().all(|s| {
        matches!(
            s,
            AbsStmt::Assign { ilvm_field, expr } if ilvm_field == &fld.ilvm_name && expr == "false"
        )
    })
}

fn closure_identity_guard_slot(
    expr: &Expression<'_>,
    slots: &BTreeMap<String, ClosureSlot>,
) -> Option<String> {
    match expr {
        Expression::ParenthesizedExpression(p) => closure_identity_guard_slot(&p.expression, slots),
        Expression::ChainExpression(ce) => match &ce.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(sm) => {
                extract_closure_slot_read(&sm.object, slots)
                    .or_else(|| closure_identity_guard_slot(&sm.object, slots))
            }
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                if let Some(mem) = call.callee.as_member_expression()
                    && matches!(mem, MemberExpression::StaticMemberExpression(s) if s.property.name == "get")
                {
                    extract_closure_slot_read(mem.object(), slots)
                } else {
                    None
                }
            }
            _ => None,
        },
        Expression::StaticMemberExpression(sm) => extract_closure_slot_read(expr, slots)
            .or_else(|| extract_closure_slot_read(&sm.object, slots)),
        Expression::CallExpression(call) => {
            if let Some(mem) = call.callee.as_member_expression()
                && matches!(mem, MemberExpression::StaticMemberExpression(s) if s.property.name == "get")
            {
                extract_closure_slot_read(mem.object(), slots)
            } else {
                None
            }
        }
        _ => extract_closure_slot_read(expr, slots),
    }
}

fn is_closure_identity_cleanup_guard(
    test: &Expression<'_>,
    slots: &BTreeMap<String, ClosureSlot>,
    field_map: &BTreeMap<String, ExtractedField>,
    then_body: &[AbsStmt],
    else_body: &[AbsStmt],
) -> bool {
    if !else_body.is_empty() || then_body.is_empty() {
        return false;
    }
    let inner = match test {
        Expression::ParenthesizedExpression(p) => &p.expression,
        other => other,
    };
    let Expression::BinaryExpression(be) = inner else {
        return false;
    };
    if !matches!(
        be.operator,
        BinaryOperator::StrictEquality | BinaryOperator::Equality
    ) {
        return false;
    }
    let matched_slot = if let Some(s) = closure_identity_guard_slot(&be.left, slots)
        && !is_ts_literal_expr(&be.right)
    {
        Some(s)
    } else if let Some(s) = closure_identity_guard_slot(&be.right, slots)
        && !is_ts_literal_expr(&be.left)
    {
        Some(s)
    } else {
        None
    };
    let Some(sname) = matched_slot else {
        return false;
    };
    let Some(fld) = field_map.get(&sname) else {
        return false;
    };
    if !matches!(
        fld.domain,
        ExtractedFieldDomain::Presence | ExtractedFieldDomain::Occupancy
    ) {
        return false;
    }
    then_body.iter().all(|s| {
        matches!(
            s,
            AbsStmt::Assign { ilvm_field, expr } if ilvm_field == &fld.ilvm_name && expr == "false"
        )
    })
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

fn lower_ts_stmts<'a>(
    stmts: &'a [Statement<'a>],
    env: &TsLowerEnv<'_, '_>,
    current_method: Option<&str>,
    ctx: &mut TsTryCtx<'a>,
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
                        if let oxc_ast::ast::BindingPattern::BindingIdentifier(id) = &decl.id
                            && let Some(cb) = ts_local_callback(init)
                        {
                            ctx.local_callbacks.insert(id.name.to_string(), cb);
                            continue;
                        }
                        lower_ts_expr(init, env, current_method, ctx, binder, cp_count, out);
                    }
                }
            }
            Statement::IfStatement(ifs) => {
                let mut then_body = Vec::new();
                let then_mark = ctx.deferred_settlements.len();
                lower_ts_stmts(
                    std::slice::from_ref(&ifs.consequent),
                    env,
                    current_method,
                    ctx,
                    binder,
                    cp_count,
                    &mut then_body,
                );
                if ctx.deferred_settlements.len() > then_mark {
                    let branch_deferred: Vec<AbsStmt> =
                        ctx.deferred_settlements.drain(then_mark..).collect();
                    if !ends_with_terminal_return(&then_body) {
                        then_body.extend(branch_deferred);
                    }
                }
                let mut else_body = Vec::new();
                if let Some(alt) = &ifs.alternate {
                    let else_mark = ctx.deferred_settlements.len();
                    lower_ts_stmts(
                        std::slice::from_ref(alt),
                        env,
                        current_method,
                        ctx,
                        binder,
                        cp_count,
                        &mut else_body,
                    );
                    if ctx.deferred_settlements.len() > else_mark {
                        let branch_deferred: Vec<AbsStmt> =
                            ctx.deferred_settlements.drain(else_mark..).collect();
                        if !ends_with_terminal_return(&else_body) {
                            else_body.extend(branch_deferred);
                        }
                    }
                }
                if then_body.is_empty() && else_body.is_empty() {
                    continue;
                }
                if ctx.in_cleanup
                    && is_ts_identity_cleanup_guard(&ifs.test, env.field_map, &then_body, &else_body)
                {
                    out.extend(then_body);
                    continue;
                }
                let cond = extract_ts_cond_with_getters(
                    &ifs.test,
                    env.src,
                    env.field_map,
                    env.getters,
                    binder,
                    0,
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
            Statement::TryStatement(ts) => {
                let mut fin_stmts = Vec::new();
                if let Some(fin) = &ts.finalizer {
                    let mut dummy_cp = *cp_count;
                    let prev_cleanup = ctx.in_cleanup;
                    ctx.in_cleanup = true;
                    lower_ts_stmts(
                        &fin.body,
                        env,
                        current_method,
                        ctx,
                        binder,
                        &mut dummy_cp,
                        &mut fin_stmts,
                    );
                    ctx.in_cleanup = prev_cleanup;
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
                out.extend(ctx.deferred_settlements.clone());
                out.push(AbsStmt::ReturnOk);
            }
            _ => {}
        }
    }
}

fn lower_ts_expr<'a>(
    expr: &'a Expression<'a>,
    env: &TsLowerEnv<'_, '_>,
    current_method: Option<&str>,
    ctx: &mut TsTryCtx<'a>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    match expr {
        Expression::AssignmentExpression(ae) => {
            lower_ts_expr(&ae.right, env, current_method, ctx, binder, cp_count, out);
            if let Some(raw_fname) = ts_assign_target_this_prop(&ae.left) {
                // Resolve direct field OR backing field of a trivial getter/setter pair (`this.state = X` -> `this._state = X`)
                let resolved_fld = env.field_map.get(&raw_fname).or_else(|| {
                    env.getters
                        .get(&raw_fname)
                        .and_then(|g| ts_expr_this_prop(g))
                        .and_then(|bf| env.field_map.get(&bf))
                });
                if let Some(fld) = resolved_fld
                    && let Some(val) = ts_rhs_for_field(&ae.right, fld)
                {
                    out.push(AbsStmt::Assign {
                        ilvm_field: fld.ilvm_name.clone(),
                        expr: val,
                    });
                }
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
        Expression::UnaryExpression(ue) => {
            lower_ts_expr(&ue.argument, env, current_method, ctx, binder, cp_count, out);
        }
        Expression::ChainExpression(ce) => match &ce.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                lower_ts_call(call, env, current_method, ctx, binder, cp_count, out);
            }
            oxc_ast::ast::ChainElement::StaticMemberExpression(sm) => {
                lower_ts_expr(&sm.object, env, current_method, ctx, binder, cp_count, out);
            }
            oxc_ast::ast::ChainElement::ComputedMemberExpression(cm) => {
                lower_ts_expr(&cm.object, env, current_method, ctx, binder, cp_count, out);
                lower_ts_expr(&cm.expression, env, current_method, ctx, binder, cp_count, out);
            }
            oxc_ast::ast::ChainElement::TSNonNullExpression(nn) => {
                lower_ts_expr(&nn.expression, env, current_method, ctx, binder, cp_count, out);
            }
            _ => {}
        },
        Expression::LogicalExpression(le) => {
            lower_ts_expr(&le.left, env, current_method, ctx, binder, cp_count, out);
            lower_ts_expr(&le.right, env, current_method, ctx, binder, cp_count, out);
        }
        Expression::ConditionalExpression(ce) => {
            lower_ts_expr(&ce.test, env, current_method, ctx, binder, cp_count, out);
            lower_ts_expr(&ce.consequent, env, current_method, ctx, binder, cp_count, out);
            lower_ts_expr(&ce.alternate, env, current_method, ctx, binder, cp_count, out);
        }
        Expression::SequenceExpression(se) => {
            for e in &se.expressions {
                lower_ts_expr(e, env, current_method, ctx, binder, cp_count, out);
            }
        }
        Expression::TSAsExpression(a) => {
            lower_ts_expr(&a.expression, env, current_method, ctx, binder, cp_count, out);
        }
        Expression::TSNonNullExpression(n) => {
            lower_ts_expr(&n.expression, env, current_method, ctx, binder, cp_count, out);
        }
        Expression::TSSatisfiesExpression(s) => {
            lower_ts_expr(&s.expression, env, current_method, ctx, binder, cp_count, out);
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

fn lower_ts_settlement_cb<'a>(
    arg_expr: &'a Expression<'a>,
    env: &TsLowerEnv<'_, '_>,
    current_method: Option<&str>,
    ctx: &mut TsTryCtx<'a>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
) {
    let cb = ts_local_callback(arg_expr).or_else(|| {
        if let Expression::Identifier(id) = arg_expr {
            ctx.local_callbacks.get(id.name.as_str()).map(|c| match c {
                LocalTsCallback::Stmts(s) => LocalTsCallback::Stmts(s),
                LocalTsCallback::Expr(e) => LocalTsCallback::Expr(e),
            })
        } else {
            None
        }
    });
    let Some(cb) = cb else { return };
    let mut cb_stmts = Vec::new();
    let mut dummy_cp = *cp_count;
    let prev_cleanup = ctx.in_cleanup;
    ctx.in_cleanup = true;
    match cb {
        LocalTsCallback::Stmts(s) => {
            lower_ts_stmts(s, env, current_method, ctx, binder, &mut dummy_cp, &mut cb_stmts);
        }
        LocalTsCallback::Expr(e) => {
            lower_ts_expr(e, env, current_method, ctx, binder, &mut dummy_cp, &mut cb_stmts);
        }
    }
    ctx.in_cleanup = prev_cleanup;
    if !cb_stmts.is_empty() {
        ctx.deferred_settlements.extend(cb_stmts);
    }
}

fn lower_ts_call<'a>(
    ce: &'a CallExpression<'a>,
    env: &TsLowerEnv<'_, '_>,
    current_method: Option<&str>,
    ctx: &mut TsTryCtx<'a>,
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
            // Promise settlement chaining: `.finally(cb)` and symmetric `.then(settled, settled)`
            if mname == "finally" {
                lower_ts_expr(mem.object(), env, current_method, ctx, binder, cp_count, out);
                if let Some(cb_arg) = ce.arguments.first().and_then(|a| a.as_expression()) {
                    lower_ts_settlement_cb(cb_arg, env, current_method, ctx, binder, cp_count);
                }
                return;
            }
            if mname == "then" {
                lower_ts_expr(mem.object(), env, current_method, ctx, binder, cp_count, out);
                if let (Some(ok_arg), Some(err_arg)) = (
                    ce.arguments.first().and_then(|a| a.as_expression()),
                    ce.arguments.get(1).and_then(|a| a.as_expression()),
                ) && let (Expression::Identifier(id1), Expression::Identifier(id2)) =
                    (ok_arg, err_arg)
                    && id1.name == id2.name
                {
                    lower_ts_settlement_cb(ok_arg, env, current_method, ctx, binder, cp_count);
                    return;
                }
                return;
            }
            if mname == "catch" {
                lower_ts_expr(mem.object(), env, current_method, ctx, binder, cp_count, out);
                return;
            }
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
                inline_helper_stmts(helper_stmts, binder, cp_count, out);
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
                        | "stop"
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
            } else {
                // Recurse on chained receiver expressions like `a().b()`
                lower_ts_expr(mem.object(), env, current_method, ctx, binder, cp_count, out);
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
            if is_eq || is_ne {
                let lhs_fld = ts_expr_this_prop(&be.left).and_then(|fname| {
                    field_map.get(&fname).or_else(|| {
                        getters
                            .get(&fname)
                            .and_then(|g| ts_expr_this_prop(g))
                            .and_then(|bf| field_map.get(&bf))
                    })
                });
                if let Some(fld) = lhs_fld
                    && let Some(val) = ts_rhs_for_field(&be.right, fld)
                {
                    return match &fld.domain {
                        ExtractedFieldDomain::Enum { .. } => {
                            if is_eq {
                                Some(AbsCond::FieldEnumEq {
                                    ilvm_field: fld.ilvm_name.clone(),
                                    variant: val,
                                })
                            } else {
                                Some(AbsCond::FieldEnumNe {
                                    ilvm_field: fld.ilvm_name.clone(),
                                    variant: val,
                                })
                            }
                        }
                        _ => {
                            let b = val == "true";
                            Some(AbsCond::FieldBool {
                                ilvm_field: fld.ilvm_name.clone(),
                                expected: if is_eq { b } else { !b },
                            })
                        }
                    };
                }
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
        ExtractedFieldDomain::Enum {
            enum_name,
            variants,
        } => match_ts_enum_expr_variant(expr, enum_name, variants),
    }
}

#[allow(clippy::too_many_arguments)]
fn extract_ts_closure_unit_fsm(
    src: &str,
    program_stmts: &[Statement<'_>],
    matrix: &TypeStateMatrix,
    unit: &crate::ts_closure::TopLevelUnit<'_>,
    workspace_enums: &BTreeMap<String, Vec<String>>,
    ts_object_schemas: &BTreeMap<String, String>,
    used_enums: BTreeMap<String, Vec<String>>,
    mut fields: Vec<ExtractedField>,
    field_map: BTreeMap<String, ExtractedField>,
    matrix_methods: &BTreeMap<&str, &crate::model::MethodFieldSummary>,
) -> Result<ExtractedFsm, String> {
    let slots = collect_closure_slots(unit.stmts, src, workspace_enums, true);
    let mut setter_to_slot: BTreeMap<String, String> = BTreeMap::new();
    for (sname, slot) in &slots {
        if let Some(ref setter) = slot.setter_name {
            setter_to_slot.insert(setter.clone(), sname.clone());
        }
        if slot.bool_initial_true
            && let Some(ef) = fields.iter_mut().find(|f| f.source_name == *sname)
        {
            ef.init_expr = "true".to_string();
        }
    }

    let line_starts: Vec<u32> = std::iter::once(0u32)
        .chain(
            src.bytes()
                .enumerate()
                .filter_map(|(i, b)| (b == b'\n').then_some((i + 1) as u32)),
        )
        .collect();
    let line_of = |off: u32| -> usize {
        match line_starts.binary_search(&off) {
            Ok(i) => i + 1,
            Err(i) => i.max(1),
        }
    };

    // Collect nested transitions using our shared closure transition collector
    // Tuple: (name, line, is_async, is_reentrant_effect_cleanup, is_terminal_cleanup, body_stmts)
    let mut raw_transitions: Vec<ClosureTransitionSlice<'_>> = Vec::new();
    collect_closure_transition_slices(unit.stmts, &line_of, &mut raw_transitions);

    let mut flows = Vec::new();
    let mut has_teardown = false;
    let mut used_flow_names = BTreeSet::new();

    for (tname, tline, is_async, is_reentrant_cleanup, is_terminal_cleanup, body_stmts) in
        raw_transitions
    {
        let mut binder = ExtCondBinder::new();
        let mut cp_count = 0usize;
        let mut abs_body = Vec::new();
        let mut ctx = TsTryCtx::default();
        lower_closure_stmts(
            body_stmts,
            src,
            &slots,
            &setter_to_slot,
            &field_map,
            &mut ctx,
            &mut binder,
            &mut cp_count,
            &mut abs_body,
        );
        if !ctx.deferred_settlements.is_empty() && !ends_with_terminal_return(&abs_body) {
            abs_body.append(&mut ctx.deferred_settlements);
        }
        let abs_body = prune_noop_stmts(abs_body);
        if !has_effect_or_assign(&abs_body) {
            continue;
        }
        let meta = matrix_methods.get(tname.as_str()).copied();
        // React `useEffect`/`useLayoutEffect`/`useIsomorphicLayoutEffect` and Vue `watch`/`watchEffect`
        // cleanups are re-entrant cycle resets (invoked repeatedly on dependency updates), whereas
        // `onScopeDispose`/`onUnmounted` are irreversible unmount teardowns.
        let is_teardown = if is_reentrant_cleanup {
            false
        } else {
            is_terminal_cleanup
                || meta
                    .map(|m| m.is_teardown)
                    .unwrap_or_else(|| is_structural_teardown_body(&abs_body, &fields))
        };
        if is_teardown {
            has_teardown = true;
        }
        let ext_params = retain_used_ext_params(&abs_body, binder.params);
        let base_flow = if is_teardown {
            format!("teardown_{}", sanitize_lower_ident(&tname, "t"))
        } else {
            sanitize_lower_ident(&tname, "t")
        };
        let mut ilvm_name = base_flow;
        let mut suffix = 2usize;
        while !used_flow_names.insert(ilvm_name.clone()) {
            ilvm_name = format!("{}_{suffix}", sanitize_lower_ident(&tname, "t"));
            suffix += 1;
        }
        flows.push(ExtractedFlow {
            source_name: tname,
            ilvm_name,
            line: tline,
            is_async,
            is_teardown,
            is_drop: false,
            is_mut_self: true,
            consumes_self: false,
            consumes_self_terminally: false,
            returns_result: false,
            params: Vec::new(),
            ext_params,
            body: abs_body,
        });
    }

    let mut user_invariants = Vec::new();
    let mut user_liveness = Vec::new();
    let mut used_inv_ids = BTreeSet::new();
    let mut seen_inv_exprs = BTreeSet::new();
    let mut inv_seq = 1usize;
    let mut live_seq = 1usize;
    let u_start = byte_offset_to_line(src, unit.start_offset as usize);
    let u_end = byte_offset_to_line(src, unit.end_offset as usize).max(u_start);
    collect_annotation_invariants(
        src,
        &[(u_start, u_end)],
        &fields,
        &used_enums,
        has_teardown,
        false,
        &mut inv_seq,
        &mut live_seq,
        &mut used_inv_ids,
        &mut seen_inv_exprs,
        &mut user_invariants,
        &mut user_liveness,
    )?;

    let factory_params =
        find_ts_top_level_fn_params(program_stmts, &matrix.type_name, src, ts_object_schemas);
    let factory_default_ok = factory_params.iter().all(|p| p.has_default);

    flows.truncate(MAX_FLOWS_PER_TYPE);
    Ok(ExtractedFsm {
        file: matrix.file.clone(),
        line: matrix.line,
        language: Language::TypeScript,
        type_name: matrix.type_name.clone(),
        module_name: to_snake_module(&matrix.type_name),
        enums: used_enums,
        fields,
        has_teardown,
        ctor_name: Some("ts_factory".to_string()),
        ctor_params: factory_params,
        is_default_constructible: factory_default_ok,
        flows,
        user_invariants,
        user_liveness,
        adopted_fields: BTreeSet::new(),
        overwritten_presence_fields: BTreeSet::new(),
        ilvm_source: String::new(),
    })
}

type ClosureTransitionSlice<'a> = (String, usize, bool, bool, bool, &'a [Statement<'a>]);

fn collect_closure_transition_slices<'a>(
    stmts: &'a [Statement<'a>],
    line_of: &dyn Fn(u32) -> usize,
    out: &mut Vec<ClosureTransitionSlice<'a>>,
) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(body) = &f.body
                {
                    out.push((
                        id.name.as_str().to_string(),
                        line_of(f.span.start),
                        f.r#async,
                        false,
                        false,
                        &body.statements,
                    ));
                }
            }
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let oxc_ast::ast::BindingPattern::BindingIdentifier(bi) = &decl.id
                        && let Some(init) = &decl.init
                        && let Some((is_async, sp, body_stmts)) = closure_fn_body_slice(init)
                    {
                        out.push((
                            bi.name.as_str().to_string(),
                            line_of(sp),
                            is_async,
                            false,
                            false,
                            body_stmts,
                        ));
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = &es.expression
                    && let Some(hname) = match &call.callee {
                        Expression::Identifier(id) => Some(id.name.as_str()),
                        Expression::StaticMemberExpression(sm) => Some(sm.property.name.as_str()),
                        _ => None,
                    }
                {
                    if matches!(
                        hname,
                        "useEffect"
                            | "useLayoutEffect"
                            | "useIsomorphicLayoutEffect"
                            | "watch"
                            | "watchEffect"
                    ) {
                        let cb_arg = if hname == "watch" {
                            call.arguments.get(1)
                        } else {
                            call.arguments.first()
                        };
                        if let Some(cb) = cb_arg.and_then(|a| a.as_expression())
                            && let Some((is_async, sp, body_stmts)) = closure_fn_body_slice(cb)
                        {
                            let line = line_of(sp);
                            out.push((
                                format!("{hname}_L{line}"),
                                line,
                                is_async,
                                false,
                                false,
                                body_stmts,
                            ));
                            for s in body_stmts {
                                if let Statement::ReturnStatement(r) = s
                                    && let Some(arg) = &r.argument
                                    && let Some((ca, csp, cstmts)) = closure_fn_body_slice(arg)
                                {
                                    let cline = line_of(csp);
                                    out.push((
                                        format!("{hname}_cleanup_L{cline}"),
                                        cline,
                                        ca,
                                        true,
                                        false,
                                        cstmts,
                                    ));
                                }
                            }
                        }
                    } else if matches!(hname, "onScopeDispose" | "onUnmounted" | "onBeforeUnmount")
                        && let Some(cb) = call.arguments.first().and_then(|a| a.as_expression())
                        && let Some((is_async, sp, body_stmts)) = closure_fn_body_slice(cb)
                    {
                        let line = line_of(sp);
                        out.push((
                            format!("{hname}_cleanup_L{line}"),
                            line,
                            is_async,
                            false,
                            true,
                            body_stmts,
                        ));
                    }
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(Expression::ObjectExpression(oe)) = &ret.argument {
                    for prop in &oe.properties {
                        if let oxc_ast::ast::ObjectPropertyKind::ObjectProperty(op) = prop
                            && let oxc_ast::ast::PropertyKey::StaticIdentifier(id) = &op.key
                            && let Some((is_async, sp, body_stmts)) = closure_fn_body_slice(&op.value)
                        {
                            out.push((
                                id.name.as_str().to_string(),
                                line_of(sp),
                                is_async,
                                false,
                                false,
                                body_stmts,
                            ));
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn closure_fn_body_slice<'a>(expr: &'a Expression<'a>) -> Option<(bool, u32, &'a [Statement<'a>])> {
    match expr {
        Expression::ParenthesizedExpression(p) => closure_fn_body_slice(&p.expression),
        Expression::TSAsExpression(a) => closure_fn_body_slice(&a.expression),
        Expression::ArrowFunctionExpression(af) => match &af.body {
            oxc_ast::ast::ArrowFunctionBody::FunctionBody(fb) => {
                Some((af.r#async, af.span.start, &fb.statements))
            }
            _ => None,
        },
        Expression::FunctionExpression(fe) => fe
            .body
            .as_ref()
            .map(|fb| (fe.r#async, fe.span.start, fb.statements.as_slice())),
        Expression::CallExpression(call) => {
            let cname = match &call.callee {
                Expression::Identifier(id) => Some(id.name.as_str()),
                Expression::StaticMemberExpression(sm) => Some(sm.property.name.as_str()),
                _ => None,
            };
            if matches!(cname, Some("useCallback" | "useMemo"))
                && let Some(first) = call.arguments.first().and_then(|a| a.as_expression())
            {
                return closure_fn_body_slice(first);
            }
            None
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_closure_stmts<'a>(
    stmts: &'a [Statement<'a>],
    src: &str,
    slots: &BTreeMap<String, ClosureSlot>,
    setter_to_slot: &BTreeMap<String, String>,
    field_map: &BTreeMap<String, ExtractedField>,
    ctx: &mut TsTryCtx<'a>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    for stmt in stmts {
        if out.len() >= MAX_INLINED_STMTS {
            break;
        }
        match stmt {
            Statement::BlockStatement(b) => lower_closure_stmts(
                &b.body,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            ),
            Statement::ExpressionStatement(es) => lower_closure_expr(
                &es.expression,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            ),
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init {
                        if let oxc_ast::ast::BindingPattern::BindingIdentifier(id) = &decl.id
                            && let Some(cb) = ts_local_callback(init)
                        {
                            ctx.local_callbacks.insert(id.name.to_string(), cb);
                            continue;
                        }
                        lower_closure_expr(
                            init,
                            src,
                            slots,
                            setter_to_slot,
                            field_map,
                            ctx,
                            binder,
                            cp_count,
                            out,
                        );
                    }
                }
            }
            Statement::IfStatement(ifs) => {
                let mut then_body = Vec::new();
                let then_mark = ctx.deferred_settlements.len();
                lower_closure_stmts(
                    std::slice::from_ref(&ifs.consequent),
                    src,
                    slots,
                    setter_to_slot,
                    field_map,
                    ctx,
                    binder,
                    cp_count,
                    &mut then_body,
                );
                if ctx.deferred_settlements.len() > then_mark {
                    let branch_deferred: Vec<AbsStmt> =
                        ctx.deferred_settlements.drain(then_mark..).collect();
                    if !ends_with_terminal_return(&then_body) {
                        then_body.extend(branch_deferred);
                    }
                }
                let mut else_body = Vec::new();
                if let Some(alt) = &ifs.alternate {
                    let else_mark = ctx.deferred_settlements.len();
                    lower_closure_stmts(
                        std::slice::from_ref(alt),
                        src,
                        slots,
                        setter_to_slot,
                        field_map,
                        ctx,
                        binder,
                        cp_count,
                        &mut else_body,
                    );
                    if ctx.deferred_settlements.len() > else_mark {
                        let branch_deferred: Vec<AbsStmt> =
                            ctx.deferred_settlements.drain(else_mark..).collect();
                        if !ends_with_terminal_return(&else_body) {
                            else_body.extend(branch_deferred);
                        }
                    }
                }
                if then_body.is_empty() && else_body.is_empty() {
                    continue;
                }
                if ctx.in_cleanup
                    && is_closure_identity_cleanup_guard(
                        &ifs.test,
                        slots,
                        field_map,
                        &then_body,
                        &else_body,
                    )
                {
                    out.extend(then_body);
                    continue;
                }
                if let Some(c) = extract_closure_cond(&ifs.test, src, slots, field_map, binder) {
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
                    let mut dummy = *cp_count;
                    let prev_cleanup = ctx.in_cleanup;
                    ctx.in_cleanup = true;
                    lower_closure_stmts(
                        &fin.body,
                        src,
                        slots,
                        setter_to_slot,
                        field_map,
                        ctx,
                        binder,
                        &mut dummy,
                        &mut fin_stmts,
                    );
                    ctx.in_cleanup = prev_cleanup;
                }
                let mut catch_stmts = Vec::new();
                if let Some(h) = &ts.handler {
                    let mut dummy = *cp_count;
                    lower_closure_stmts(
                        &h.body.body,
                        src,
                        slots,
                        setter_to_slot,
                        field_map,
                        ctx,
                        binder,
                        &mut dummy,
                        &mut catch_stmts,
                    );
                }
                if !fin_stmts.is_empty() {
                    ctx.finally_stack.push(fin_stmts.clone());
                }
                if !catch_stmts.is_empty() {
                    ctx.catch_stack.push(catch_stmts);
                }
                lower_closure_stmts(
                    &ts.block.body,
                    src,
                    slots,
                    setter_to_slot,
                    field_map,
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
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    lower_closure_expr(
                        arg,
                        src,
                        slots,
                        setter_to_slot,
                        field_map,
                        ctx,
                        binder,
                        cp_count,
                        out,
                    );
                }
                for f in ctx.finally_stack.iter().rev() {
                    out.extend(f.clone());
                }
                out.extend(ctx.deferred_settlements.clone());
                out.push(AbsStmt::ReturnOk);
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_closure_settlement_cb<'a>(
    arg_expr: &'a Expression<'a>,
    src: &str,
    slots: &BTreeMap<String, ClosureSlot>,
    setter_to_slot: &BTreeMap<String, String>,
    field_map: &BTreeMap<String, ExtractedField>,
    ctx: &mut TsTryCtx<'a>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
) {
    let cb = ts_local_callback(arg_expr).or_else(|| {
        if let Expression::Identifier(id) = arg_expr {
            ctx.local_callbacks.get(id.name.as_str()).map(|c| match c {
                LocalTsCallback::Stmts(s) => LocalTsCallback::Stmts(s),
                LocalTsCallback::Expr(e) => LocalTsCallback::Expr(e),
            })
        } else {
            None
        }
    });
    let Some(cb) = cb else { return };
    let mut cb_stmts = Vec::new();
    let mut dummy_cp = *cp_count;
    let prev_cleanup = ctx.in_cleanup;
    ctx.in_cleanup = true;
    match cb {
        LocalTsCallback::Stmts(s) => {
            lower_closure_stmts(
                s,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                &mut dummy_cp,
                &mut cb_stmts,
            );
        }
        LocalTsCallback::Expr(e) => {
            lower_closure_expr(
                e,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                &mut dummy_cp,
                &mut cb_stmts,
            );
        }
    }
    ctx.in_cleanup = prev_cleanup;
    if !cb_stmts.is_empty() {
        ctx.deferred_settlements.extend(cb_stmts);
    }
}

#[allow(clippy::too_many_arguments, clippy::only_used_in_recursion)]
fn lower_closure_expr<'a>(
    expr: &'a Expression<'a>,
    src: &str,
    slots: &BTreeMap<String, ClosureSlot>,
    setter_to_slot: &BTreeMap<String, String>,
    field_map: &BTreeMap<String, ExtractedField>,
    ctx: &mut TsTryCtx<'a>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    match expr {
        Expression::AssignmentExpression(ae) => {
            lower_closure_expr(
                &ae.right,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
            let slot_name = match &ae.left {
                AssignmentTarget::AssignmentTargetIdentifier(id)
                    if slots.get(id.name.as_str()).is_some_and(|s| s.box_prop.is_none()) =>
                {
                    Some(id.name.as_str().to_string())
                }
                AssignmentTarget::StaticMemberExpression(sm) => {
                    if let Expression::Identifier(id) = &sm.object
                        && slots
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
            if let Some(sname) = slot_name
                && let Some(fld) = field_map.get(&sname)
                && let Some(val) = ts_rhs_for_field(&ae.right, fld)
            {
                out.push(AbsStmt::Assign {
                    ilvm_field: fld.ilvm_name.clone(),
                    expr: val,
                });
            }
        }
        Expression::AwaitExpression(aw) => {
            lower_closure_expr(
                &aw.argument,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
            if *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                *cp_count += 1;
                let line = byte_offset_to_line(src, aw.span.start as usize);
                out.push(AbsStmt::IoCheckpoint {
                    line,
                    reason: "await".to_string(),
                    on_error: ctx.error_cleanup(),
                    on_cancel: ctx.cancel_cleanup(),
                });
            }
        }
        Expression::UnaryExpression(ue) => {
            lower_closure_expr(
                &ue.argument,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
        }
        Expression::ParenthesizedExpression(pe) => {
            lower_closure_expr(
                &pe.expression,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
        }
        Expression::TSAsExpression(a) => {
            lower_closure_expr(
                &a.expression,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
        }
        Expression::TSNonNullExpression(n) => {
            lower_closure_expr(
                &n.expression,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
        }
        Expression::TSSatisfiesExpression(s) => {
            lower_closure_expr(
                &s.expression,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
        }
        Expression::LogicalExpression(le) => {
            lower_closure_expr(
                &le.left,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
            lower_closure_expr(
                &le.right,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
        }
        Expression::ConditionalExpression(ce) => {
            lower_closure_expr(
                &ce.test,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
            lower_closure_expr(
                &ce.consequent,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
            lower_closure_expr(
                &ce.alternate,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
        }
        Expression::ChainExpression(ce) => match &ce.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                lower_closure_call(
                    call,
                    src,
                    slots,
                    setter_to_slot,
                    field_map,
                    ctx,
                    binder,
                    cp_count,
                    out,
                );
            }
            oxc_ast::ast::ChainElement::StaticMemberExpression(sm) => {
                lower_closure_expr(
                    &sm.object,
                    src,
                    slots,
                    setter_to_slot,
                    field_map,
                    ctx,
                    binder,
                    cp_count,
                    out,
                );
            }
            _ => {}
        },
        Expression::CallExpression(call) => {
            lower_closure_call(
                call,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_closure_call<'a>(
    call: &'a CallExpression<'a>,
    src: &str,
    slots: &BTreeMap<String, ClosureSlot>,
    setter_to_slot: &BTreeMap<String, String>,
    field_map: &BTreeMap<String, ExtractedField>,
    ctx: &mut TsTryCtx<'a>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    if let Expression::Identifier(id) = &call.callee {
        let name = id.name.as_str();
        if matches!(name, "clearTimeout" | "clearInterval" | "cancelAnimationFrame") {
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression()
                    && let Some(sname) = extract_closure_slot_read(e, slots)
                    && let Some(fld) = field_map.get(&sname)
                {
                    out.push(AbsStmt::Assign {
                        ilvm_field: fld.ilvm_name.clone(),
                        expr: "false".to_string(),
                    });
                }
            }
            return;
        } else if let Some(sname) = setter_to_slot.get(name)
            && let Some(fld) = field_map.get(sname)
            && let Some(first) = call.arguments.first().and_then(|a| a.as_expression())
            && let Some(val) = ts_rhs_for_field(first, fld)
        {
            out.push(AbsStmt::Assign {
                ilvm_field: fld.ilvm_name.clone(),
                expr: val,
            });
            return;
        }
    } else if let Expression::StaticMemberExpression(sm) = &call.callee {
        let mname = sm.property.name.as_str();
        if mname == "finally" {
            lower_closure_expr(
                &sm.object,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
            if let Some(cb_arg) = call.arguments.first().and_then(|a| a.as_expression()) {
                lower_closure_settlement_cb(
                    cb_arg,
                    src,
                    slots,
                    setter_to_slot,
                    field_map,
                    ctx,
                    binder,
                    cp_count,
                );
            }
            return;
        }
        if mname == "then" {
            lower_closure_expr(
                &sm.object,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
            if let (Some(ok_arg), Some(err_arg)) = (
                call.arguments.first().and_then(|a| a.as_expression()),
                call.arguments.get(1).and_then(|a| a.as_expression()),
            ) && let (Expression::Identifier(id1), Expression::Identifier(id2)) = (ok_arg, err_arg)
                && id1.name == id2.name
            {
                lower_closure_settlement_cb(
                    ok_arg,
                    src,
                    slots,
                    setter_to_slot,
                    field_map,
                    ctx,
                    binder,
                    cp_count,
                );
            }
            return;
        }
        if mname == "catch" {
            lower_closure_expr(
                &sm.object,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
            return;
        }
        if let Some(sname) = extract_closure_slot_read(&sm.object, slots)
            && let Some(fld) = field_map.get(&sname)
        {
            match mname {
                "set" | "add" | "push" => {
                    out.push(AbsStmt::Assign {
                        ilvm_field: fld.ilvm_name.clone(),
                        expr: "true".to_string(),
                    });
                }
                "clear" | "abort" | "close" | "cancel" | "dispose" | "disconnect" | "delete"
                | "stop" => {
                    out.push(AbsStmt::Assign {
                        ilvm_field: fld.ilvm_name.clone(),
                        expr: "false".to_string(),
                    });
                }
                _ => {}
            }
        } else {
            lower_closure_expr(
                &sm.object,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
        }
    }
    for arg in &call.arguments {
        if let Some(e) = arg.as_expression() {
            lower_closure_expr(
                e,
                src,
                slots,
                setter_to_slot,
                field_map,
                ctx,
                binder,
                cp_count,
                out,
            );
        }
    }
}

fn extract_closure_slot_read(
    expr: &Expression<'_>,
    slots: &BTreeMap<String, ClosureSlot>,
) -> Option<String> {
    match expr {
        Expression::Identifier(id)
            if slots.get(id.name.as_str()).is_some_and(|s| s.box_prop.is_none()) =>
        {
            Some(id.name.as_str().to_string())
        }
        Expression::StaticMemberExpression(sm) => {
            if let Expression::Identifier(id) = &sm.object
                && slots
                    .get(id.name.as_str())
                    .is_some_and(|s| s.box_prop == Some(sm.property.name.as_str()))
            {
                Some(id.name.as_str().to_string())
            } else {
                None
            }
        }
        Expression::ParenthesizedExpression(p) => extract_closure_slot_read(&p.expression, slots),
        Expression::TSNonNullExpression(n) => extract_closure_slot_read(&n.expression, slots),
        _ => None,
    }
}

fn extract_closure_cond(
    expr: &Expression<'_>,
    src: &str,
    slots: &BTreeMap<String, ClosureSlot>,
    field_map: &BTreeMap<String, ExtractedField>,
    binder: &mut ExtCondBinder,
) -> Option<AbsCond> {
    match expr {
        Expression::ParenthesizedExpression(p) => {
            extract_closure_cond(&p.expression, src, slots, field_map, binder)
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            let inner = extract_closure_cond(&u.argument, src, slots, field_map, binder)?;
            Some(AbsCond::Not(Box::new(inner)))
        }
        Expression::LogicalExpression(le) => {
            let l = extract_closure_cond(&le.left, src, slots, field_map, binder)?;
            let r = extract_closure_cond(&le.right, src, slots, field_map, binder)?;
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
                && let Some(sname) = extract_closure_slot_read(&be.left, slots)
                && let Some(fld) = field_map.get(&sname)
                && let Some(val) = ts_rhs_for_field(&be.right, fld)
            {
                return match &fld.domain {
                    ExtractedFieldDomain::Enum { .. } => {
                        if is_eq {
                            Some(AbsCond::FieldEnumEq {
                                ilvm_field: fld.ilvm_name.clone(),
                                variant: val,
                            })
                        } else {
                            Some(AbsCond::FieldEnumNe {
                                ilvm_field: fld.ilvm_name.clone(),
                                variant: val,
                            })
                        }
                    }
                    _ => {
                        let b = val == "true";
                        Some(AbsCond::FieldBool {
                            ilvm_field: fld.ilvm_name.clone(),
                            expected: if is_eq { b } else { !b },
                        })
                    }
                };
            }
            let span = oxc_span::GetSpan::span(expr);
            let slice = src
                .get(span.start as usize..span.end as usize)
                .unwrap_or("ext");
            binder.bind(slice.to_string())
        }
        _ => {
            if let Some(sname) = extract_closure_slot_read(expr, slots)
                && let Some(fld) = field_map.get(&sname)
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: true,
                });
            }
            let span = oxc_span::GetSpan::span(expr);
            let slice = src
                .get(span.start as usize..span.end as usize)
                .unwrap_or("ext");
            binder.bind(slice.to_string())
        }
    }
}

fn to_pascal_ident(s: &str) -> String {
    let mut out = String::new();
    let mut cap = true;
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() {
            if cap {
                out.push(ch.to_ascii_uppercase());
                cap = false;
            } else {
                out.push(ch);
            }
        } else {
            cap = true;
        }
    }
    if out.is_empty() {
        "State".to_string()
    } else {
        out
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
                consumes_self_terminally: false,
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
        let mut user_liveness: Vec<ExtractedLiveness> = Vec::new();
        let mut used_inv_ids: BTreeSet<String> = BTreeSet::new();
        let mut seen_inv_exprs: BTreeSet<String> = BTreeSet::new();
        let mut inv_seq = 1usize;
        let mut live_seq = 1usize;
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
            &mut live_seq,
            &mut used_inv_ids,
            &mut seen_inv_exprs,
            &mut user_invariants,
            &mut user_liveness,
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
        for lv in &user_liveness {
            if let Some(trig) = &lv.trigger {
                collect_ident_tokens(trig, &mut py_ref_fields);
            }
            collect_ident_tokens(&lv.goal, &mut py_ref_fields);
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
            user_liveness,
            adopted_fields: BTreeSet::new(),
            overwritten_presence_fields: BTreeSet::new(),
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
        user_liveness: Vec::new(),
        adopted_fields: BTreeSet::new(),
        overwritten_presence_fields: BTreeSet::new(),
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
/// `ExternalParam` names through the caller's `ExtCondBinder`, enforcing `MAX_CHECKPOINTS_PER_FLOW`
/// and `MAX_INLINED_STMTS` to prevent exponential 2-hop IR blowup, and stripping void `ReturnOk`
/// statements so the helper never returns early from the caller.
fn inline_helper_stmts(
    stmts: &[AbsStmt],
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    let mut budget = MAX_INLINED_STMTS;
    inline_helper_stmts_bounded(stmts, binder, cp_count, &mut budget, out);
}

fn inline_helper_stmts_bounded(
    stmts: &[AbsStmt],
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    budget: &mut usize,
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
        if *budget == 0 {
            break;
        }
        match st {
            AbsStmt::Assign { .. } => {
                *budget -= 1;
                out.push(st.clone());
            }
            AbsStmt::IoCheckpoint { .. } => {
                if *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                    *cp_count += 1;
                    *budget -= 1;
                    out.push(st.clone());
                }
            }
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let mut tb = Vec::new();
                inline_helper_stmts_bounded(then_body, binder, cp_count, budget, &mut tb);
                let mut eb = Vec::new();
                inline_helper_stmts_bounded(else_body, binder, cp_count, budget, &mut eb);
                if tb.is_empty() && eb.is_empty() {
                    continue;
                }
                if *budget == 0 {
                    break;
                }
                *budget -= 1;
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
                if then_body.is_empty() && else_body.is_empty() {
                    continue;
                }
                let cond = extract_py_cond_with_props(
                    &ifs.test,
                    env.src,
                    env.field_map,
                    env.properties,
                    binder,
                    0,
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
                    inline_helper_stmts(helper_stmts, binder, cp_count, out);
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
        PyExpr::Attribute(a) => {
            matches!(a.attr.as_str(), "BaseException" | "CancelledError")
                || (a.attr.as_str() == "Cancelled"
                    && matches!(a.value.as_ref(), PyExpr::Name(v) if v.id.as_str() == "trio"))
        }
        PyExpr::Call(c) => match c.func.as_ref() {
            PyExpr::Name(n) => n.id.as_str() == "get_cancelled_exc_class",
            PyExpr::Attribute(a) => a.attr.as_str() == "get_cancelled_exc_class",
            _ => false,
        },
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

fn has_field_assign(stmts: &[AbsStmt]) -> bool {
    stmts.iter().any(|s| match s {
        AbsStmt::Assign { .. } => true,
        AbsStmt::If {
            then_body,
            else_body,
            ..
        } => has_field_assign(then_body) || has_field_assign(else_body),
        AbsStmt::IoCheckpoint {
            on_error,
            on_cancel,
            ..
        } => has_field_assign(on_error) || has_field_assign(on_cancel),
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
                let mut then_seen_io = *seen_io;
                let mut then_set = *set_before_io;
                let mut then_cleared = false;
                let mut then_last = *last_val;
                scan_ok_path_field_lifecycle(
                    then_body,
                    field,
                    &mut then_seen_io,
                    &mut then_set,
                    &mut then_cleared,
                    &mut then_last,
                );
                let mut else_seen_io = *seen_io;
                let mut else_set = *set_before_io;
                let mut else_cleared = false;
                let mut else_last = *last_val;
                scan_ok_path_field_lifecycle(
                    else_body,
                    field,
                    &mut else_seen_io,
                    &mut else_set,
                    &mut else_cleared,
                    &mut else_last,
                );
                *seen_io = then_seen_io || else_seen_io;
                *set_before_io = then_set || else_set;
                if then_cleared && else_cleared {
                    *cleared_after_io = true;
                }
                if then_last == Some("true") || else_last == Some("true") {
                    *last_val = Some("true");
                } else if then_last == Some("false") && else_last == Some("false") {
                    *last_val = Some("false");
                } else if then_last.is_some() && else_body.is_empty() && *last_val == Some("true")
                {
                    *last_val = Some("true");
                } else if let Some(v) = then_last.or(else_last) {
                    *last_val = Some(v);
                }
            }
            _ => {}
        }
    }
}

pub(crate) fn render_extracted_ilvm(fsm: &ExtractedFsm) -> String {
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
    let has_rust_lifetime_end = fsm.language == Language::Rust
        && fsm
            .flows
            .iter()
            .any(|f| f.is_drop || f.consumes_self_terminally);
    if fsm.has_teardown {
        let _ = writeln!(out, "  ghost torn_down: bool = false,");
    }
    if has_rust_lifetime_end {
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

    // 4. Auto-synthesized Safety Invariants & Formal Cancel-Recovery Liveness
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
        let is_adopted_single_flight = fsm.adopted_fields.contains(&paired_field)
            && !fsm.overwritten_presence_fields.contains(&paired_field);
        if is_adopted_single_flight {
            // Single-flight handle adopted via `get_or_insert` / `get_or_insert_with` across
            // `.await`: NEVER skip verification — prove exact Streett Strong-Fairness recovery
            // (`has_x ~> !has_x`), which fails immediately if any guard or early exit breaks
            // adoption/drain!
            let live_id = format!(
                "LIVE_CANCEL_RECOVERY_{}",
                paired_field.to_ascii_uppercase()
            );
            let _ = writeln!(
                out,
                "eventually strong_fair {live_id} \"Adopted single-flight handle `{paired_field}` must drain back to None under strong fairness after cancel\" {{"
            );
            let _ = writeln!(out, "  {paired_field} ~> !{paired_field}");
            let _ = writeln!(out, "}}\n");
        } else {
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
    }

    // 4b. User-declared (`@ilvm-invariant` / `--invariant`) and sound mined (`assert!` / `debug_assert!`) invariants
    for inv in &fsm.user_invariants {
        let desc = escape_ilvm_str(&inv.description);
        let _ = writeln!(out, "invariant {} \"{desc}\" {{", inv.id);
        let _ = writeln!(out, "  {}", inv.expr);
        let _ = writeln!(out, "}}\n");
    }

    // 4c. User-declared (`@ilvm-eventually`) temporal liveness properties (never skipped; checked via WF/SF Streett)
    for lv in &fsm.user_liveness {
        let desc = escape_ilvm_str(&lv.description);
        let _ = writeln!(out, "eventually {} {} \"{desc}\" {{", lv.fairness, lv.id);
        if let Some(trig) = &lv.trigger {
            let _ = writeln!(out, "  {trig} ~> {}", lv.goal);
        } else {
            let _ = writeln!(out, "  {}", lv.goal);
        }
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
        let req_clause = if has_rust_lifetime_end {
            " requires !dropped"
        } else {
            ""
        };
        let ends_rust_lifetime =
            has_rust_lifetime_end && (flow.is_drop || flow.consumes_self_terminally);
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
            && !ends_rust_lifetime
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
                ends_rust_lifetime,
                &mut mutated_so_far,
                &mut cp_counter,
                &mut out,
            );
            if flow.is_teardown && !ends_with_abs_return(&normalized) {
                let _ = writeln!(out, "  torn_down = true;");
            }
            if ends_rust_lifetime && !ends_with_abs_return(&normalized) {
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
    ends_rust_lifetime: bool,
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
                    ends_rust_lifetime,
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
                        ends_rust_lifetime,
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
                render_inline_arm(on_error, "io_err", ends_rust_lifetime, out);
                let _ = writeln!(out, " }}");
                let _ = write!(out, "{pad}  Ambiguous => {{ ");
                render_inline_arm(on_cancel, "io_cancel", ends_rust_lifetime, out);
                let _ = writeln!(out, " }}");
                let _ = writeln!(out, "{pad}}};");
            }
            AbsStmt::ReturnOk => {
                if is_teardown && *mutated_so_far {
                    let _ = writeln!(out, "{pad}torn_down = true;");
                }
                if ends_rust_lifetime {
                    let _ = writeln!(out, "{pad}dropped = true;");
                }
                let _ = writeln!(out, "{pad}return Ok(());");
            }
            AbsStmt::ReturnErr(msg) => {
                if is_teardown && *mutated_so_far {
                    let _ = writeln!(out, "{pad}torn_down = true;");
                }
                if ends_rust_lifetime {
                    let _ = writeln!(out, "{pad}dropped = true;");
                }
                let _ = writeln!(out, "{pad}return Err(\"{msg}\");");
            }
        }
    }
}

fn render_inline_stmts(
    stmts: &[AbsStmt],
    ends_rust_lifetime: bool,
    out: &mut String,
) -> bool {
    for s in stmts {
        match s {
            AbsStmt::Assign { ilvm_field, expr } => {
                let _ = write!(out, "{ilvm_field} = {expr}; ");
            }
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let _ = write!(out, "if {} {{ ", render_cond(cond));
                let then_ret = render_inline_stmts(then_body, ends_rust_lifetime, out);
                let _ = write!(out, "}} ");
                if !else_body.is_empty() {
                    let _ = write!(out, "else {{ ");
                    let else_ret = render_inline_stmts(else_body, ends_rust_lifetime, out);
                    let _ = write!(out, "}} ");
                    if then_ret && else_ret {
                        return true;
                    }
                }
            }
            AbsStmt::ReturnOk => {
                if ends_rust_lifetime {
                    let _ = write!(out, "dropped = true; ");
                }
                let _ = write!(out, "return Ok(()); ");
                return true;
            }
            AbsStmt::ReturnErr(msg) => {
                if ends_rust_lifetime {
                    let _ = write!(out, "dropped = true; ");
                }
                let _ = write!(out, "return Err(\"{msg}\"); ");
                return true;
            }
            AbsStmt::IoCheckpoint { .. } => {}
        }
    }
    false
}

fn render_inline_arm(
    stmts: &[AbsStmt],
    fallback_err: &str,
    ends_rust_lifetime: bool,
    out: &mut String,
) {
    let has_ret = render_inline_stmts(stmts, ends_rust_lifetime, out);
    if !has_ret {
        if ends_rust_lifetime {
            let _ = write!(out, "dropped = true; ");
        }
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

pub(crate) fn byte_offset_to_line(src: &str, offset: usize) -> usize {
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

/// Extract `@ilvm-invariant` and `@ilvm-eventually` comment directives attached to a type
/// definition's leading comment/decorator block or inside the type/impl spans.
#[allow(clippy::too_many_arguments)]
pub(crate) fn collect_annotation_invariants(
    src: &str,
    line_ranges: &[(usize, usize)],
    fields: &[ExtractedField],
    enums: &BTreeMap<String, Vec<String>>,
    has_teardown: bool,
    has_rust_drop: bool,
    seq: &mut usize,
    live_seq: &mut usize,
    used_ids: &mut BTreeSet<String>,
    seen_exprs: &mut BTreeSet<String>,
    out: &mut Vec<ExtractedInvariant>,
    out_liveness: &mut Vec<ExtractedLiveness>,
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
        if let Some(directive_body) = extract_comment_directive(line_text, "@ilvm-invariant") {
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
            continue;
        }
        if let Some(directive_body) = extract_comment_directive(line_text, "@ilvm-eventually") {
            let lv = parse_and_resolve_user_liveness(
                directive_body,
                live_seq,
                Some(ln),
                fields,
                enums,
                has_teardown,
                has_rust_drop,
                used_ids,
            )
            .map_err(|e| format!("invalid @ilvm-eventually at line {ln}: {e}"))?;
            out_liveness.push(lv);
        }
    }
    Ok(())
}

/// Parse an `@ilvm-eventually` temporal liveness directive:
/// - `[[strong_fair|weak_fair|unfair]] [LIVE_ID ["desc"]]: <trigger> ~> <goal>`
/// - `[[strong_fair|weak_fair|unfair]] [LIVE_ID ["desc"]]: <trigger> => <goal>`
/// - `[[strong_fair|weak_fair|unfair]] [LIVE_ID ["desc"]]: <goal>`
#[allow(clippy::too_many_arguments)]
fn parse_and_resolve_user_liveness(
    raw: &str,
    seq: &mut usize,
    line: Option<usize>,
    fields: &[ExtractedField],
    enums: &BTreeMap<String, Vec<String>>,
    has_teardown: bool,
    has_rust_drop: bool,
    existing_ids: &mut BTreeSet<String>,
) -> Result<ExtractedLiveness, String> {
    let mut rest = raw.trim().trim_end_matches(';').trim();
    if rest.is_empty() {
        return Err("empty liveness expression".to_string());
    }

    let mut fairness = "strong_fair".to_string();
    if let Some(after_lb) = rest.strip_prefix('[')
        && let Some(rb) = after_lb.find(']')
    {
        let mode = after_lb[..rb].trim();
        if matches!(mode, "strong_fair" | "weak_fair" | "unfair") {
            fairness = mode.to_string();
            rest = after_lb[rb + 1..].trim();
        }
    } else {
        for kw in ["strong_fair", "weak_fair", "unfair"] {
            if let Some(after_kw) = rest.strip_prefix(kw)
                && after_kw
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_whitespace() || c == ':')
            {
                fairness = kw.to_string();
                rest = after_kw.trim();
                break;
            }
        }
    }

    let mut custom_id: Option<String> = None;
    let mut custom_desc: Option<String> = None;
    let mut expr_part = rest;

    if let Some(r) = expr_part.strip_prefix(':') {
        expr_part = r.trim();
    } else if let Some(colon_pos) = find_header_colon(expr_part) {
        let header = expr_part[..colon_pos].trim();
        let after = expr_part[colon_pos + 1..].trim();
        if !after.is_empty() {
            if let Some(q1) = header.find('"') {
                let id_part = header[..q1].trim();
                let desc_part = header[q1 + 1..].trim();
                if let Some(desc) = desc_part.strip_suffix('"') {
                    if is_valid_inv_id(id_part) {
                        custom_id = Some(id_part.to_string());
                    }
                    custom_desc = Some(desc.to_string());
                    expr_part = after;
                }
            } else if is_valid_inv_id(header) {
                custom_id = Some(header.to_string());
                expr_part = after;
            }
        }
    }

    let (trigger, goal) = if let Some((lhs, rhs)) = split_top_level_leads_to(expr_part) {
        let trig_norm = normalize_and_validate_invariant_expr(
            lhs,
            fields,
            enums,
            has_teardown,
            has_rust_drop,
        )?;
        let goal_norm = normalize_and_validate_invariant_expr(
            rhs,
            fields,
            enums,
            has_teardown,
            has_rust_drop,
        )?;
        (Some(trig_norm), goal_norm)
    } else {
        let goal_norm = normalize_and_validate_invariant_expr(
            expr_part,
            fields,
            enums,
            has_teardown,
            has_rust_drop,
        )?;
        (None, goal_norm)
    };

    let mut id = custom_id.unwrap_or_else(|| {
        let id = format!("LIVE_USER_{}", *seq);
        *seq += 1;
        id
    });
    let base_id = id.clone();
    let mut suffix = 2usize;
    while !existing_ids.insert(id.clone()) {
        id = format!("{base_id}_{suffix}");
        suffix += 1;
    }

    let description = custom_desc.unwrap_or_else(|| match line {
        Some(ln) => format!("User @ilvm-eventually (line {ln}): {expr_part}"),
        None => format!("User @ilvm-eventually: {expr_part}"),
    });

    Ok(ExtractedLiveness {
        id,
        description,
        fairness,
        trigger,
        goal,
        line,
    })
}

fn split_top_level_leads_to(s: &str) -> Option<(&str, &str)> {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    let mut i = 0usize;
    while i + 1 < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth = depth.saturating_sub(1),
            b'~' if depth == 0 && bytes[i + 1] == b'>' => {
                return Some((s[..i].trim(), s[i + 2..].trim()));
            }
            b'=' if depth == 0 && bytes[i + 1] == b'>' => {
                return Some((s[..i].trim(), s[i + 2..].trim()));
            }
            _ => {}
        }
        i += 1;
    }
    None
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


// ---------------------------------------------------------------------------
// Go AST -> Abstract FSM Extractor (`tree-sitter-go`)
// ---------------------------------------------------------------------------

fn extract_go_fsm(
    all_files: &[(&str, &str)],
    matrix: &TypeStateMatrix,
) -> Result<ExtractedFsm, String> {
    let target_norm = normalize_rel_path(&matrix.file);
    let (_, target_src) = all_files
        .iter()
        .copied()
        .find(|(p, _)| normalize_rel_path(p) == target_norm)
        .ok_or_else(|| format!("source file `{}` not found", matrix.file))?;
    let target_gf = parse_go_file(target_src)
        .map_err(|e| format!("failed to parse Go `{}`: {e}", matrix.file))?;
    let target_pkg = go_package_key(&target_norm, &target_gf.package);

    // Parse all Go files in the same package (supports split-file receiver methods & enums)
    let mut pkg_files: Vec<(String, &str, GoFile)> = Vec::new();
    let mut raw_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for &(p, s) in all_files {
        if !p.ends_with(".go") {
            continue;
        }
        let Ok(gf) = parse_go_file(s) else {
            continue;
        };
        if go_package_key(p, &gf.package) == target_pkg {
            for (en, vars) in &gf.enums {
                let entry = raw_enums.entry(en.clone()).or_default();
                for v in vars {
                    if !entry.contains(v) {
                        entry.push(v.clone());
                    }
                }
            }
            pkg_files.push((normalize_rel_path(p), s, gf));
        }
    }

    // Sanitize Go enum types & variants into valid PascalCase ILVM identifiers
    let mut ilvm_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut go_enum_variant_map: BTreeMap<String, (String, String)> = BTreeMap::new();
    let mut go_enum_name_map: BTreeMap<String, String> = BTreeMap::new();
    for (raw_ename, raw_vars) in &raw_enums {
        if raw_vars.is_empty() {
            continue;
        }
        let ename = sanitize_pascal_ident(raw_ename, "E");
        let mut clean_vars = Vec::new();
        let mut used_v = BTreeSet::new();
        for rv in raw_vars {
            let mut cv = sanitize_pascal_ident(rv, "V");
            let base = cv.clone();
            let mut k = 2usize;
            while !used_v.insert(cv.clone()) {
                cv = format!("{base}{k}");
                k += 1;
            }
            go_enum_variant_map.insert(rv.clone(), (ename.clone(), cv.clone()));
            clean_vars.push(cv);
        }
        go_enum_name_map.insert(raw_ename.clone(), ename.clone());
        ilvm_enums.insert(ename, clean_vars);
    }

    // Find target struct declaration + embedded/wrapper structs
    let mut struct_span: Option<(usize, usize)> = None;
    let mut extra_enum_fields: Vec<(String, String)> = Vec::new();
    let mut embedded_types: Vec<String> = Vec::new();
    let mut wrapper_fields: BTreeSet<String> = BTreeSet::new();
    let mut pkg_struct_names: BTreeSet<String> = BTreeSet::new();
    for (_, _, gf) in &pkg_files {
        for st in &gf.structs {
            pkg_struct_names.insert(st.name.clone());
        }
    }
    for (p, _, gf) in &pkg_files {
        if *p != target_norm {
            continue;
        }
        for st in &gf.structs {
            if st.name != matrix.type_name {
                continue;
            }
            struct_span = Some((st.line, st.end_line));
            for f in &st.fields {
                if let Some(ref fname) = f.name {
                    let base = go_base_type_name(&f.ty);
                    if let Some(ename) = go_enum_name_map.get(&base) {
                        extra_enum_fields.push((fname.clone(), ename.clone()));
                    } else if pkg_struct_names.contains(&base) && base != st.name {
                        wrapper_fields.insert(fname.clone());
                    }
                } else {
                    let base = go_base_type_name(&f.ty);
                    if !base.is_empty() {
                        embedded_types.push(base);
                    }
                }
            }
        }
    }

    let mut fields = build_extracted_fields(&matrix.state_fields, &ilvm_enums, &extra_enum_fields);
    if fields.is_empty() {
        return Err(format!(
            "Go struct `{}` has no extractable finite state fields",
            matrix.type_name
        ));
    }
    let field_map: BTreeMap<String, ExtractedField> = fields
        .iter()
        .map(|f| (f.source_name.clone(), f.clone()))
        .collect();

    let matrix_methods: BTreeMap<&str, &crate::model::MethodFieldSummary> = matrix
        .methods
        .iter()
        .map(|m| (m.method_name.as_str(), m))
        .collect();

    // Find constructor `New<Type>(...)` in package & extract initial field overrides
    let mut ctor_name: Option<String> = None;
    let mut ctor_params: Vec<ExtractedParam> = Vec::new();
    let mut init_overrides: BTreeMap<String, String> = BTreeMap::new();
    let expected_ctor = format!("New{}", matrix.type_name);
    for (_, _, gf) in &pkg_files {
        for func in &gf.funcs {
            if func.receiver.is_some() {
                continue;
            }
            let returns_target = func
                .return_types
                .first()
                .is_some_and(|r| go_base_type_name(r) == matrix.type_name);
            if func.name == expected_ctor || (ctor_name.is_none() && returns_target && func.name.starts_with("New")) {
                ctor_name = Some(func.name.clone());
                ctor_params = func
                    .params
                    .iter()
                    .enumerate()
                    .map(|(idx, p)| ExtractedParam {
                        name: if p.name.is_empty() {
                            format!("arg{idx}")
                        } else {
                            p.name.clone()
                        },
                        ty: p.ty.clone(),
                        has_default: false,
                    })
                    .collect();
                extract_go_ctor_inits(
                    &func.body,
                    &matrix.type_name,
                    &field_map,
                    &go_enum_variant_map,
                    &mut init_overrides,
                );
            }
        }
    }

    // Collect embedded ancestor teardown helpers
    let mut embedded_clears: BTreeMap<String, Vec<AbsStmt>> = BTreeMap::new();
    for emb in &embedded_types {
        for (_, _, gf) in &pkg_files {
            for func in &gf.funcs {
                let Some(ref recv) = func.receiver else {
                    continue;
                };
                if recv.type_name != *emb {
                    continue;
                }
                let rvar = recv.var_name.as_deref().unwrap_or("");
                if rvar.is_empty() {
                    continue;
                }
                let mut binder = ExtCondBinder::new();
                let mut cp_count = 0usize;
                let mut abs = Vec::new();
                let env = GoLowerEnv {
                    recv: rvar,
                    field_map: &field_map,
                    wrapper_fields: &wrapper_fields,
                    enum_variants: &go_enum_variant_map,
                    helpers: &BTreeMap::new(),
                    embedded_clears: &BTreeMap::new(),
                    returns_error: func.return_types.last().is_some_and(|t| t.trim() == "error"),
                };
                lower_go_stmts(&func.body, &env, Some(&func.name), &mut Vec::new(), &mut binder, &mut cp_count, &mut abs);
                let abs = prune_noop_stmts(abs);
                if has_effect_or_assign(&abs) {
                    embedded_clears.insert(func.name.clone(), abs);
                }
            }
        }
    }

    // Gather all receiver methods for `matrix.type_name` across package files
    let mut target_methods: Vec<(&str, &GoFuncDecl)> = Vec::new();
    for (_, src, gf) in &pkg_files {
        for func in &gf.funcs {
            if func
                .receiver
                .as_ref()
                .is_some_and(|r| r.type_name == matrix.type_name)
            {
                target_methods.push((src, func));
            }
        }
    }

    // Pre-lower unexported helper receiver methods (2 passes) for inlining into callers
    let mut go_helpers: BTreeMap<String, Vec<AbsStmt>> = BTreeMap::new();
    for _pass in 0..2 {
        let snapshot = go_helpers.clone();
        for &(_, func) in &target_methods {
            let is_unexported = func
                .name
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_lowercase());
            let is_td = matrix_methods
                .get(func.name.as_str())
                .is_some_and(|m| m.is_teardown);
            if !is_unexported && !is_td {
                continue;
            }
            let rvar = func
                .receiver
                .as_ref()
                .and_then(|r| r.var_name.as_deref())
                .unwrap_or("");
            if rvar.is_empty() {
                continue;
            }
            let env = GoLowerEnv {
                recv: rvar,
                field_map: &field_map,
                wrapper_fields: &wrapper_fields,
                enum_variants: &go_enum_variant_map,
                helpers: &snapshot,
                embedded_clears: &embedded_clears,
                returns_error: func.return_types.last().is_some_and(|t| t.trim() == "error"),
            };
            let mut binder = ExtCondBinder::new();
            let mut cp_count = 0usize;
            let mut abs = Vec::new();
            let mut defers = Vec::new();
            lower_go_stmts(&func.body, &env, Some(&func.name), &mut defers, &mut binder, &mut cp_count, &mut abs);
            append_go_defers_lifo(&defers, &mut abs);
            let abs = prune_noop_stmts(abs);
            if has_effect_or_assign(&abs) {
                go_helpers.insert(func.name.clone(), abs);
            }
        }
    }

    let mut flows = Vec::new();
    let mut has_teardown = false;
    let mut used_flow_names = BTreeSet::new();

    for &(_, func) in &target_methods {
        let rvar = func
            .receiver
            .as_ref()
            .and_then(|r| r.var_name.as_deref())
            .unwrap_or("");
        if rvar.is_empty() {
            continue;
        }
        let returns_error = func.return_types.last().is_some_and(|t| t.trim() == "error");
        let env = GoLowerEnv {
            recv: rvar,
            field_map: &field_map,
            wrapper_fields: &wrapper_fields,
            enum_variants: &go_enum_variant_map,
            helpers: &go_helpers,
            embedded_clears: &embedded_clears,
            returns_error,
        };
        let mut binder = ExtCondBinder::new();
        let mut cp_count = 0usize;
        let mut abs = Vec::new();
        let mut defers = Vec::new();
        lower_go_stmts(
            &func.body,
            &env,
            Some(&func.name),
            &mut defers,
            &mut binder,
            &mut cp_count,
            &mut abs,
        );
        if !ends_with_abs_return(&abs) {
            append_go_defers_lifo(&defers, &mut abs);
        }
        let abs = linearize_branch_checkpoints(&prune_noop_stmts(abs));
        if !has_effect_or_assign(&abs) {
            continue;
        }

        let is_teardown = matrix_methods
            .get(func.name.as_str())
            .is_some_and(|m| m.is_teardown)
            || is_structural_teardown_body(&abs, &fields);
        if is_teardown {
            has_teardown = true;
        }

        let mut ilvm_name = sanitize_lower_ident(&func.name, "op");
        let base_n = ilvm_name.clone();
        let mut suffix = 2usize;
        while !used_flow_names.insert(ilvm_name.clone()) {
            ilvm_name = format!("{base_n}_{suffix}");
            suffix += 1;
        }
        let ext_params = retain_used_ext_params(&abs, binder.params);
        let is_async = contains_checkpoint(&abs);
        let params: Vec<ExtractedParam> = func
            .params
            .iter()
            .enumerate()
            .map(|(idx, p)| ExtractedParam {
                name: if p.name.is_empty() {
                    format!("arg{idx}")
                } else {
                    p.name.clone()
                },
                ty: p.ty.clone(),
                has_default: false,
            })
            .collect();

        flows.push(ExtractedFlow {
            source_name: func.name.clone(),
            ilvm_name,
            line: func.line,
            is_async,
            is_teardown,
            is_drop: false,
            is_mut_self: func.receiver.as_ref().is_some_and(|r| r.is_ptr),
            consumes_self: false,
            consumes_self_terminally: false,
            returns_result: returns_error,
            params,
            ext_params,
            body: abs,
        });
    }

    for fld in &mut fields {
        if let Some(v) = init_overrides.get(&fld.source_name) {
            fld.init_expr = v.clone();
        }
    }

    // Collect `@ilvm-invariant` & `@ilvm-eventually` annotations across struct + receiver method spans
    let mut user_invariants: Vec<ExtractedInvariant> = Vec::new();
    let mut user_liveness: Vec<ExtractedLiveness> = Vec::new();
    let mut used_inv_ids: BTreeSet<String> = BTreeSet::new();
    let mut seen_inv_exprs: BTreeSet<String> = BTreeSet::new();
    let mut inv_seq = 1usize;
    let mut live_seq = 1usize;

    for (p, src, gf) in &pkg_files {
        let mut spans = Vec::new();
        if *p == target_norm
            && let Some(sp) = struct_span
        {
            spans.push(sp);
        }
        for func in &gf.funcs {
            if func
                .receiver
                .as_ref()
                .is_some_and(|r| r.type_name == matrix.type_name)
            {
                spans.push((func.line, func.end_line));
            }
        }
        if !spans.is_empty() {
            collect_annotation_invariants(
                src,
                &spans,
                &fields,
                &ilvm_enums,
                has_teardown,
                false,
                &mut inv_seq,
                &mut live_seq,
                &mut used_inv_ids,
                &mut seen_inv_exprs,
                &mut user_invariants,
                &mut user_liveness,
            )?;
        }
    }

    // Mine sound relational panic-guards (`if cond { panic(...) }` -> `!cond`)
    let mut assert_seq = 1usize;
    for &(_, func) in &target_methods {
        let rvar = func
            .receiver
            .as_ref()
            .and_then(|r| r.var_name.as_deref())
            .unwrap_or("");
        if rvar.is_empty() {
            continue;
        }
        let in_inv_method = func.name.to_ascii_lowercase().contains("invariant");
        let mut mined = Vec::new();
        collect_go_asserts_stmts(
            &func.body,
            rvar,
            &field_map,
            &wrapper_fields,
            &go_enum_variant_map,
            in_inv_method,
            &mut mined,
        );
        for (cond, line, in_inv) in mined {
            push_mined_assertion_cond(
                &cond,
                line,
                in_inv,
                &fields,
                &mut assert_seq,
                &mut used_inv_ids,
                &mut seen_inv_exprs,
                &mut user_invariants,
            );
        }
    }

    flows.truncate(MAX_FLOWS_PER_TYPE);
    Ok(ExtractedFsm {
        file: matrix.file.clone(),
        line: matrix.line,
        language: Language::Go,
        type_name: matrix.type_name.clone(),
        module_name: to_snake_module(&matrix.type_name),
        enums: ilvm_enums,
        fields,
        has_teardown,
        ctor_name,
        ctor_params: ctor_params.clone(),
        is_default_constructible: ctor_params.is_empty(),
        flows,
        user_invariants,
        user_liveness,
        adopted_fields: BTreeSet::new(),
        overwritten_presence_fields: BTreeSet::new(),
        ilvm_source: String::new(),
    })
}

struct GoLowerEnv<'a> {
    recv: &'a str,
    field_map: &'a BTreeMap<String, ExtractedField>,
    wrapper_fields: &'a BTreeSet<String>,
    enum_variants: &'a BTreeMap<String, (String, String)>,
    helpers: &'a BTreeMap<String, Vec<AbsStmt>>,
    embedded_clears: &'a BTreeMap<String, Vec<AbsStmt>>,
    returns_error: bool,
}

fn go_expr_recv_field(
    expr: &GoExpr,
    recv: &str,
    wrapper_fields: &BTreeSet<String>,
) -> Option<String> {
    match expr {
        GoExpr::Selector { base, field, .. } => match base.as_ref() {
            GoExpr::Ident { name, .. } if name == recv => Some(field.clone()),
            GoExpr::Selector {
                base: inner,
                field: mid,
                ..
            } if matches!(inner.as_ref(), GoExpr::Ident { name, .. } if name == recv)
                && wrapper_fields.contains(mid) =>
            {
                Some(field.clone())
            }
            _ => None,
        },
        _ => None,
    }
}

fn go_rhs_for_field(
    expr: &GoExpr,
    fld: &ExtractedField,
    enum_variants: &BTreeMap<String, (String, String)>,
) -> Option<String> {
    match &fld.domain {
        ExtractedFieldDomain::Bool => match expr {
            GoExpr::Bool { value, .. } => Some(value.to_string()),
            _ => None,
        },
        ExtractedFieldDomain::Enum { enum_name, .. } => {
            let ident = match expr {
                GoExpr::Ident { name, .. } => Some(name.as_str()),
                GoExpr::Selector { field, .. } => Some(field.as_str()),
                _ => None,
            }?;
            enum_variants
                .get(ident)
                .filter(|(en, _)| en == enum_name)
                .map(|(_, v)| v.clone())
        }
        ExtractedFieldDomain::Presence => match expr {
            GoExpr::Nil { .. } => Some("false".to_string()),
            GoExpr::Bool { value, .. } => Some(value.to_string()),
            _ => Some("true".to_string()),
        },
        ExtractedFieldDomain::Occupancy => match expr {
            GoExpr::Nil { .. } => Some("false".to_string()),
            GoExpr::CompositeLit { fields, .. } => {
                Some(if fields.is_empty() { "false" } else { "true" }.to_string())
            }
            GoExpr::Call { callee, .. }
                if matches!(callee.as_ref(), GoExpr::Ident { name, .. } if name == "make") =>
            {
                Some("false".to_string())
            }
            GoExpr::Call { callee, .. }
                if matches!(callee.as_ref(), GoExpr::Ident { name, .. } if name == "append") =>
            {
                Some("true".to_string())
            }
            GoExpr::Slice {
                low: None,
                high: Some(h),
                ..
            } if matches!(h.as_ref(), GoExpr::Int { raw, .. } if raw == "0") => {
                Some("false".to_string())
            }
            _ => None,
        },
    }
}

fn extract_go_ctor_inits(
    stmts: &[GoStmt],
    type_name: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    enum_variants: &BTreeMap<String, (String, String)>,
    out: &mut BTreeMap<String, String>,
) {
    for st in stmts {
        match st {
            GoStmt::Return { values, .. } => {
                for v in values {
                    let inner = match v {
                        GoExpr::Unary { op, expr, .. } if op == "&" => expr.as_ref(),
                        other => other,
                    };
                    if let GoExpr::CompositeLit { ty, fields, .. } = inner
                        && go_base_type_name(ty) == type_name
                    {
                        for (k, val) in fields {
                            if let Some(fname) = k
                                && let Some(fld) = field_map.get(fname)
                                && let Some(vstr) = go_rhs_for_field(val, fld, enum_variants)
                            {
                                out.insert(fname.clone(), vstr);
                            }
                        }
                    }
                }
            }
            GoStmt::Block { stmts, .. } => {
                extract_go_ctor_inits(stmts, type_name, field_map, enum_variants, out);
            }
            _ => {}
        }
    }
}

fn append_go_defers_lifo(defers: &[Vec<AbsStmt>], out: &mut Vec<AbsStmt>) {
    for d in defers.iter().rev() {
        out.extend(d.iter().cloned());
    }
}

fn extract_go_cond(
    expr: &GoExpr,
    recv: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    enum_variants: &BTreeMap<String, (String, String)>,
    binder: &mut ExtCondBinder,
) -> Option<AbsCond> {
    match expr {
        GoExpr::Unary { op, expr: inner, .. } if op == "!" => {
            let sub = extract_go_cond(inner, recv, field_map, wrapper_fields, enum_variants, binder)?;
            Some(AbsCond::Not(Box::new(sub)))
        }
        GoExpr::Binary {
            op, left, right, ..
        } if op == "&&" || op == "||" => {
            let l = extract_go_cond(left, recv, field_map, wrapper_fields, enum_variants, binder)?;
            let r = extract_go_cond(right, recv, field_map, wrapper_fields, enum_variants, binder)?;
            if op == "&&" {
                Some(AbsCond::And(Box::new(l), Box::new(r)))
            } else {
                Some(AbsCond::Or(Box::new(l), Box::new(r)))
            }
        }
        GoExpr::Binary {
            op, left, right, ..
        } if op == "==" || op == "!=" => {
            let is_eq = op == "==";
            // `len(s.pending) == 0` / `len(s.pending) != 0`
            if let GoExpr::Call { callee, args, .. } = left.as_ref()
                && matches!(callee.as_ref(), GoExpr::Ident { name, .. } if name == "len")
                && let Some(arg0) = args.first()
                && let Some(fname) = go_expr_recv_field(arg0, recv, wrapper_fields)
                && let Some(fld) = field_map.get(&fname)
                && matches!(right.as_ref(), GoExpr::Int { raw, .. } if raw == "0")
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: !is_eq,
                });
            }
            if let Some(fname) = go_expr_recv_field(left, recv, wrapper_fields)
                && let Some(fld) = field_map.get(&fname)
            {
                if let ExtractedFieldDomain::Enum { .. } = &fld.domain
                    && let Some(v) = go_rhs_for_field(right, fld, enum_variants)
                {
                    return Some(if is_eq {
                        AbsCond::FieldEnumEq {
                            ilvm_field: fld.ilvm_name.clone(),
                            variant: v,
                        }
                    } else {
                        AbsCond::FieldEnumNe {
                            ilvm_field: fld.ilvm_name.clone(),
                            variant: v,
                        }
                    });
                }
                if let Some(v) = go_rhs_for_field(right, fld, enum_variants) {
                    let expected = v == "true";
                    return Some(AbsCond::FieldBool {
                        ilvm_field: fld.ilvm_name.clone(),
                        expected: if is_eq { expected } else { !expected },
                    });
                }
            }
            binder.bind(expr.compact_text())
        }
        GoExpr::Binary {
            op, left, right, ..
        } if op == ">" || op == ">=" => {
            // `len(s.pending) > 0`
            if let GoExpr::Call { callee, args, .. } = left.as_ref()
                && matches!(callee.as_ref(), GoExpr::Ident { name, .. } if name == "len")
                && let Some(arg0) = args.first()
                && let Some(fname) = go_expr_recv_field(arg0, recv, wrapper_fields)
                && let Some(fld) = field_map.get(&fname)
                && matches!(right.as_ref(), GoExpr::Int { raw, .. } if raw == "0" || raw == "1")
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: true,
                });
            }
            binder.bind(expr.compact_text())
        }
        GoExpr::Call { callee, .. } => {
            // `s.closed.Load()`
            if let GoExpr::Selector { base, field, .. } = callee.as_ref()
                && field == "Load"
                && let Some(fname) = go_expr_recv_field(base, recv, wrapper_fields)
                && let Some(fld) = field_map.get(&fname)
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: true,
                });
            }
            binder.bind(expr.compact_text())
        }
        _ => {
            if let Some(fname) = go_expr_recv_field(expr, recv, wrapper_fields)
                && let Some(fld) = field_map.get(&fname)
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: true,
                });
            }
            binder.bind(expr.compact_text())
        }
    }
}

fn go_cond_is_err_not_nil(cond: &GoExpr, err_var: Option<&str>) -> bool {
    if let GoExpr::Binary {
        op, left, right, ..
    } = cond
        && op == "!="
        && matches!(right.as_ref(), GoExpr::Nil { .. })
        && let GoExpr::Ident { name, .. } = left.as_ref()
    {
        if let Some(ev) = err_var {
            return name == ev;
        }
        return name == "err" || name.ends_with("Err");
    }
    false
}

fn lower_go_stmts(
    stmts: &[GoStmt],
    env: &GoLowerEnv<'_>,
    current_method: Option<&str>,
    defers: &mut Vec<Vec<AbsStmt>>,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    let mut last_call_err_var: Option<(String, usize)> = None;
    for stmt in stmts {
        match stmt {
            GoStmt::Block { stmts, .. } => {
                lower_go_stmts(stmts, env, current_method, defers, binder, cp_count, out);
            }
            GoStmt::Defer { call, .. } => {
                let mut d_stmts = Vec::new();
                if let GoExpr::Call { callee, args, .. } = call {
                    if let GoExpr::FuncLit { body, .. } = callee.as_ref() {
                        let mut dummy_defers = Vec::new();
                        lower_go_stmts(
                            body,
                            env,
                            current_method,
                            &mut dummy_defers,
                            binder,
                            cp_count,
                            &mut d_stmts,
                        );
                    } else {
                        lower_go_call(callee, args, env, current_method, binder, &mut d_stmts);
                    }
                }
                if !d_stmts.is_empty() {
                    defers.push(d_stmts);
                }
            }
            GoStmt::ShortVarDecl { line, lhs, rhs } => {
                for r in rhs {
                    lower_go_expr_side_effects(r, env, current_method, binder, out);
                }
                if rhs.iter().any(|r| matches!(r, GoExpr::Call { .. }))
                    && let Some(last_name) = lhs.last()
                    && last_name != "_"
                {
                    last_call_err_var = Some((last_name.clone(), *line));
                }
            }
            GoStmt::Assign { line, lhs, rhs, .. } => {
                for r in rhs {
                    lower_go_expr_side_effects(r, env, current_method, binder, out);
                }
                for (idx, target) in lhs.iter().enumerate() {
                    let r_opt = rhs.get(idx);
                    if let GoExpr::Index { base, .. } = target
                        && let Some(fname) = go_expr_recv_field(base, env.recv, env.wrapper_fields)
                        && let Some(fld) = env.field_map.get(&fname)
                    {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "true".to_string(),
                        });
                        continue;
                    }
                    if let Some(fname) = go_expr_recv_field(target, env.recv, env.wrapper_fields)
                        && let Some(fld) = env.field_map.get(&fname)
                        && let Some(rhs_expr) = r_opt
                        && let Some(val) = go_rhs_for_field(rhs_expr, fld, env.enum_variants)
                    {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: val,
                        });
                    }
                }
                if rhs.iter().any(|r| matches!(r, GoExpr::Call { .. }))
                    && let Some(GoExpr::Ident { name, .. }) = lhs.last()
                    && name != "_"
                {
                    last_call_err_var = Some((name.clone(), *line));
                }
            }
            GoStmt::Expr { expr, .. } => {
                lower_go_expr_side_effects(expr, env, current_method, binder, out);
            }
            GoStmt::If {
                line,
                init,
                cond,
                then_body,
                else_body,
            } => {
                let mut init_err_var: Option<String> = None;
                if let Some(ist) = init {
                    match ist.as_ref() {
                        GoStmt::ShortVarDecl { lhs, rhs, .. } => {
                            for r in rhs {
                                lower_go_expr_side_effects(r, env, current_method, binder, out);
                            }
                            if rhs.iter().any(|r| matches!(r, GoExpr::Call { .. })) {
                                init_err_var = lhs.last().cloned();
                            }
                        }
                        other => {
                            lower_go_stmts(
                                std::slice::from_ref(other),
                                env,
                                current_method,
                                defers,
                                binder,
                                cp_count,
                                out,
                            );
                        }
                    }
                }

                // Impure Go error-check idiom: `if err := doIO(); err != nil { ... }` or preceding `err := doIO(); if err != nil { ... }`
                let err_candidate = init_err_var
                    .as_deref()
                    .or_else(|| last_call_err_var.as_ref().map(|(n, _)| n.as_str()));
                if go_cond_is_err_not_nil(cond, err_candidate) && *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                    *cp_count += 1;
                    let mut on_error = Vec::new();
                    let mut err_defers = defers.clone();
                    lower_go_stmts(
                        then_body,
                        env,
                        current_method,
                        &mut err_defers,
                        binder,
                        cp_count,
                        &mut on_error,
                    );
                    if !ends_with_abs_return(&on_error) {
                        append_go_defers_lifo(&err_defers, &mut on_error);
                        on_error.push(AbsStmt::ReturnErr("go_err".to_string()));
                    }
                    // In Go, context cancellation / timeouts return `err != nil` and execute the
                    // same `if err != nil` handler (Go has no Rust-style silent Future::drop).
                    let on_cancel = on_error.clone();
                    out.push(AbsStmt::IoCheckpoint {
                        line: *line,
                        reason: "go_io_err".to_string(),
                        on_error,
                        on_cancel,
                    });
                    if !else_body.is_empty() {
                        lower_go_stmts(else_body, env, current_method, defers, binder, cp_count, out);
                    }
                    last_call_err_var = None;
                    continue;
                }

                let mut t_out = Vec::new();
                let mut t_defers = defers.clone();
                lower_go_stmts(
                    then_body,
                    env,
                    current_method,
                    &mut t_defers,
                    binder,
                    cp_count,
                    &mut t_out,
                );
                let mut e_out = Vec::new();
                let mut e_defers = defers.clone();
                lower_go_stmts(
                    else_body,
                    env,
                    current_method,
                    &mut e_defers,
                    binder,
                    cp_count,
                    &mut e_out,
                );
                if t_out.is_empty() && e_out.is_empty() {
                    continue;
                }
                if let Some(c) = extract_go_cond(
                    cond,
                    env.recv,
                    env.field_map,
                    env.wrapper_fields,
                    env.enum_variants,
                    binder,
                ) && branch_is_meaningful(&c, &t_out, &e_out)
                {
                    out.push(AbsStmt::If {
                        cond: c,
                        then_body: t_out,
                        else_body: e_out,
                    });
                }
            }
            GoStmt::Switch {
                init, tag, cases, ..
            } => {
                if let Some(ist) = init {
                    lower_go_stmts(
                        std::slice::from_ref(ist.as_ref()),
                        env,
                        current_method,
                        defers,
                        binder,
                        cp_count,
                        out,
                    );
                }
                if let Some(tag_expr) = tag
                    && let Some(fname) = go_expr_recv_field(tag_expr, env.recv, env.wrapper_fields)
                    && let Some(fld) = env.field_map.get(&fname)
                {
                    let mut chain: Vec<AbsStmt> = Vec::new();
                    for clause in cases.iter().rev() {
                        let mut c_out = Vec::new();
                        let mut c_defers = defers.clone();
                        lower_go_stmts(
                            &clause.body,
                            env,
                            current_method,
                            &mut c_defers,
                            binder,
                            cp_count,
                            &mut c_out,
                        );
                        if clause.is_default {
                            chain = c_out;
                        } else {
                            let mut combined_cond: Option<AbsCond> = None;
                            for ce in &clause.exprs {
                                let part = match &fld.domain {
                                    ExtractedFieldDomain::Enum { .. } => {
                                        go_rhs_for_field(ce, fld, env.enum_variants).map(|v| {
                                            AbsCond::FieldEnumEq {
                                                ilvm_field: fld.ilvm_name.clone(),
                                                variant: v,
                                            }
                                        })
                                    }
                                    _ => go_rhs_for_field(ce, fld, env.enum_variants).map(|v| {
                                        AbsCond::FieldBool {
                                            ilvm_field: fld.ilvm_name.clone(),
                                            expected: v == "true",
                                        }
                                    }),
                                };
                                if let Some(p) = part {
                                    combined_cond = Some(match combined_cond {
                                        Some(prev) => AbsCond::Or(Box::new(prev), Box::new(p)),
                                        None => p,
                                    });
                                }
                            }
                            if let Some(cc) = combined_cond {
                                chain = vec![AbsStmt::If {
                                    cond: cc,
                                    then_body: c_out,
                                    else_body: chain,
                                }];
                            }
                        }
                    }
                    out.extend(chain);
                }
            }
            GoStmt::Select { line, cases } => {
                if *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                    *cp_count += 1;
                    let mut on_cancel = Vec::new();
                    let mut ok_body = Vec::new();
                    for c in cases {
                        let is_cancel_case = c.comm.as_deref().is_some_and(|st| match st {
                            GoStmt::Expr { expr, .. } => expr.compact_text().contains(".Done()"),
                            GoStmt::ShortVarDecl { rhs, .. } | GoStmt::Assign { rhs, .. } => {
                                rhs.iter().any(|r| r.compact_text().contains(".Done()"))
                            }
                            _ => false,
                        });
                        if is_cancel_case {
                            let mut cd = defers.clone();
                            lower_go_stmts(
                                &c.body,
                                env,
                                current_method,
                                &mut cd,
                                binder,
                                cp_count,
                                &mut on_cancel,
                            );
                            if !ends_with_abs_return(&on_cancel) {
                                append_go_defers_lifo(&cd, &mut on_cancel);
                                on_cancel.push(AbsStmt::ReturnErr("ctx_cancelled".to_string()));
                            }
                        } else if ok_body.is_empty() {
                            let mut od = defers.clone();
                            lower_go_stmts(
                                &c.body,
                                env,
                                current_method,
                                &mut od,
                                binder,
                                cp_count,
                                &mut ok_body,
                            );
                        }
                    }
                    if on_cancel.is_empty() {
                        append_go_defers_lifo(defers, &mut on_cancel);
                        on_cancel.push(AbsStmt::ReturnErr("select_cancelled".to_string()));
                    }
                    let on_error = on_cancel.clone();
                    out.push(AbsStmt::IoCheckpoint {
                        line: *line,
                        reason: "go_select".to_string(),
                        on_error,
                        on_cancel,
                    });
                    out.extend(ok_body);
                }
            }
            GoStmt::Return { values, .. } => {
                append_go_defers_lifo(defers, out);
                let is_err = env.returns_error
                    && values
                        .last()
                        .is_some_and(|v| !matches!(v, GoExpr::Nil { .. }));
                if is_err {
                    out.push(AbsStmt::ReturnErr("go_err".to_string()));
                } else {
                    out.push(AbsStmt::ReturnOk);
                }
            }
            GoStmt::For { body, .. } => {
                lower_go_stmts(body, env, current_method, defers, binder, cp_count, out);
            }
            _ => {}
        }
    }
}

fn lower_go_expr_side_effects(
    expr: &GoExpr,
    env: &GoLowerEnv<'_>,
    current_method: Option<&str>,
    binder: &mut ExtCondBinder,
    out: &mut Vec<AbsStmt>,
) {
    if let GoExpr::Call { callee, args, .. } = expr {
        lower_go_call(callee, args, env, current_method, binder, out);
    }
}

fn lower_go_call(
    callee: &GoExpr,
    args: &[GoExpr],
    env: &GoLowerEnv<'_>,
    current_method: Option<&str>,
    binder: &mut ExtCondBinder,
    out: &mut Vec<AbsStmt>,
) {
    if let GoExpr::Ident { name, .. } = callee {
        if matches!(name.as_str(), "clear" | "close")
            && let Some(arg0) = args.first()
            && let Some(fname) = go_expr_recv_field(arg0, env.recv, env.wrapper_fields)
            && let Some(fld) = env.field_map.get(&fname)
        {
            out.push(AbsStmt::Assign {
                ilvm_field: fld.ilvm_name.clone(),
                expr: "false".to_string(),
            });
            return;
        }
        return;
    }
    if let GoExpr::Selector { base, field, .. } = callee {
        // Direct call on receiver: `s.helper()` or `s.cancel()` (CancelFunc field)
        if matches!(base.as_ref(), GoExpr::Ident { name, .. } if name == env.recv) {
            if let Some(fld) = env.field_map.get(field) {
                out.push(AbsStmt::Assign {
                    ilvm_field: fld.ilvm_name.clone(),
                    expr: "false".to_string(),
                });
                return;
            }
            if current_method != Some(field.as_str()) {
                if let Some(hstmts) = env.helpers.get(field.as_str()) {
                    let mut helper_cp = 0usize;
                    inline_helper_stmts(hstmts, binder, &mut helper_cp, out);
                    return;
                }
                if let Some(estmts) = env.embedded_clears.get(field.as_str()) {
                    out.extend(estmts.iter().cloned());
                    return;
                }
            }
        }
        // Embedded struct method call: `s.Base.Close()`
        if let GoExpr::Selector {
            base: inner,
            field: mid,
            ..
        } = base.as_ref()
            && matches!(inner.as_ref(), GoExpr::Ident { name, .. } if name == env.recv)
            && !env.field_map.contains_key(mid)
            && let Some(estmts) = env.embedded_clears.get(field.as_str())
        {
            out.extend(estmts.iter().cloned());
            return;
        }
        // Tracked field method calls (`s.flag.Store(true)`, `s.timer.Stop()`, `s.conn.Close()`)
        if let Some(fname) = go_expr_recv_field(base, env.recv, env.wrapper_fields)
            && let Some(fld) = env.field_map.get(&fname)
        {
            match field.as_str() {
                "Store" | "Swap" => {
                    if let Some(a0) = args.first()
                        && let Some(v) = go_rhs_for_field(a0, fld, env.enum_variants)
                    {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: v,
                        });
                    }
                }
                "CompareAndSwap" => {
                    if let Some(a1) = args.get(1)
                        && let Some(v) = go_rhs_for_field(a1, fld, env.enum_variants)
                    {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: v,
                        });
                    }
                }
                "Close" | "Stop" | "Cancel" | "Shutdown" | "Destroy" | "Release" | "Dispose"
                | "Abort" => {
                    out.push(AbsStmt::Assign {
                        ilvm_field: fld.ilvm_name.clone(),
                        expr: "false".to_string(),
                    });
                }
                "Reset" => {
                    out.push(AbsStmt::Assign {
                        ilvm_field: fld.ilvm_name.clone(),
                        expr: "true".to_string(),
                    });
                }
                _ => {}
            }
        }
    }
}

fn collect_go_asserts_stmts(
    stmts: &[GoStmt],
    recv: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    wrapper_fields: &BTreeSet<String>,
    enum_variants: &BTreeMap<String, (String, String)>,
    in_inv_method: bool,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    for st in stmts {
        match st {
            GoStmt::Block { stmts, .. } => {
                collect_go_asserts_stmts(
                    stmts,
                    recv,
                    field_map,
                    wrapper_fields,
                    enum_variants,
                    in_inv_method,
                    out,
                );
            }
            GoStmt::If {
                line,
                cond,
                then_body,
                else_body,
                ..
            } => {
                // Pattern: `if <bad_cond> { panic("...") }` -> invariant `!(<bad_cond>)`
                let is_pure_panic = then_body.len() == 1
                    && else_body.is_empty()
                    && matches!(
                        &then_body[0],
                        GoStmt::Expr {
                            expr: GoExpr::Call { callee, .. },
                            ..
                        } if matches!(callee.as_ref(), GoExpr::Ident { name, .. } if name == "panic")
                    );
                if is_pure_panic {
                    let mut binder = ExtCondBinder::new();
                    if let Some(c) = extract_go_cond(
                        cond,
                        recv,
                        field_map,
                        wrapper_fields,
                        enum_variants,
                        &mut binder,
                    ) && !cond_has_external_param(&c)
                    {
                        out.push((AbsCond::Not(Box::new(c)), *line, in_inv_method));
                    }
                } else {
                    collect_go_asserts_stmts(
                        then_body,
                        recv,
                        field_map,
                        wrapper_fields,
                        enum_variants,
                        in_inv_method,
                        out,
                    );
                    collect_go_asserts_stmts(
                        else_body,
                        recv,
                        field_map,
                        wrapper_fields,
                        enum_variants,
                        in_inv_method,
                        out,
                    );
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Java AST -> Abstract FSM Extractor (`tree-sitter-java`)
// ---------------------------------------------------------------------------

fn extract_java_fsm(
    all_files: &[(&str, &str)],
    matrix: &TypeStateMatrix,
) -> Result<ExtractedFsm, String> {
    let target_norm = normalize_rel_path(&matrix.file);
    let (_, target_src) = all_files
        .iter()
        .copied()
        .find(|(p, _)| normalize_rel_path(p) == target_norm)
        .ok_or_else(|| format!("source file `{}` not found", matrix.file))?;
    let target_jf = parse_java_file(target_src)
        .map_err(|e| format!("failed to parse Java `{}`: {e}", matrix.file))?;

    // Collect workspace Java files & enums for cross-file superclass resolution
    let mut parsed_java: Vec<(String, &str, JavaFile)> = Vec::new();
    let mut raw_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for &(p, s) in all_files {
        if !p.ends_with(".java") {
            continue;
        }
        let Ok(jf) = parse_java_file(s) else {
            continue;
        };
        for (en, vars) in &jf.enums {
            raw_enums.entry(en.clone()).or_insert_with(|| vars.clone());
        }
        parsed_java.push((normalize_rel_path(p), s, jf));
    }

    let target_cls = target_jf
        .classes
        .iter()
        .find(|c| c.name == matrix.type_name)
        .ok_or_else(|| {
            format!(
                "Java class `{}` not found in `{}`",
                matrix.type_name, matrix.file
            )
        })?;

    for (en, vars) in &target_cls.nested_enums {
        raw_enums.insert(en.clone(), vars.clone());
    }

    // Sanitize Java enums into valid PascalCase ILVM enums
    let mut ilvm_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut java_enum_variant_map: BTreeMap<(String, String), String> = BTreeMap::new();
    let mut java_enum_name_map: BTreeMap<String, String> = BTreeMap::new();
    for (raw_ename, raw_vars) in &raw_enums {
        if raw_vars.is_empty() {
            continue;
        }
        let ename = sanitize_pascal_ident(raw_ename, "E");
        let mut clean_vars = Vec::new();
        let mut used_v = BTreeSet::new();
        for rv in raw_vars {
            let mut cv = sanitize_pascal_ident(rv, "V");
            let base = cv.clone();
            let mut k = 2usize;
            while !used_v.insert(cv.clone()) {
                cv = format!("{base}{k}");
                k += 1;
            }
            java_enum_variant_map.insert((raw_ename.clone(), rv.clone()), cv.clone());
            clean_vars.push(cv);
        }
        java_enum_name_map.insert(raw_ename.clone(), ename.clone());
        ilvm_enums.insert(ename, clean_vars);
    }

    let mut extra_enum_fields: Vec<(String, String)> = Vec::new();
    let mut field_types: BTreeMap<String, String> = BTreeMap::new();
    for f in &target_cls.fields {
        if f.is_static {
            continue;
        }
        let base = java_simple_type_name(&f.ty);
        field_types.insert(f.name.clone(), base.clone());
        if let Some(ename) = java_enum_name_map.get(&base) {
            extra_enum_fields.push((f.name.clone(), ename.clone()));
        }
    }

    let mut fields = build_extracted_fields(&matrix.state_fields, &ilvm_enums, &extra_enum_fields);
    if fields.is_empty() {
        return Err(format!(
            "Java class `{}` has no extractable finite state fields",
            matrix.type_name
        ));
    }
    let field_map: BTreeMap<String, ExtractedField> = fields
        .iter()
        .map(|f| (f.source_name.clone(), f.clone()))
        .collect();

    let matrix_methods: BTreeMap<&str, &crate::model::MethodFieldSummary> = matrix
        .methods
        .iter()
        .map(|m| (m.method_name.as_str(), m))
        .collect();

    // Collect superclass `super.<method>()` cleanup actions (cross-file aware)
    let super_clears = collect_java_super_clears(
        target_cls,
        &target_jf,
        &parsed_java,
        &field_map,
        &field_types,
        &java_enum_variant_map,
    );

    // Initial field overrides from field initializers & constructors
    let mut init_overrides: BTreeMap<String, String> = BTreeMap::new();
    for f in &target_cls.fields {
        if let Some(ref init_e) = f.init
            && let Some(fld) = field_map.get(&f.name)
            && let Some(v) = java_rhs_for_field(init_e, fld, &java_enum_variant_map)
        {
            init_overrides.insert(f.name.clone(), v);
        }
    }
    let mut ctor_params: Vec<ExtractedParam> = Vec::new();
    let mut has_explicit_ctor = false;
    let mut has_zero_arg_ctor = false;
    for m in &target_cls.methods {
        if m.is_constructor {
            has_explicit_ctor = true;
            if m.params.is_empty() {
                has_zero_arg_ctor = true;
            }
            if ctor_params.is_empty() || m.params.len() < ctor_params.len() {
                ctor_params = m
                    .params
                    .iter()
                    .map(|p| ExtractedParam {
                        name: p.name.clone(),
                        ty: p.ty.clone(),
                        has_default: false,
                    })
                    .collect();
            }
            let shadowed: BTreeSet<String> = m.params.iter().map(|p| p.name.clone()).collect();
            for st in &m.body {
                if let JavaStmt::Expr {
                    expr: JavaExpr::Assign { left, right, .. },
                    ..
                } = st
                    && let Some(fname) = java_expr_field(left, &field_map, &shadowed)
                    && let Some(fld) = field_map.get(&fname)
                    && let Some(v) = java_rhs_for_field(right, fld, &java_enum_variant_map)
                {
                    init_overrides.insert(fname, v);
                }
            }
        }
    }
    let is_default_constructible = !has_explicit_ctor || has_zero_arg_ctor;

    // Pre-lower private helper methods (2 passes) for inlining
    let mut java_helpers: BTreeMap<String, Vec<AbsStmt>> = BTreeMap::new();
    for _pass in 0..2 {
        let snapshot = java_helpers.clone();
        for m in &target_cls.methods {
            if m.is_constructor || m.is_static {
                continue;
            }
            let is_td = matrix_methods
                .get(m.name.as_str())
                .is_some_and(|mm| mm.is_teardown);
            if !m.is_private && !is_td {
                continue;
            }
            let mut shadowed: BTreeSet<String> = m.params.iter().map(|p| p.name.clone()).collect();
            let mut local_types: BTreeMap<String, String> = m
                .params
                .iter()
                .map(|p| (p.name.clone(), java_simple_type_name(&p.ty)))
                .collect();
            let env = JavaLowerEnv {
                field_map: &field_map,
                field_types: &field_types,
                enum_variants: &java_enum_variant_map,
                helpers: &snapshot,
                super_clears: &super_clears,
            };
            let mut binder = ExtCondBinder::new();
            let mut cp_count = 0usize;
            let mut abs = Vec::new();
            let mut ctx = JavaTryCtx::default();
            lower_java_stmts(
                &m.body,
                &env,
                Some(&m.name),
                &mut shadowed,
                &mut local_types,
                &mut ctx,
                &mut binder,
                &mut cp_count,
                &mut abs,
            );
            let abs = prune_noop_stmts(abs);
            if has_effect_or_assign(&abs) {
                java_helpers.insert(m.name.clone(), abs);
            }
        }
    }

    let env = JavaLowerEnv {
        field_map: &field_map,
        field_types: &field_types,
        enum_variants: &java_enum_variant_map,
        helpers: &java_helpers,
        super_clears: &super_clears,
    };

    let mut flows = Vec::new();
    let mut has_teardown = false;
    let mut used_flow_names = BTreeSet::new();

    for m in &target_cls.methods {
        if m.is_constructor || m.is_static {
            continue;
        }
        let mut shadowed: BTreeSet<String> = m.params.iter().map(|p| p.name.clone()).collect();
        let mut local_types: BTreeMap<String, String> = m
            .params
            .iter()
            .map(|p| (p.name.clone(), java_simple_type_name(&p.ty)))
            .collect();
        let mut binder = ExtCondBinder::new();
        let mut cp_count = 0usize;
        let mut abs = Vec::new();
        let mut ctx = JavaTryCtx::default();
        lower_java_stmts(
            &m.body,
            &env,
            Some(&m.name),
            &mut shadowed,
            &mut local_types,
            &mut ctx,
            &mut binder,
            &mut cp_count,
            &mut abs,
        );
        let abs = linearize_branch_checkpoints(&prune_noop_stmts(abs));
        if !has_effect_or_assign(&abs) {
            continue;
        }

        let is_teardown = matrix_methods
            .get(m.name.as_str())
            .is_some_and(|mm| mm.is_teardown)
            || is_structural_teardown_body(&abs, &fields);
        if is_teardown {
            has_teardown = true;
        }

        let mut ilvm_name = sanitize_lower_ident(&m.name, "op");
        let base_n = ilvm_name.clone();
        let mut suffix = 2usize;
        while !used_flow_names.insert(ilvm_name.clone()) {
            ilvm_name = format!("{base_n}_{suffix}");
            suffix += 1;
        }
        let ext_params = retain_used_ext_params(&abs, binder.params);
        let is_async = contains_checkpoint(&abs);
        let params: Vec<ExtractedParam> = m
            .params
            .iter()
            .map(|p| ExtractedParam {
                name: p.name.clone(),
                ty: p.ty.clone(),
                has_default: false,
            })
            .collect();

        flows.push(ExtractedFlow {
            source_name: m.name.clone(),
            ilvm_name,
            line: m.line,
            is_async,
            is_teardown,
            is_drop: false,
            is_mut_self: true,
            consumes_self: false,
            consumes_self_terminally: false,
            returns_result: !m.throws.is_empty(),
            params,
            ext_params,
            body: abs,
        });
    }

    for fld in &mut fields {
        if let Some(v) = init_overrides.get(&fld.source_name) {
            fld.init_expr = v.clone();
        }
    }

    // Collect `@ilvm-invariant` & `@ilvm-eventually` comment annotations
    let mut user_invariants: Vec<ExtractedInvariant> = Vec::new();
    let mut user_liveness: Vec<ExtractedLiveness> = Vec::new();
    let mut used_inv_ids: BTreeSet<String> = BTreeSet::new();
    let mut seen_inv_exprs: BTreeSet<String> = BTreeSet::new();
    let mut inv_seq = 1usize;
    let mut live_seq = 1usize;
    collect_annotation_invariants(
        target_src,
        &[(target_cls.line, target_cls.end_line)],
        &fields,
        &ilvm_enums,
        has_teardown,
        false,
        &mut inv_seq,
        &mut live_seq,
        &mut used_inv_ids,
        &mut seen_inv_exprs,
        &mut user_invariants,
        &mut user_liveness,
    )?;

    // Mine sound relational Java `assert` statements
    let mut assert_seq = 1usize;
    let mut mined_asserts = Vec::new();
    for m in &target_cls.methods {
        if m.is_static {
            continue;
        }
        let in_inv_method = m.name.to_ascii_lowercase().contains("invariant");
        let shadowed: BTreeSet<String> = m.params.iter().map(|p| p.name.clone()).collect();
        collect_java_asserts_stmts(
            &m.body,
            &field_map,
            &shadowed,
            &java_enum_variant_map,
            in_inv_method,
            &mut mined_asserts,
        );
    }
    for (cond, line, in_inv) in mined_asserts {
        push_mined_assertion_cond(
            &cond,
            line,
            in_inv,
            &fields,
            &mut assert_seq,
            &mut used_inv_ids,
            &mut seen_inv_exprs,
            &mut user_invariants,
        );
    }

    flows.truncate(MAX_FLOWS_PER_TYPE);
    Ok(ExtractedFsm {
        file: matrix.file.clone(),
        line: matrix.line,
        language: Language::Java,
        type_name: matrix.type_name.clone(),
        module_name: to_snake_module(&matrix.type_name),
        enums: ilvm_enums,
        fields,
        has_teardown,
        ctor_name: Some(matrix.type_name.clone()),
        ctor_params,
        is_default_constructible,
        flows,
        user_invariants,
        user_liveness,
        adopted_fields: BTreeSet::new(),
        overwritten_presence_fields: BTreeSet::new(),
        ilvm_source: String::new(),
    })
}

struct JavaLowerEnv<'a> {
    field_map: &'a BTreeMap<String, ExtractedField>,
    field_types: &'a BTreeMap<String, String>,
    enum_variants: &'a BTreeMap<(String, String), String>,
    helpers: &'a BTreeMap<String, Vec<AbsStmt>>,
    super_clears: &'a BTreeMap<String, Vec<AbsStmt>>,
}

#[derive(Default, Clone)]
struct JavaTryCtx {
    finally_stmts: Vec<AbsStmt>,
    catch_err_stmts: Vec<AbsStmt>,
    catch_interrupt_stmts: Vec<AbsStmt>,
}

fn collect_java_super_clears(
    target_cls: &JavaClassDecl,
    target_jf: &JavaFile,
    parsed_java: &[(String, &str, JavaFile)],
    field_map: &BTreeMap<String, ExtractedField>,
    field_types: &BTreeMap<String, String>,
    enum_variants: &BTreeMap<(String, String), String>,
) -> BTreeMap<String, Vec<AbsStmt>> {
    let mut out = BTreeMap::new();
    let Some(ref sup_name) = target_cls.superclass else {
        return out;
    };
    let parent_cls = target_jf
        .classes
        .iter()
        .find(|c| c.name == *sup_name)
        .or_else(|| {
            parsed_java.iter().find_map(|(_, _, jf)| {
                if jf.package == target_jf.package
                    || target_jf
                        .imports
                        .iter()
                        .any(|i| i.path.ends_with(&format!(".{sup_name}")) || i.is_wildcard)
                {
                    jf.classes.iter().find(|c| c.name == *sup_name)
                } else {
                    None
                }
            })
        })
        .or_else(|| {
            parsed_java
                .iter()
                .find_map(|(_, _, jf)| jf.classes.iter().find(|c| c.name == *sup_name))
        });

    let Some(pcls) = parent_cls else {
        return out;
    };
    let empty_map = BTreeMap::new();
    let env = JavaLowerEnv {
        field_map,
        field_types,
        enum_variants,
        helpers: &empty_map,
        super_clears: &empty_map,
    };
    for m in &pcls.methods {
        if m.is_constructor || m.is_static {
            continue;
        }
        let mut shadowed: BTreeSet<String> = m.params.iter().map(|p| p.name.clone()).collect();
        let mut local_types = BTreeMap::new();
        let mut binder = ExtCondBinder::new();
        let mut cp_count = 0usize;
        let mut abs = Vec::new();
        let mut ctx = JavaTryCtx::default();
        lower_java_stmts(
            &m.body,
            &env,
            Some(&m.name),
            &mut shadowed,
            &mut local_types,
            &mut ctx,
            &mut binder,
            &mut cp_count,
            &mut abs,
        );
        let abs = prune_noop_stmts(abs);
        if has_effect_or_assign(&abs) {
            out.insert(m.name.clone(), abs);
        }
    }
    out
}

fn java_expr_field(
    expr: &JavaExpr,
    field_map: &BTreeMap<String, ExtractedField>,
    shadowed: &BTreeSet<String>,
) -> Option<String> {
    match expr {
        JavaExpr::FieldAccess { object, field, .. }
            if matches!(object.as_ref(), JavaExpr::This { .. }) =>
        {
            field_map.contains_key(field).then(|| field.clone())
        }
        JavaExpr::Ident { name, .. }
            if !shadowed.contains(name) && field_map.contains_key(name) =>
        {
            Some(name.clone())
        }
        _ => None,
    }
}

fn java_rhs_for_field(
    expr: &JavaExpr,
    fld: &ExtractedField,
    enum_variants: &BTreeMap<(String, String), String>,
) -> Option<String> {
    match &fld.domain {
        ExtractedFieldDomain::Bool => match expr {
            JavaExpr::Bool { value, .. } => Some(value.to_string()),
            _ => None,
        },
        ExtractedFieldDomain::Enum { enum_name, .. } => {
            let (raw_enum, raw_var) = match expr {
                JavaExpr::FieldAccess { object, field, .. } => {
                    (Some(java_simple_type_name(&object.compact_text())), field.as_str())
                }
                JavaExpr::Ident { name, .. } => (None, name.as_str()),
                _ => return None,
            };
            if let Some(re) = raw_enum
                && let Some(cv) = enum_variants.get(&(re, raw_var.to_string()))
            {
                return Some(cv.clone());
            }
            // Match by unique enum_name
            enum_variants
                .iter()
                .find(|((en, rv), _)| {
                    sanitize_pascal_ident(en, "E") == *enum_name && rv == raw_var
                })
                .map(|(_, cv)| cv.clone())
        }
        ExtractedFieldDomain::Presence => match expr {
            JavaExpr::Null { .. } => Some("false".to_string()),
            JavaExpr::Bool { value, .. } => Some(value.to_string()),
            JavaExpr::Call {
                receiver: Some(r),
                method,
                ..
            } if matches!(r.as_ref(), JavaExpr::Ident { name, .. } if name == "Optional")
                && method == "empty" =>
            {
                Some("false".to_string())
            }
            _ => Some("true".to_string()),
        },
        ExtractedFieldDomain::Occupancy => match expr {
            JavaExpr::Null { .. } => Some("false".to_string()),
            JavaExpr::New { args, .. } if args.is_empty() => Some("false".to_string()),
            _ => None,
        },
    }
}

fn extract_java_cond(
    expr: &JavaExpr,
    field_map: &BTreeMap<String, ExtractedField>,
    shadowed: &BTreeSet<String>,
    enum_variants: &BTreeMap<(String, String), String>,
    binder: &mut ExtCondBinder,
) -> Option<AbsCond> {
    match expr {
        JavaExpr::Unary { op, expr: inner, .. } if op == "!" => {
            let sub = extract_java_cond(inner, field_map, shadowed, enum_variants, binder)?;
            Some(AbsCond::Not(Box::new(sub)))
        }
        JavaExpr::Binary {
            op, left, right, ..
        } if op == "&&" || op == "||" => {
            let l = extract_java_cond(left, field_map, shadowed, enum_variants, binder)?;
            let r = extract_java_cond(right, field_map, shadowed, enum_variants, binder)?;
            if op == "&&" {
                Some(AbsCond::And(Box::new(l), Box::new(r)))
            } else {
                Some(AbsCond::Or(Box::new(l), Box::new(r)))
            }
        }
        JavaExpr::Binary {
            op, left, right, ..
        } if op == "==" || op == "!=" => {
            let is_eq = op == "==";
            if let Some(fname) = java_expr_field(left, field_map, shadowed)
                && let Some(fld) = field_map.get(&fname)
            {
                if let ExtractedFieldDomain::Enum { .. } = &fld.domain
                    && let Some(v) = java_rhs_for_field(right, fld, enum_variants)
                {
                    return Some(if is_eq {
                        AbsCond::FieldEnumEq {
                            ilvm_field: fld.ilvm_name.clone(),
                            variant: v,
                        }
                    } else {
                        AbsCond::FieldEnumNe {
                            ilvm_field: fld.ilvm_name.clone(),
                            variant: v,
                        }
                    });
                }
                if let Some(v) = java_rhs_for_field(right, fld, enum_variants) {
                    let expected = v == "true";
                    return Some(AbsCond::FieldBool {
                        ilvm_field: fld.ilvm_name.clone(),
                        expected: if is_eq { expected } else { !expected },
                    });
                }
            }
            // `col.size() == 0` / `col.size() != 0`
            if let JavaExpr::Call {
                receiver: Some(r),
                method,
                ..
            } = left.as_ref()
                && method == "size"
                && let Some(fname) = java_expr_field(r, field_map, shadowed)
                && let Some(fld) = field_map.get(&fname)
                && matches!(right.as_ref(), JavaExpr::Int { raw, .. } if raw == "0")
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: !is_eq,
                });
            }
            binder.bind(expr.compact_text())
        }
        JavaExpr::Binary {
            op, left, right, ..
        } if op == ">" || op == ">=" => {
            if let JavaExpr::Call {
                receiver: Some(r),
                method,
                ..
            } = left.as_ref()
                && method == "size"
                && let Some(fname) = java_expr_field(r, field_map, shadowed)
                && let Some(fld) = field_map.get(&fname)
                && matches!(right.as_ref(), JavaExpr::Int { raw, .. } if raw == "0" || raw == "1")
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: true,
                });
            }
            binder.bind(expr.compact_text())
        }
        JavaExpr::Call {
            receiver: Some(r),
            method,
            ..
        } => {
            if let Some(fname) = java_expr_field(r, field_map, shadowed)
                && let Some(fld) = field_map.get(&fname)
            {
                match method.as_str() {
                    "get" | "isPresent" => {
                        return Some(AbsCond::FieldBool {
                            ilvm_field: fld.ilvm_name.clone(),
                            expected: true,
                        });
                    }
                    "isEmpty" => {
                        return Some(AbsCond::FieldBool {
                            ilvm_field: fld.ilvm_name.clone(),
                            expected: false,
                        });
                    }
                    _ => {}
                }
            }
            binder.bind(expr.compact_text())
        }
        _ => {
            if let Some(fname) = java_expr_field(expr, field_map, shadowed)
                && let Some(fld) = field_map.get(&fname)
            {
                return Some(AbsCond::FieldBool {
                    ilvm_field: fld.ilvm_name.clone(),
                    expected: true,
                });
            }
            binder.bind(expr.compact_text())
        }
    }
}

fn java_call_is_blocking(
    receiver: Option<&JavaExpr>,
    method: &str,
    args: &[JavaExpr],
    env: &JavaLowerEnv<'_>,
    shadowed: &BTreeSet<String>,
    local_types: &BTreeMap<String, String>,
) -> bool {
    match method {
        "sleep" | "await" | "awaitTermination" | "take" | "lockInterruptibly" | "join" | "wait" => {
            true
        }
        "get" if matches!(args.len(), 0 | 2) => {
            let Some(r) = receiver else {
                return false;
            };
            if let Some(fname) = java_expr_field(r, env.field_map, shadowed)
                && let Some(fty) = env.field_types.get(&fname)
            {
                return matches!(
                    fty.as_str(),
                    "Future" | "CompletableFuture" | "ScheduledFuture" | "FutureTask"
                );
            }
            if let JavaExpr::Ident { name, .. } = r
                && let Some(lty) = local_types.get(name)
            {
                return matches!(
                    lty.as_str(),
                    "Future" | "CompletableFuture" | "ScheduledFuture" | "FutureTask"
                );
            }
            false
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_java_stmts(
    stmts: &[JavaStmt],
    env: &JavaLowerEnv<'_>,
    current_method: Option<&str>,
    shadowed: &mut BTreeSet<String>,
    local_types: &mut BTreeMap<String, String>,
    ctx: &mut JavaTryCtx,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    for stmt in stmts {
        match stmt {
            JavaStmt::Block { stmts, .. } | JavaStmt::Synchronized { body: stmts, .. } => {
                let saved_s = shadowed.clone();
                let saved_t = local_types.clone();
                lower_java_stmts(
                    stmts,
                    env,
                    current_method,
                    shadowed,
                    local_types,
                    ctx,
                    binder,
                    cp_count,
                    out,
                );
                *shadowed = saved_s;
                *local_types = saved_t;
            }
            JavaStmt::LocalVar { ty, decls, .. } => {
                let sty = java_simple_type_name(ty);
                for (name, init) in decls {
                    if let Some(e) = init {
                        lower_java_expr(
                            e,
                            env,
                            current_method,
                            shadowed,
                            local_types,
                            ctx,
                            binder,
                            cp_count,
                            out,
                        );
                    }
                    shadowed.insert(name.clone());
                    if !sty.is_empty() {
                        local_types.insert(name.clone(), sty.clone());
                    }
                }
            }
            JavaStmt::Expr { expr, .. } => {
                lower_java_expr(
                    expr,
                    env,
                    current_method,
                    shadowed,
                    local_types,
                    ctx,
                    binder,
                    cp_count,
                    out,
                );
            }
            JavaStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if let Some(c) =
                    extract_java_cond(cond, env.field_map, shadowed, env.enum_variants, binder)
                {
                    let mut t_out = Vec::new();
                    let mut ts = shadowed.clone();
                    let mut tt = local_types.clone();
                    lower_java_stmts(
                        then_body,
                        env,
                        current_method,
                        &mut ts,
                        &mut tt,
                        ctx,
                        binder,
                        cp_count,
                        &mut t_out,
                    );
                    let mut e_out = Vec::new();
                    let mut es = shadowed.clone();
                    let mut et = local_types.clone();
                    lower_java_stmts(
                        else_body,
                        env,
                        current_method,
                        &mut es,
                        &mut et,
                        ctx,
                        binder,
                        cp_count,
                        &mut e_out,
                    );
                    if branch_is_meaningful(&c, &t_out, &e_out) {
                        out.push(AbsStmt::If {
                            cond: c,
                            then_body: t_out,
                            else_body: e_out,
                        });
                    }
                }
            }
            JavaStmt::Switch {
                selector, cases, ..
            } => {
                if let Some(fname) = java_expr_field(selector, env.field_map, shadowed)
                    && let Some(fld) = env.field_map.get(&fname)
                {
                    let mut chain: Vec<AbsStmt> = Vec::new();
                    for clause in cases.iter().rev() {
                        let mut c_out = Vec::new();
                        let mut cs = shadowed.clone();
                        let mut ct = local_types.clone();
                        lower_java_stmts(
                            &clause.body,
                            env,
                            current_method,
                            &mut cs,
                            &mut ct,
                            ctx,
                            binder,
                            cp_count,
                            &mut c_out,
                        );
                        if clause.is_default {
                            chain = c_out;
                        } else {
                            let mut combined: Option<AbsCond> = None;
                            for lab in &clause.labels {
                                let part = match &fld.domain {
                                    ExtractedFieldDomain::Enum { .. } => {
                                        java_rhs_for_field(lab, fld, env.enum_variants).map(|v| {
                                            AbsCond::FieldEnumEq {
                                                ilvm_field: fld.ilvm_name.clone(),
                                                variant: v,
                                            }
                                        })
                                    }
                                    _ => java_rhs_for_field(lab, fld, env.enum_variants).map(|v| {
                                        AbsCond::FieldBool {
                                            ilvm_field: fld.ilvm_name.clone(),
                                            expected: v == "true",
                                        }
                                    }),
                                };
                                if let Some(p) = part {
                                    combined = Some(match combined {
                                        Some(prev) => AbsCond::Or(Box::new(prev), Box::new(p)),
                                        None => p,
                                    });
                                }
                            }
                            if let Some(cc) = combined {
                                chain = vec![AbsStmt::If {
                                    cond: cc,
                                    then_body: c_out,
                                    else_body: chain,
                                }];
                            }
                        }
                    }
                    out.extend(chain);
                }
            }
            JavaStmt::Try {
                resources,
                body,
                catches,
                finally_body,
                ..
            } => {
                let mut fin_stmts = Vec::new();
                if !finally_body.is_empty() {
                    let mut fs = shadowed.clone();
                    let mut ft = local_types.clone();
                    lower_java_stmts(
                        finally_body,
                        env,
                        current_method,
                        &mut fs,
                        &mut ft,
                        ctx,
                        binder,
                        cp_count,
                        &mut fin_stmts,
                    );
                }
                let mut catch_err = Vec::new();
                let mut catch_intr = Vec::new();
                for cc in catches {
                    let mut cs = shadowed.clone();
                    let mut ct = local_types.clone();
                    let mut c_out = Vec::new();
                    lower_java_stmts(
                        &cc.body,
                        env,
                        current_method,
                        &mut cs,
                        &mut ct,
                        ctx,
                        binder,
                        cp_count,
                        &mut c_out,
                    );
                    if catch_err.is_empty() {
                        catch_err = c_out.clone();
                    }
                    if cc.types.iter().any(|t| {
                        matches!(
                            t.as_str(),
                            "InterruptedException" | "Throwable" | "Exception"
                        )
                    }) && catch_intr.is_empty()
                    {
                        catch_intr = c_out;
                    }
                }
                let mut inner_ctx = JavaTryCtx {
                    finally_stmts: {
                        let mut v = fin_stmts.clone();
                        v.extend(ctx.finally_stmts.iter().cloned());
                        v
                    },
                    catch_err_stmts: catch_err,
                    catch_interrupt_stmts: catch_intr,
                };
                let saved_s = shadowed.clone();
                let saved_t = local_types.clone();
                lower_java_stmts(
                    resources,
                    env,
                    current_method,
                    shadowed,
                    local_types,
                    &mut inner_ctx,
                    binder,
                    cp_count,
                    out,
                );
                lower_java_stmts(
                    body,
                    env,
                    current_method,
                    shadowed,
                    local_types,
                    &mut inner_ctx,
                    binder,
                    cp_count,
                    out,
                );
                *shadowed = saved_s;
                *local_types = saved_t;
                if !ends_with_abs_return(out) {
                    out.extend(fin_stmts);
                }
            }
            JavaStmt::Throw { .. } => {
                out.extend(ctx.finally_stmts.iter().cloned());
                out.push(AbsStmt::ReturnErr("java_throw".to_string()));
            }
            JavaStmt::Return { value, .. } => {
                if let Some(v) = value {
                    lower_java_expr(
                        v,
                        env,
                        current_method,
                        shadowed,
                        local_types,
                        ctx,
                        binder,
                        cp_count,
                        out,
                    );
                }
                out.extend(ctx.finally_stmts.iter().cloned());
                out.push(AbsStmt::ReturnOk);
            }
            JavaStmt::Assert { cond, .. } => {
                let mut b2 = ExtCondBinder::new();
                if let Some(c) =
                    extract_java_cond(cond, env.field_map, shadowed, env.enum_variants, &mut b2)
                    && !cond_has_external_param(&c)
                {
                    out.push(AbsStmt::If {
                        cond: AbsCond::Not(Box::new(c)),
                        then_body: vec![AbsStmt::ReturnErr("assert_failed".to_string())],
                        else_body: Vec::new(),
                    });
                }
            }
            JavaStmt::Loop { body, .. } => {
                lower_java_stmts(
                    body,
                    env,
                    current_method,
                    shadowed,
                    local_types,
                    ctx,
                    binder,
                    cp_count,
                    out,
                );
            }
            JavaStmt::Branch { .. } => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_java_expr(
    expr: &JavaExpr,
    env: &JavaLowerEnv<'_>,
    current_method: Option<&str>,
    shadowed: &BTreeSet<String>,
    local_types: &BTreeMap<String, String>,
    ctx: &JavaTryCtx,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    match expr {
        JavaExpr::Assign { left, right, .. } => {
            lower_java_expr(
                right,
                env,
                current_method,
                shadowed,
                local_types,
                ctx,
                binder,
                cp_count,
                out,
            );
            if let Some(fname) = java_expr_field(left, env.field_map, shadowed)
                && let Some(fld) = env.field_map.get(&fname)
                && let Some(v) = java_rhs_for_field(right, fld, env.enum_variants)
            {
                out.push(AbsStmt::Assign {
                    ilvm_field: fld.ilvm_name.clone(),
                    expr: v,
                });
            }
        }
        JavaExpr::Call {
            line,
            receiver,
            method,
            args,
        } => {
            if java_call_is_blocking(
                receiver.as_deref(),
                method,
                args,
                env,
                shadowed,
                local_types,
            ) && *cp_count < MAX_CHECKPOINTS_PER_FLOW
            {
                *cp_count += 1;
                let mut on_error = ctx.catch_err_stmts.clone();
                on_error.extend(ctx.finally_stmts.iter().cloned());
                if !ends_with_abs_return(&on_error) {
                    on_error.push(AbsStmt::ReturnErr("java_io_err".to_string()));
                }
                let mut on_cancel = ctx.catch_interrupt_stmts.clone();
                on_cancel.extend(ctx.finally_stmts.iter().cloned());
                if !ends_with_abs_return(&on_cancel) {
                    on_cancel.push(AbsStmt::ReturnErr("interrupted".to_string()));
                }
                out.push(AbsStmt::IoCheckpoint {
                    line: *line,
                    reason: format!("java_{method}"),
                    on_error,
                    on_cancel,
                });
            }

            match receiver.as_deref() {
                None | Some(JavaExpr::This { .. }) => {
                    if current_method != Some(method.as_str())
                        && let Some(hstmts) = env.helpers.get(method.as_str())
                    {
                        inline_helper_stmts(hstmts, binder, cp_count, out);
                    }
                }
                Some(JavaExpr::Super { .. }) => {
                    if let Some(sstmts) = env.super_clears.get(method.as_str()) {
                        out.extend(sstmts.iter().cloned());
                    }
                }
                Some(r) => {
                    if let Some(fname) = java_expr_field(r, env.field_map, shadowed)
                        && let Some(fld) = env.field_map.get(&fname)
                    {
                        match method.as_str() {
                            "set" | "lazySet" | "getAndSet" => {
                                if let Some(a0) = args.first()
                                    && let Some(v) = java_rhs_for_field(a0, fld, env.enum_variants)
                                {
                                    out.push(AbsStmt::Assign {
                                        ilvm_field: fld.ilvm_name.clone(),
                                        expr: v,
                                    });
                                }
                            }
                            "compareAndSet" | "weakCompareAndSet" => {
                                if let Some(a1) = args.get(1)
                                    && let Some(v) = java_rhs_for_field(a1, fld, env.enum_variants)
                                {
                                    out.push(AbsStmt::Assign {
                                        ilvm_field: fld.ilvm_name.clone(),
                                        expr: v,
                                    });
                                }
                            }
                            "put" | "putIfAbsent" | "add" | "addAll" | "offer" | "push"
                            | "schedule" | "submit" | "execute" | "lock" | "acquire" => {
                                out.push(AbsStmt::Assign {
                                    ilvm_field: fld.ilvm_name.clone(),
                                    expr: "true".to_string(),
                                });
                            }
                            "clear" | "close" | "cancel" | "shutdown" | "shutdownNow"
                            | "dispose" | "destroy" | "abort" | "stop" | "release"
                            | "unlock" | "disconnect" => {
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
            for a in args {
                lower_java_expr(
                    a,
                    env,
                    current_method,
                    shadowed,
                    local_types,
                    ctx,
                    binder,
                    cp_count,
                    out,
                );
            }
        }
        _ => {}
    }
}

fn collect_java_asserts_stmts(
    stmts: &[JavaStmt],
    field_map: &BTreeMap<String, ExtractedField>,
    shadowed: &BTreeSet<String>,
    enum_variants: &BTreeMap<(String, String), String>,
    in_inv_method: bool,
    out: &mut Vec<(AbsCond, usize, bool)>,
) {
    for st in stmts {
        match st {
            JavaStmt::Block { stmts, .. } | JavaStmt::Synchronized { body: stmts, .. } => {
                collect_java_asserts_stmts(
                    stmts,
                    field_map,
                    shadowed,
                    enum_variants,
                    in_inv_method,
                    out,
                );
            }
            JavaStmt::Assert { line, cond } => {
                let mut binder = ExtCondBinder::new();
                if let Some(c) =
                    extract_java_cond(cond, field_map, shadowed, enum_variants, &mut binder)
                    && !cond_has_external_param(&c)
                {
                    out.push((c, *line, in_inv_method));
                }
            }
            JavaStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let pure_assert_then = !then_body.is_empty()
                    && else_body.is_empty()
                    && then_body.iter().all(|s| matches!(s, JavaStmt::Assert { .. }));
                if pure_assert_then {
                    let mut binder = ExtCondBinder::new();
                    if let Some(guard_cond) =
                        extract_java_cond(cond, field_map, shadowed, enum_variants, &mut binder)
                        && !cond_has_external_param(&guard_cond)
                    {
                        let mut inner = Vec::new();
                        collect_java_asserts_stmts(
                            then_body,
                            field_map,
                            shadowed,
                            enum_variants,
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
                        continue;
                    }
                }
                collect_java_asserts_stmts(
                    then_body,
                    field_map,
                    shadowed,
                    enum_variants,
                    in_inv_method,
                    out,
                );
                collect_java_asserts_stmts(
                    else_body,
                    field_map,
                    shadowed,
                    enum_variants,
                    in_inv_method,
                    out,
                );
            }
            _ => {}
        }
    }
}
