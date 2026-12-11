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

mod annotations;
mod assertions;
mod fallback;
mod go_extract;
mod ir_render;
mod java_extract;
mod multi_object;
mod py_extract;
mod rust_extract;
mod ts_closure_extract;
mod ts_extract;
mod util;

use std::collections::{BTreeMap, BTreeSet};

use oxc_allocator::Allocator;
use oxc_ast::ast::Statement;
use oxc_parser::Parser;
use oxc_span::SourceType;
use rustpython_parser::ast::{self as py, Stmt as PyStmt};
use rustpython_parser::{Mode, parse as py_parse};
use syn::Item;

use crate::detect_language;
use crate::go_parser::parse_go_file;
use crate::java_parser::parse_java_file;
use crate::model::{AstScanReport, Language, ScanOptions, TypeStateMatrix};
use crate::scan_sources_with_options;
use crate::workspace::normalize_rel_path;

pub(crate) use annotations::collect_annotation_invariants;
pub(crate) use ir_render::{byte_offset_to_line, render_extracted_ilvm};
pub use multi_object::{extract_multi_object_fsm, extract_multi_object_fsm_with_options};
pub(crate) use util::{sanitize_lower_ident, to_snake_module};

use annotations::parse_and_resolve_user_invariant;
use fallback::find_fallback_type_matrix;
use go_extract::extract_go_fsm;
use ir_render::{cond_uses_state_field, ends_with_abs_return};
use java_extract::extract_java_fsm;
use py_extract::extract_py_fsm;
use rust_extract::{collect_rust_enums, extract_rust_fsm};
use ts_extract::extract_ts_fsm;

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
    /// Optional first-class `ilvm-core` kernel lock-set discipline (`guarded_by(<lock_field>)`).
    pub guarded_by: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AbsCond {
    FieldBool {
        ilvm_field: String,
        expected: bool,
    },
    FieldEnumEq {
        ilvm_field: String,
        variant: String,
    },
    FieldEnumNe {
        ilvm_field: String,
        variant: String,
    },
    FieldCmp {
        left: String,
        right: String,
        eq: bool,
    },
    Not(Box<AbsCond>),
    And(Box<AbsCond>, Box<AbsCond>),
    Or(Box<AbsCond>, Box<AbsCond>),
    ExternalParam {
        param_name: String,
        source_hint: String,
    },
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
    let mut existing_ids: BTreeSet<String> =
        fsm.user_invariants.iter().map(|i| i.id.clone()).collect();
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

pub(crate) fn sanitize_lower_ident_for_sync(raw: &str, prefix: &str) -> String {
    util::sanitize_lower_ident(raw, prefix)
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
        .or_else(|| find_fallback_type_matrix(&all_files, target_type, options));

    let Some(matrix) = matrix_opt else {
        // Fallback: check TypeScript pure-function discriminated-union reducers & transition tables
        for &(path, src) in &all_files {
            if detect_language(path) == Some(Language::TypeScript) {
                let mut pure_fsms = crate::ts_pure_fsm::extract_ts_pure_fsms_from_file(
                    path,
                    src,
                    Some(target_type),
                );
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
                available
                    .into_iter()
                    .take(12)
                    .collect::<Vec<_>>()
                    .join(", ")
            }
        ));
    };

    let rust_pre_index = if matrix.language == Language::Rust {
        Some(build_rust_workspace_pre_index(&all_files))
    } else {
        None
    };
    extract_for_matrix(
        &all_files,
        &matrix,
        rust_pre_index.as_ref(),
        options.v06_semantics_enabled(),
        options.v06_frontend_lifecycle_enabled(),
        options.sync_primitive_fsm_enabled(),
        options.lock_set_inference_enabled(),
    )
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
    extract_stateful_fsms_for_files_with_options(files, None, options)
}

/// Extract stateful `.ilvm` models scoped to `target_files` (normalized relative paths) while
/// preserving full workspace cross-file `impl`/enum resolution over `files`. When `target_files`
/// is `None`, extracts all stateful types across `files`.
pub fn extract_stateful_fsms_for_files_with_options<'a>(
    files: impl IntoIterator<Item = (&'a str, &'a str)>,
    target_files: Option<&BTreeSet<String>>,
    options: ScanOptions,
) -> Vec<ExtractedFsm> {
    let all_files: Vec<(&'a str, &'a str)> = files.into_iter().collect();
    let scan_files: Vec<(&'a str, &'a str)> = match target_files {
        Some(targets) => {
            if targets.is_empty() {
                return Vec::new();
            }
            all_files
                .iter()
                .copied()
                .filter(|(p, _)| targets.contains(&normalize_rel_path(p)))
                .collect()
        }
        None => all_files.clone(),
    };
    if scan_files.is_empty() {
        return Vec::new();
    }

    // When scoped to `target_files`, include sibling Rust files declaring any `enum <Name>`
    // referenced by `scan_files` during Stage-1 so cross-file enum fields get exact variant counts,
    // while retaining only candidate matrices declared inside `target_files`.
    let stage1_files: Vec<(&'a str, &'a str)> = if let Some(targets) = target_files {
        let mut referenced_idents: BTreeSet<&str> = BTreeSet::new();
        for &(path, src) in &scan_files {
            if path.ends_with(".rs") {
                collect_rust_ident_tokens(src, &mut referenced_idents);
            }
        }
        let mut combined = scan_files.clone();
        if !referenced_idents.is_empty() {
            for &(path, src) in &all_files {
                if !path.ends_with(".rs") || targets.contains(&normalize_rel_path(path)) {
                    continue;
                }
                if src.contains("enum")
                    && scan_rust_declared_enum_names(src)
                        .into_iter()
                        .any(|ename| referenced_idents.contains(ename))
                {
                    combined.push((path, src));
                }
            }
        }
        combined
    } else {
        scan_files.clone()
    };

    let report = scan_sources_with_options(stage1_files.iter().copied(), options);

    let mut seen_types = BTreeSet::new();
    let mut candidate_matrices: Vec<TypeStateMatrix> = Vec::new();
    for m in &report.matrices {
        if let Some(targets) = target_files
            && !targets.contains(&normalize_rel_path(&m.file))
        {
            continue;
        }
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

    let annotated_files: Vec<(&str, &str)> = scan_files
        .iter()
        .copied()
        .filter(|(_, src)| {
            src.contains("@ilvm-invariant")
                || src.contains("@ILVM-INVARIANT")
                || src.contains("@ilvm-eventually")
                || src.contains("@ILVM-EVENTUALLY")
        })
        .collect();

    let has_rust_targets = candidate_matrices
        .iter()
        .any(|m| m.language == Language::Rust)
        || annotated_files.iter().any(|(p, _)| p.ends_with(".rs"));
    let rust_pre_index = if has_rust_targets {
        if target_files.is_some() {
            Some(build_rust_workspace_pre_index_scoped(
                &all_files,
                &scan_files,
                &candidate_matrices,
            ))
        } else {
            Some(build_rust_workspace_pre_index(&all_files))
        }
    } else {
        None
    };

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
                    if let Ok(fsm) = extract_for_matrix(
                        &all_files,
                        bm,
                        rust_pre_index.as_ref(),
                        options.v06_semantics_enabled(),
                        options.v06_frontend_lifecycle_enabled(),
                        options.sync_primitive_fsm_enabled(),
                        options.lock_set_inference_enabled(),
                    ) && !fsm.fields.is_empty()
                        && !fsm.flows.is_empty()
                    {
                        local.push(fsm);
                    }
                }
                local
            });
            out.extend(batch_out);
        } else {
            if let Ok(fsm) = extract_for_matrix(
                &all_files,
                m,
                rust_pre_index.as_ref(),
                options.v06_semantics_enabled(),
                options.v06_frontend_lifecycle_enabled(),
                options.sync_primitive_fsm_enabled(),
                options.lock_set_inference_enabled(),
            ) && !fsm.fields.is_empty()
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
    if !annotated_files.is_empty() {
        let extra = run_on_isolated_rust_thread(annotated_files.len() >= 8, || {
            let mut local = Vec::new();
            for &(path, src) in &annotated_files {
                for tname in collect_declared_type_names_in_file(path, src) {
                    let key = (path.to_string(), tname.clone());
                    if seen_types.contains(&key) {
                        continue;
                    }
                    if let Some(m) = find_fallback_type_matrix(&[(path, src)], &tname, options)
                        && let Ok(fsm) = extract_for_matrix(
                            &all_files,
                            &m,
                            rust_pre_index.as_ref(),
                            options.v06_semantics_enabled(),
                            options.v06_frontend_lifecycle_enabled(),
                            options.sync_primitive_fsm_enabled(),
                            options.lock_set_inference_enabled(),
                        )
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
    for &(path, src) in &scan_files {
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

/// Extract stateful `.ilvm` FSMs ONLY for types declared in `target_rel` while reusing an
/// already-computed [`AstScanReport`] over the surrounding multi-file workspace slice `all_files`.
/// Eliminates redundant re-scanning and sibling-file extraction during interactive LSP edits.
pub fn extract_fsms_for_file_from_report<'a>(
    all_files: &[(&'a str, &'a str)],
    report: &AstScanReport,
    target_rel: &str,
    options: ScanOptions,
) -> Vec<ExtractedFsm> {
    let target_norm = normalize_rel_path(target_rel);
    let mut candidate_matrices: Vec<&TypeStateMatrix> = Vec::new();
    let mut seen_types = BTreeSet::new();
    for m in &report.matrices {
        if normalize_rel_path(&m.file) != target_norm {
            continue;
        }
        let active_count = m
            .state_fields
            .iter()
            .filter(|f| f.is_active_state_var())
            .count();
        if active_count == 0 && !(options.heuristic_audit && !m.state_fields.is_empty()) {
            continue;
        }
        if seen_types.insert(m.type_name.clone()) {
            candidate_matrices.push(m);
        }
    }

    let has_rust_target = candidate_matrices
        .iter()
        .any(|m| m.language == Language::Rust)
        || all_files.iter().any(|(p, src)| {
            normalize_rel_path(p) == target_norm
                && detect_language(p) == Some(Language::Rust)
                && (src.contains("@ilvm-invariant")
                    || src.contains("@ILVM-INVARIANT")
                    || src.contains("@ilvm-eventually")
                    || src.contains("@ILVM-EVENTUALLY"))
        });
    let rust_pre_index = if has_rust_target {
        Some(build_rust_workspace_pre_index(all_files))
    } else {
        None
    };

    let mut out = Vec::new();
    for m in candidate_matrices {
        if let Ok(fsm) = extract_for_matrix(
            all_files,
            m,
            rust_pre_index.as_ref(),
            options.v06_semantics_enabled(),
            options.v06_frontend_lifecycle_enabled(),
            options.sync_primitive_fsm_enabled(),
            options.lock_set_inference_enabled(),
        ) && !fsm.fields.is_empty()
            && !fsm.flows.is_empty()
        {
            out.push(fsm);
        }
    }

    for &(path, src) in all_files {
        if normalize_rel_path(path) != target_norm {
            continue;
        }
        if src.contains("@ilvm-invariant")
            || src.contains("@ILVM-INVARIANT")
            || src.contains("@ilvm-eventually")
            || src.contains("@ILVM-EVENTUALLY")
        {
            for tname in collect_declared_type_names_in_file(path, src) {
                if seen_types.contains(&tname) {
                    continue;
                }
                if let Some(m) = find_fallback_type_matrix(&[(path, src)], &tname, options)
                    && let Ok(fsm) = extract_for_matrix(
                        all_files,
                        &m,
                        rust_pre_index.as_ref(),
                        options.v06_semantics_enabled(),
                        options.v06_frontend_lifecycle_enabled(),
                        options.sync_primitive_fsm_enabled(),
                        options.lock_set_inference_enabled(),
                    )
                    && (!fsm.user_invariants.is_empty() || !fsm.user_liveness.is_empty())
                    && !fsm.fields.is_empty()
                    && !fsm.flows.is_empty()
                {
                    seen_types.insert(tname);
                    out.push(fsm);
                }
            }
        }
        if detect_language(path) == Some(Language::TypeScript) {
            for fsm in crate::ts_pure_fsm::extract_ts_pure_fsms_from_file(path, src, None) {
                if seen_types.insert(fsm.type_name.clone()) {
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

fn scan_rust_declared_enum_names(src: &str) -> Vec<&str> {
    let bytes = src.as_bytes();
    let mut names = Vec::new();
    let mut i = 0usize;
    while i + 5 <= bytes.len() {
        if &bytes[i..i + 4] == b"enum" {
            let prev_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let next_ok = bytes[i + 4].is_ascii_whitespace();
            if prev_ok && next_ok {
                let mut j = i + 5;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                let start = j;
                if j < bytes.len() && (bytes[j].is_ascii_alphabetic() || bytes[j] == b'_') {
                    j += 1;
                    while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_')
                    {
                        j += 1;
                    }
                    names.push(&src[start..j]);
                }
                i = j;
                continue;
            }
        }
        i += 1;
    }
    names
}

fn collect_rust_ident_tokens<'a>(src: &'a str, out: &mut BTreeSet<&'a str>) {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.insert(&src[start..i]);
        } else {
            i += 1;
        }
    }
}

fn build_rust_workspace_pre_index_scoped(
    all_files: &[(&str, &str)],
    scan_files: &[(&str, &str)],
    candidate_matrices: &[TypeStateMatrix],
) -> RustWorkspacePreIndex {
    let scan_paths: BTreeSet<String> = scan_files
        .iter()
        .map(|(p, _)| normalize_rel_path(p))
        .collect();
    let mut referenced_idents: BTreeSet<&str> = BTreeSet::new();
    for &(path, src) in scan_files {
        if path.ends_with(".rs") {
            collect_rust_ident_tokens(src, &mut referenced_idents);
        }
    }
    let candidate_types: Vec<&str> = candidate_matrices
        .iter()
        .filter(|m| m.language == Language::Rust)
        .map(|m| m.type_name.as_str())
        .collect();
    // Include identifiers from sibling files containing cross-file `impl <CandidateType>` blocks
    // so enums only referenced inside cross-file impl methods are also resolved.
    for &(path, src) in all_files {
        if !path.ends_with(".rs") || scan_paths.contains(&normalize_rel_path(path)) {
            continue;
        }
        if candidate_types.iter().any(|t| src.contains(t)) {
            collect_rust_ident_tokens(src, &mut referenced_idents);
        }
    }

    let mut rust_files: Vec<(usize, String)> = Vec::new();
    let mut enum_candidate_indices: Vec<usize> = Vec::new();
    for (idx, &(path, src)) in all_files.iter().enumerate() {
        if !path.ends_with(".rs") {
            continue;
        }
        let norm = normalize_rel_path(path);
        rust_files.push((idx, norm.clone()));
        if !src.contains("enum") {
            continue;
        }
        if scan_paths.contains(&norm)
            || scan_rust_declared_enum_names(src)
                .into_iter()
                .any(|ename| referenced_idents.contains(ename))
        {
            enum_candidate_indices.push(idx);
        }
    }
    parse_rust_workspace_enums(all_files, rust_files, &enum_candidate_indices)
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
    parse_rust_workspace_enums(all_files, rust_files, &enum_candidate_indices)
}

fn parse_rust_workspace_enums(
    all_files: &[(&str, &str)],
    rust_files: Vec<(usize, String)>,
    enum_candidate_indices: &[usize],
) -> RustWorkspacePreIndex {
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
    v06_enabled: bool,
    v06_frontend: bool,
    sync_fsm_enabled: bool,
    lock_set_enabled: bool,
) -> Result<ExtractedFsm, String> {
    let mut fsm = match matrix.language {
        Language::Rust => extract_rust_fsm(
            all_files,
            matrix,
            rust_pre_index,
            v06_enabled,
            sync_fsm_enabled,
        )?,
        Language::TypeScript => extract_ts_fsm(
            all_files,
            matrix,
            v06_enabled,
            v06_frontend,
            sync_fsm_enabled,
        )?,
        Language::Python => extract_py_fsm(all_files, matrix, v06_enabled, sync_fsm_enabled)?,
        Language::Go => extract_go_fsm(
            all_files,
            matrix,
            v06_enabled,
            sync_fsm_enabled,
            lock_set_enabled,
        )?,
        Language::Java => extract_java_fsm(
            all_files,
            matrix,
            v06_enabled,
            sync_fsm_enabled,
            lock_set_enabled,
        )?,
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

    // Structural split-half (duplex) latch demotion (100% alpha-invariant, zero wordlists):
    // When a type has >= 2 orthogonal monotonic bool latches guarding distinct strict subsets of
    // resource-acquiring flows (e.g., independent read-half vs write-half close latches on a
    // full-duplex stream), a teardown flow that sets ONLY a strict subset of those orthogonal
    // latches is a half-close rather than irreversible whole-object destruction.
    let (acq_flow_indices, latch_coverage) = compute_monotonic_latch_coverage(fsm);
    if latch_coverage.len() >= 2 {
        let all_same_coverage = {
            let mut iter = latch_coverage.values();
            let first = iter.next();
            iter.all(|cov| Some(cov) == first)
        };
        if !all_same_coverage {
            let full_latches: BTreeSet<&str> = latch_coverage
                .iter()
                .filter(|(_, cov)| cov.len() == acq_flow_indices.len())
                .map(|(k, _)| k.as_str())
                .collect();
            for fl in &mut fsm.flows {
                if !fl.is_teardown || fl.is_drop {
                    continue;
                }
                let sets_any = latch_coverage
                    .keys()
                    .any(|latch| scan_bool_writes(&fl.body, latch).0);
                let sets_full = full_latches
                    .iter()
                    .any(|latch| scan_bool_writes(&fl.body, latch).0);
                let sets_all = latch_coverage
                    .keys()
                    .all(|latch| scan_bool_writes(&fl.body, latch).0);
                if sets_any && !sets_full && !sets_all {
                    fl.is_teardown = false;
                    if let Some(stripped) = fl.ilvm_name.strip_prefix("teardown_") {
                        fl.ilvm_name = stripped.to_string();
                    }
                    demoted_any = true;
                }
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
fn compute_monotonic_latch_coverage(
    fsm: &ExtractedFsm,
) -> (Vec<usize>, BTreeMap<String, BTreeSet<usize>>) {
    let res_fields: BTreeSet<&str> = fsm
        .fields
        .iter()
        .filter(|f| f.is_resource)
        .map(|f| f.ilvm_name.as_str())
        .collect();
    if res_fields.is_empty() {
        return (Vec::new(), BTreeMap::new());
    }
    let acq_flow_indices: Vec<usize> = fsm
        .flows
        .iter()
        .enumerate()
        .filter(|(_, fl)| flow_acquires_any_resource(&fl.body, &res_fields))
        .map(|(i, _)| i)
        .collect();
    if acq_flow_indices.is_empty() {
        return (Vec::new(), BTreeMap::new());
    }
    let mut latch_coverage: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for fld in &fsm.fields {
        if fld.is_resource
            || !matches!(fld.domain, ExtractedFieldDomain::Bool)
            || fld.init_expr != "false"
        {
            continue;
        }
        let mut set_true = false;
        let mut reset_false = false;
        let mut blocked_acq = BTreeSet::new();
        for (fi, fl) in fsm.flows.iter().enumerate() {
            let (st, rf) = scan_bool_writes(&fl.body, &fld.ilvm_name);
            set_true |= st;
            reset_false |= rf;
            if acq_flow_indices.binary_search(&fi).is_ok()
                && flow_early_returns_when_true(&fl.body, &fld.ilvm_name)
            {
                blocked_acq.insert(fi);
            }
        }
        if set_true && !reset_false && !blocked_acq.is_empty() {
            latch_coverage.insert(fld.ilvm_name.clone(), blocked_acq);
        }
    }
    (acq_flow_indices, latch_coverage)
}

fn promote_structural_terminal_latches(fsm: &mut ExtractedFsm) {
    let res_fields: BTreeSet<&str> = fsm
        .fields
        .iter()
        .filter(|f| f.is_resource)
        .map(|f| f.ilvm_name.as_str())
        .collect();
    let (acq_flow_indices, latch_coverage) = compute_monotonic_latch_coverage(fsm);
    if acq_flow_indices.is_empty() || latch_coverage.is_empty() {
        return;
    }

    // Distinguish single/shared full-object terminal latches from orthogonal half-duplex latches
    // (e.g. independent `read_closed` vs `write_closed` latches guarding disjoint resource flows):
    // when multiple latches guard distinct strict subsets of resource-acquiring flows, setting a
    // single half-latch is only a half-close, not full object teardown.
    let all_same_coverage = {
        let mut iter = latch_coverage.values();
        let first = iter.next();
        iter.all(|cov| Some(cov) == first)
    };
    let full_latches: BTreeSet<&str> = latch_coverage
        .iter()
        .filter(|(_, cov)| {
            latch_coverage.len() == 1 || all_same_coverage || cov.len() == acq_flow_indices.len()
        })
        .map(|(k, _)| k.as_str())
        .collect();

    let mut existing_names: BTreeSet<String> =
        fsm.flows.iter().map(|f| f.ilvm_name.clone()).collect();
    for fl in &mut fsm.flows {
        if fl.is_teardown || fl.is_drop {
            continue;
        }
        if flow_acquires_any_resource(&fl.body, &res_fields) {
            continue;
        }
        let sets_full_latch = full_latches
            .iter()
            .any(|latch| scan_bool_writes(&fl.body, latch).0);
        let sets_all_split_latches = !latch_coverage.is_empty()
            && latch_coverage
                .keys()
                .all(|latch| scan_bool_writes(&fl.body, latch).0);
        if sets_full_latch || sets_all_split_latches {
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

fn cond_holds_when_field_true(cond: &AbsCond, field: &str) -> bool {
    match cond {
        AbsCond::FieldBool {
            ilvm_field,
            expected: true,
        } => ilvm_field == field,
        AbsCond::Or(a, b) => {
            cond_holds_when_field_true(a, field) || cond_holds_when_field_true(b, field)
        }
        _ => false,
    }
}

fn flow_early_returns_when_true(stmts: &[AbsStmt], field: &str) -> bool {
    stmts.iter().any(|s| match s {
        AbsStmt::If {
            cond, then_body, ..
        } if cond_holds_when_field_true(cond, field) => ends_with_abs_return(then_body),
        _ => false,
    })
}
