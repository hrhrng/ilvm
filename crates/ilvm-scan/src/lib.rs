pub mod extract;
pub mod go_ast;
pub mod go_parser;
pub mod java_ast;
pub mod java_parser;
pub mod lib_model;
pub mod model;
pub mod parity_replay;
pub mod protocol_fsm;
pub mod purity;
pub mod py_ast;
pub mod ranking;
pub mod replay_guide;
pub mod repro;
pub(crate) mod repro_inv;
pub mod rust_ast;
pub mod scaffold;
pub mod subtype;
pub mod sync_fsm;
pub mod ts_ast;
pub mod ts_closure;
pub mod ts_pure_fsm;
pub mod tv_extract;
pub mod workspace;

use crate::lib_model::LibraryModelRegistry;
use crate::model::{AstScanReport, Language, ScanOptions};

/// Scan a collection of `(relative_path, source_text)` Rust, TypeScript/JS, Python, Go, and/or Java files
/// using real AST + workspace-level multi-file symbol indexing + path-sensitive CFG + pure data-flow
/// analysis (`syn` for Rust, `oxc_parser` for TS/JS, `rustpython-parser` for Python, and pure-Rust
/// recursive-descent AST parsers for Go and Java).
pub fn scan_sources<'a>(files: impl IntoIterator<Item = (&'a str, &'a str)>) -> AstScanReport {
    scan_sources_with_options(files, ScanOptions::default())
}

/// Scan with explicit [`ScanOptions`] (e.g., enabling `audit_outer_enums` when `--core` is set).
pub fn scan_sources_with_options<'a>(
    files: impl IntoIterator<Item = (&'a str, &'a str)>,
    options: ScanOptions,
) -> AstScanReport {
    scan_sources_with_models(files, options, &LibraryModelRegistry::empty())
}

/// Scan with explicit [`ScanOptions`] and declarative [`LibraryModelRegistry`] plugins
/// (Models-as-Data packs for Project Reactor, RxJS, Effect.js, third-party locks, etc.).
pub fn scan_sources_with_models<'a>(
    files: impl IntoIterator<Item = (&'a str, &'a str)>,
    options: ScanOptions,
    models: &LibraryModelRegistry,
) -> AstScanReport {
    let mut rust_files: Vec<(&'a str, &'a str)> = Vec::new();
    let mut ts_files: Vec<(&'a str, &'a str)> = Vec::new();
    let mut py_files: Vec<(&'a str, &'a str)> = Vec::new();
    let mut go_files: Vec<(&'a str, &'a str)> = Vec::new();
    let mut java_files: Vec<(&'a str, &'a str)> = Vec::new();

    for (path, src) in files {
        match detect_language(path) {
            Some(Language::Rust) => rust_files.push((path, src)),
            Some(Language::TypeScript) => ts_files.push((path, src)),
            Some(Language::Python) => py_files.push((path, src)),
            Some(Language::Go) => go_files.push((path, src)),
            Some(Language::Java) => java_files.push((path, src)),
            None => {}
        }
    }

    let mut report = AstScanReport::default();
    if !rust_files.is_empty() {
        rust_ast::scan_rust_workspace_with_models(&rust_files, options, models, &mut report);
        if options.sync_primitive_fsm_enabled() {
            sync_fsm::scan_rust_sync_primitives(&rust_files, &mut report);
        }
    }
    if !ts_files.is_empty() {
        ts_ast::scan_ts_workspace_with_models(&ts_files, options, models, &mut report);
        if options.sync_primitive_fsm_enabled() {
            protocol_fsm::scan_ts_protocol_fsms_with_options(
                &ts_files,
                options.cf_fp_refinement_enabled(),
                &mut report,
            );
        }
    }
    if !py_files.is_empty() {
        py_ast::scan_py_workspace_with_models(&py_files, options, models, &mut report);
        if options.sync_primitive_fsm_enabled() {
            protocol_fsm::scan_py_protocol_fsms(&py_files, &mut report);
        }
    }
    if !go_files.is_empty() {
        go_ast::scan_go_workspace_with_models(&go_files, options, models, &mut report);
        if options.sync_primitive_fsm_enabled() {
            sync_fsm::scan_go_sync_primitives(
                &go_files,
                options.lock_set_inference_enabled(),
                &mut report,
            );
        }
    }
    if !java_files.is_empty() {
        java_ast::scan_java_workspace_with_models(&java_files, options, models, &mut report);
        if options.sync_primitive_fsm_enabled() {
            protocol_fsm::scan_java_protocol_fsms(
                &java_files,
                options.lock_set_inference_enabled(),
                &mut report,
            );
        }
    }
    report.matrices.sort();
    report.outer_stateful_enums.sort();
    report.findings.sort();
    report
}

pub fn detect_language(path: &str) -> Option<Language> {
    if path.ends_with(".rs") {
        Some(Language::Rust)
    } else if path.ends_with(".ts")
        || path.ends_with(".tsx")
        || path.ends_with(".mts")
        || path.ends_with(".cts")
        || path.ends_with(".js")
        || path.ends_with(".jsx")
        || path.ends_with(".mjs")
        || path.ends_with(".cjs")
    {
        Some(Language::TypeScript)
    } else if path.ends_with(".py") {
        Some(Language::Python)
    } else if path.ends_with(".go") {
        Some(Language::Go)
    } else if path.ends_with(".java") {
        Some(Language::Java)
    } else {
        None
    }
}
