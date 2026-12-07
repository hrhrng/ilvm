pub mod extract;
pub mod model;
pub mod py_ast;
pub mod repro;
pub mod rust_ast;
pub mod scaffold;
pub mod ts_ast;
pub mod workspace;

use crate::model::{AstScanReport, Language, ScanOptions};

/// Scan a collection of `(relative_path, source_text)` Rust, TypeScript/JS, and/or Python files
/// using real AST + workspace-level multi-file symbol indexing + path-sensitive CFG + pure data-flow
/// analysis (`syn` for Rust, `oxc_parser` for TS/JS, `rustpython-parser` for Python).
pub fn scan_sources<'a>(files: impl IntoIterator<Item = (&'a str, &'a str)>) -> AstScanReport {
    scan_sources_with_options(files, ScanOptions::default())
}

/// Scan with explicit [`ScanOptions`] (e.g., enabling `audit_outer_enums` when `--core` is set).
pub fn scan_sources_with_options<'a>(
    files: impl IntoIterator<Item = (&'a str, &'a str)>,
    options: ScanOptions,
) -> AstScanReport {
    let mut rust_files: Vec<(&'a str, &'a str)> = Vec::new();
    let mut ts_files: Vec<(&'a str, &'a str)> = Vec::new();
    let mut py_files: Vec<(&'a str, &'a str)> = Vec::new();

    for (path, src) in files {
        match detect_language(path) {
            Some(Language::Rust) => rust_files.push((path, src)),
            Some(Language::TypeScript) => ts_files.push((path, src)),
            Some(Language::Python) => py_files.push((path, src)),
            None => {}
        }
    }

    let mut report = AstScanReport::default();
    if !rust_files.is_empty() {
        rust_ast::scan_rust_workspace(&rust_files, options, &mut report);
    }
    if !ts_files.is_empty() {
        ts_ast::scan_ts_workspace(&ts_files, options, &mut report);
    }
    if !py_files.is_empty() {
        py_ast::scan_py_workspace(&py_files, options, &mut report);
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
        || path.ends_with(".js")
        || path.ends_with(".mjs")
    {
        Some(Language::TypeScript)
    } else if path.ends_with(".py") {
        Some(Language::Python)
    } else {
        None
    }
}
