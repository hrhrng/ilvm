pub mod model;
pub mod py_ast;
pub mod rust_ast;
pub mod scaffold;
pub mod ts_ast;

use crate::model::{AstScanReport, Language, ScanOptions};

/// Scan a collection of `(relative_path, source_text)` Rust, TypeScript/JS, and/or Python files
/// using real AST + path-sensitive intra-procedural CFG + pure data-flow analysis
/// (`syn` for Rust, `oxc_parser` for TS/JS, `rustpython-parser` for Python).
pub fn scan_sources<'a>(files: impl IntoIterator<Item = (&'a str, &'a str)>) -> AstScanReport {
    scan_sources_with_options(files, ScanOptions::default())
}

/// Scan with explicit [`ScanOptions`] (e.g., enabling `audit_outer_enums` when `--core` is set).
pub fn scan_sources_with_options<'a>(
    files: impl IntoIterator<Item = (&'a str, &'a str)>,
    options: ScanOptions,
) -> AstScanReport {
    let mut report = AstScanReport::default();
    for (path, src) in files {
        match detect_language(path) {
            Some(Language::Rust) => rust_ast::scan_rust_file(path, src, options, &mut report),
            Some(Language::TypeScript) => ts_ast::scan_ts_file(path, src, &mut report),
            Some(Language::Python) => py_ast::scan_py_file(path, src, &mut report),
            None => {}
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
