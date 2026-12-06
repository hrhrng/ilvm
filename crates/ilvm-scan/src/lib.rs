pub mod model;
pub mod rust_ast;
pub mod scaffold;
pub mod ts_ast;

use crate::model::{AstScanReport, Language};

/// Scan a collection of `(relative_path, source_text)` Rust and/or TypeScript files
/// using real AST + intra-procedural CFG analysis (`syn` for Rust, `oxc_parser` for TS/JS).
pub fn scan_sources<'a>(files: impl IntoIterator<Item = (&'a str, &'a str)>) -> AstScanReport {
    let mut report = AstScanReport::default();
    for (path, src) in files {
        match detect_language(path) {
            Some(Language::Rust) => rust_ast::scan_rust_file(path, src, &mut report),
            Some(Language::TypeScript) => ts_ast::scan_ts_file(path, src, &mut report),
            None => {}
        }
    }
    report.matrices.sort();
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
    } else {
        None
    }
}
