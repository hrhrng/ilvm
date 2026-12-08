//! Multi-language Real-AST Translation Validation extractors (`#![forbid(unsafe_code)]`).
//!
//! Independently parses **actual emitted target source files** using real language parsers:
//! - Rust:       `syn::parse_file`
//! - TypeScript: `oxc_parser::Parser`
//! - Go:         `tree_sitter` + `tree_sitter_go::LANGUAGE`
//! - Java:       `tree_sitter` + `tree_sitter_java::LANGUAGE`
//!
//! Produces a canonical [`ilvm_core::tv::TvExtractedModel`] consumed by
//! `ilvm_core::emit::lean_tv` to verify strong bisimulation against the `.ilvm` specification
//! in the Official Lean 4 kernel — moving all 4 target codegen printers out of the TCB.

pub mod go_tv;
pub mod java_tv;
pub mod rust_tv;
pub mod ts_tv;

use ilvm_core::tv::{TvExtractedModel, TvLanguage, TvTypeSchema};

/// Detect target language from file path extension.
pub fn detect_tv_language(path: &str) -> Option<TvLanguage> {
    if path.ends_with(".rs") {
        Some(TvLanguage::Rust)
    } else if path.ends_with(".ts") || path.ends_with(".mts") || path.ends_with(".cts") {
        Some(TvLanguage::TypeScript)
    } else if path.ends_with(".go") {
        Some(TvLanguage::Go)
    } else if path.ends_with(".java") {
        Some(TvLanguage::Java)
    } else {
        None
    }
}

/// Parse actual emitted target-language source code into a canonical [`TvExtractedModel`].
pub fn extract_target_tv(
    lang: TvLanguage,
    source_label: &str,
    src: &str,
    schema: &TvTypeSchema,
) -> Result<TvExtractedModel, String> {
    match lang {
        TvLanguage::Rust => rust_tv::extract_rust_tv(source_label, src, schema),
        TvLanguage::TypeScript => ts_tv::extract_ts_tv(source_label, src, schema),
        TvLanguage::Go => go_tv::extract_go_tv(source_label, src, schema),
        TvLanguage::Java => java_tv::extract_java_tv(source_label, src, schema),
    }
}
