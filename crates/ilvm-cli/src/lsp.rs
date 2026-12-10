//! Zero-Dependency Project-Wide Multi-File Stdio Language Server Protocol (`ilvm lsp`, `INV-ILVM-42`).
//!
//! Provides a real-time IDE / AI Agent feedback loop over standard LSP JSON-RPC 2.0
//! (`Content-Length` framing on stdin/stdout) with zero external crates or daemons:
//! - Project-wide multi-file workspace indexing wired into `ilvm_scan::workspace::WorkspaceFileIndex`
//!   and `ilvm_scan::subtype` for cross-file Rust/TS/Python/Go/Java type, split-impl, superclass,
//!   trait/interface, and compiled `spec/ledger.ilvm` behavioral contract resolution;
//! - Debounced background `didChange` analysis (coalescing burst edits cleanly) + immediate
//!   `didOpen` / `didSave` diagnostics with automatic re-publishing to open dependent files;
//! - Rich `textDocument/hover` summaries (reachable states, Cartesian states, ghost-state ratio,
//!   declared & mined invariants, cross-file workspace links, and bound ledger contracts);
//! - Actionable verified `textDocument/codeAction` quick-fixes & refactor previews:
//!   1. Exact Fail-Closed `Ambiguous` arm insertion inside `.ilvm` `on { ... }` blocks;
//!   2. Language-appropriate mined `@ilvm-invariant` annotation insertion above the target type;
//!   3. `ADT_MUTEX_ENUM` / `ADT_BUNDLE` / `ADT_NEST` / `ADT_LIFECYCLE_ENUM` refactor preview edits;
//! - `workspace/executeCommand`: `ilvm.mermaidGraph`, `ilvm.previewAdtRefactor`, `ilvm.workspaceStatus`.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fmt::Write as FmtWrite;
use std::fs;
use std::io::{self, BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::{Arc, Condvar, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use ilvm_core::checker::{CheckConfig, check_module};
use ilvm_core::compile_source;
use ilvm_core::emit::mermaid::emit_mermaid;
use ilvm_core::fmt::format_ilvm_source;
use ilvm_core::graph_lint::{GraphLintConfig, TraceConfidence, analyze_state_graph};
use ilvm_core::imports::{normalize_virtual_path, resolve_and_merge_module};
use ilvm_core::invariant_gap::{AdtRefactorSuggestion, InvariantGapConfig, analyze_invariant_gaps};
use ilvm_core::ledger_ilvm::{
    CompiledLedger, ContractBindTarget, check_behavioral_subtyping, is_ledger_ilvm_source,
    parse_and_validate_ledger,
};
use ilvm_core::lower::lower_module;
use crate::lsp_lifecycle_v1;
use ilvm_core::parser::parse_module_with_options;
use ilvm_core::validate::validate_module;
use crate::cmd::FsSourceResolver;
use ilvm_scan::detect_language;
use ilvm_scan::extract::{
    extract_fsm_from_sources_with_options, extract_fsms_for_file_from_report,
};
use ilvm_scan::model::{Language, ScanOptions};
use ilvm_scan::scan_sources_with_options;
use ilvm_scan::subtype::{ScopeMatcher, find_types_matching_scope};
use ilvm_scan::workspace::{WorkspaceFileIndex, normalize_rel_path};

const DEFAULT_DEBOUNCE_MS: u64 = 80;
const MAX_COLD_INDEX_FILES: usize = 5_000;

fn json_esc(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

#[derive(Debug, Clone)]
pub(crate) struct LspConfig {
    pub root_override: Option<PathBuf>,
    pub debounce_ms: u64,
    pub workspace_enabled: bool,
}

impl Default for LspConfig {
    fn default() -> Self {
        let workspace_enabled = env::var("ILVM_LSP_WORKSPACE").ok().as_deref() != Some("0");
        let debounce_ms = env::var("ILVM_LSP_DEBOUNCE_MS")
            .ok()
            .and_then(|v| v.parse::<u64>().ok())
            .unwrap_or(DEFAULT_DEBOUNCE_MS);
        Self {
            root_override: None,
            debounce_ms,
            workspace_enabled,
        }
    }
}

/// Run the stdio LSP server until `exit` notification or EOF.
pub(crate) fn cmd_lsp(args: &[String]) -> ExitCode {
    let mut cfg = LspConfig::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--root" => {
                if let Some(p) = args.get(i + 1) {
                    cfg.root_override = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --root requires a directory path");
                return ExitCode::FAILURE;
            }
            "--debounce-ms" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(ms) = v.parse::<u64>()
                {
                    cfg.debounce_ms = ms;
                    i += 2;
                    continue;
                }
                eprintln!("error: --debounce-ms requires a non-negative integer");
                return ExitCode::FAILURE;
            }
            "--single-file" | "--no-workspace" => {
                cfg.workspace_enabled = false;
                i += 1;
            }
            "-h" | "--help" => {
                eprintln!(
                    "usage: ilvm lsp [--root <dir>] [--debounce-ms <N>] [--single-file]\n\
                     Zero-dependency stdio JSON-RPC 2.0 Language Server for `.ilvm` and Rust/TS/Python/Go/Java.\n\
                     Env toggles: ILVM_LSP_WORKSPACE=0|1, ILVM_LSP_DEBOUNCE_MS=<N>."
                );
                return ExitCode::SUCCESS;
            }
            other => {
                eprintln!("error: unknown ilvm lsp option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    match run_lsp_session_with_config(&mut reader, stdout, cfg) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("ilvm-lsp error: {e}");
            ExitCode::FAILURE
        }
    }
}

#[derive(Debug, Clone)]
struct LspDiagnostic {
    line: usize,
    col: usize,
    severity: u8, // 1=Error, 2=Warning, 3=Info
    code: String,
    message: String,
}

#[derive(Debug, Clone)]
struct InvariantCodeActionCandidate {
    type_name: String,
    insert_line: usize, // 0-based line
    expr: String,
    is_ilvm: bool,
    is_python: bool,
}

#[derive(Debug, Clone)]
struct AdtCodeActionCandidate {
    type_name: String,
    insert_line: usize, // 0-based line
    is_python: bool,
    suggestion: AdtRefactorSuggestion,
}

#[derive(Debug, Clone)]
struct OpenDoc {
    uri: String,
    rel_path: String,
    text: String,
    diagnostics: Vec<LspDiagnostic>,
    hover_markdown: String,
    mermaid: Option<String>,
    mermaid_by_type: BTreeMap<String, String>,
    suggested_invariants: Vec<InvariantCodeActionCandidate>,
    adt_refactors: Vec<AdtCodeActionCandidate>,
    analysis_ms: f64,
    slice_files: usize,
}

struct LspShared {
    config: LspConfig,
    root_raw: Option<PathBuf>,
    root_canon: Option<PathBuf>,
    index: WorkspaceFileIndex,
    disk_sources: BTreeMap<String, String>,
    ilvm_files: BTreeMap<String, String>,
    compiled_ledgers: BTreeMap<String, CompiledLedger>,
    open_docs: BTreeMap<String, OpenDoc>,
    uri_to_rel: BTreeMap<String, String>,
    rel_to_uri: BTreeMap<String, String>,
    pending_debounced: BTreeMap<String, (Instant, u64)>,
    generation: u64,
    cold_index_ms: f64,
    last_analysis_ms: f64,
    total_published_diagnostics: usize,
    debounced_coalesced_count: usize,
    closed: bool,
    lifecycle: lsp_lifecycle_v1::Machine,
}

impl LspShared {
    fn new(config: LspConfig) -> Self {
        Self {
            config,
            root_raw: None,
            root_canon: None,
            index: WorkspaceFileIndex::new(),
            disk_sources: BTreeMap::new(),
            ilvm_files: BTreeMap::new(),
            compiled_ledgers: BTreeMap::new(),
            open_docs: BTreeMap::new(),
            uri_to_rel: BTreeMap::new(),
            rel_to_uri: BTreeMap::new(),
            pending_debounced: BTreeMap::new(),
            generation: 0,
            cold_index_ms: 0.0,
            last_analysis_ms: 0.0,
            total_published_diagnostics: 0,
            debounced_coalesced_count: 0,
            closed: false,
            lifecycle: lsp_lifecycle_v1::Machine::new(),
        }
    }

    /// Drive the self-hosted `lsp_lifecycle_v1` pure core (`spec/lsp_lifecycle.ilvm`, `INV-ILVM-45`)
    /// with online RV `OnViolation::FailFast` monitoring after every transition.
    fn drive_lifecycle<F>(&mut self, start: lsp_lifecycle_v1::Input, mut handle_effect: F)
    where
        F: FnMut(
            lsp_lifecycle_v1::Effect,
            &mut lsp_lifecycle_v1::LspLifecycleState,
        ) -> lsp_lifecycle_v1::EffectOutcome,
    {
        let mut pending: Option<lsp_lifecycle_v1::Effect> = None;
        let mut violation: Option<lsp_lifecycle_v1::ViolationEvent> = None;
        if let Err(rv_err) = self.lifecycle.observe(
            start,
            lsp_lifecycle_v1::OnViolation::FailFast,
            |e| pending = Some(e),
            |v| violation = Some(v),
        ) {
            eprintln!("error: self-hosted lsp_lifecycle_v1 fail-fast RV violation: {rv_err}");
            return;
        }
        if let Some(v) = violation {
            eprintln!(
                "error: self-hosted lsp_lifecycle_v1 fail-fast RV violation {}: {}",
                v.invariant_id, v.description
            );
            return;
        }
        let mut steps = 0usize;
        while let Some(eff) = pending.take() {
            if steps >= 8 {
                break;
            }
            steps += 1;
            let outcome = handle_effect(eff, &mut self.lifecycle.state);
            if let Err(rv_err) = self.lifecycle.observe(
                lsp_lifecycle_v1::Input::Resume(outcome),
                lsp_lifecycle_v1::OnViolation::FailFast,
                |e| pending = Some(e),
                |v| violation = Some(v),
            ) {
                eprintln!(
                    "error: self-hosted lsp_lifecycle_v1 fail-fast RV violation: {rv_err}"
                );
                break;
            }
            if let Some(v) = violation {
                eprintln!(
                    "error: self-hosted lsp_lifecycle_v1 fail-fast RV violation {}: {}",
                    v.invariant_id, v.description
                );
                break;
            }
        }
    }

    fn init_workspace(&mut self, root_opt: Option<PathBuf>) {
        let chosen = self.config.root_override.clone().or(root_opt);
        let Some(root) = chosen else {
            return;
        };
        if !root.is_dir() {
            return;
        }
        let canon = fs::canonicalize(&root).unwrap_or_else(|_| root.clone());
        self.root_raw = Some(root);
        self.root_canon = Some(canon.clone());

        if !self.config.workspace_enabled {
            return;
        }

        let t0 = Instant::now();
        let mut src_paths = Vec::new();
        let mut ilvm_paths = Vec::new();
        collect_lsp_workspace_files(&canon, &mut src_paths, &mut ilvm_paths);

        for p in src_paths {
            if let Ok(content) = fs::read_to_string(&p) {
                let rel = rel_path_from_roots(self.root_raw.as_deref(), self.root_canon.as_deref(), &p);
                self.disk_sources.insert(rel.clone(), content.clone());
                self.index.upsert_file(&rel, content);
            }
        }
        for p in ilvm_paths {
            if let Ok(content) = fs::read_to_string(&p) {
                let rel = rel_path_from_roots(self.root_raw.as_deref(), self.root_canon.as_deref(), &p);
                self.update_ilvm_cache(&rel, content);
            }
        }
        self.cold_index_ms = t0.elapsed().as_secs_f64() * 1000.0;
    }

    fn update_ilvm_cache(&mut self, rel: &str, content: String) {
        if is_ledger_ilvm_source(&content) {
            if let Ok(parsed) = parse_and_validate_ledger(&content, &[]) {
                self.compiled_ledgers.insert(rel.to_string(), parsed);
            } else {
                self.compiled_ledgers.remove(rel);
            }
        } else {
            self.compiled_ledgers.remove(rel);
        }
        self.ilvm_files.insert(rel.to_string(), content);
    }

    fn resolve_rel_path(&self, uri: &str) -> String {
        let p = uri_to_fs_path(uri);
        rel_path_from_roots(self.root_raw.as_deref(), self.root_canon.as_deref(), &p)
    }

    fn upsert_open_buffer(&mut self, uri: &str, text: String) -> String {
        let rel = self.resolve_rel_path(uri);
        self.uri_to_rel.insert(uri.to_string(), rel.clone());
        self.rel_to_uri.insert(rel.clone(), uri.to_string());
        if rel.ends_with(".ilvm") {
            self.update_ilvm_cache(&rel, text.clone());
        } else {
            self.index.upsert_file(&rel, text.clone());
        }
        if let Some(existing) = self.open_docs.get_mut(uri) {
            existing.text = text;
            existing.rel_path = rel.clone();
        } else {
            self.open_docs.insert(
                uri.to_string(),
                OpenDoc {
                    uri: uri.to_string(),
                    rel_path: rel.clone(),
                    text,
                    diagnostics: Vec::new(),
                    hover_markdown: String::new(),
                    mermaid: None,
                    mermaid_by_type: BTreeMap::new(),
                    suggested_invariants: Vec::new(),
                    adt_refactors: Vec::new(),
                    analysis_ms: 0.0,
                    slice_files: 1,
                },
            );
        }
        rel
    }

    /// Analyze `uri` and optionally collect dependent open URIs to refresh after cross-file edits.
    fn analyze_uri(&mut self, uri: &str, include_dependents: bool) -> Vec<String> {
        let mut published = Vec::new();
        let Some(current) = self.open_docs.get(uri).cloned() else {
            return published;
        };
        let t0 = Instant::now();
        let doc = if current.rel_path.ends_with(".ilvm") {
            self.analyze_ilvm_document(&current.uri, &current.rel_path, &current.text)
        } else {
            self.analyze_source_document(&current.uri, &current.rel_path, &current.text)
        };
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let mut doc = doc;
        doc.analysis_ms = elapsed_ms;
        self.last_analysis_ms = elapsed_ms;
        let notif = build_publish_diagnostics(&doc);
        let rel = doc.rel_path.clone();
        self.open_docs.insert(uri.to_string(), doc);
        self.total_published_diagnostics += 1;
        published.push(notif);

        if include_dependents && self.config.workspace_enabled {
            let mut dep_uris: BTreeSet<String> = BTreeSet::new();
            if rel.ends_with(".ilvm") {
                // Only refresh open source files when the saved `.ilvm` is a compiled ledger or
                // a behavioral contract bound by one of the workspace's compiled ledgers.
                let is_bound_contract_or_ledger = self.compiled_ledgers.contains_key(&rel)
                    || self.compiled_ledgers.values().any(|l| {
                        l.obligations.iter().any(|ob| {
                            ob.contract
                                .as_deref()
                                .is_some_and(|c| normalize_rel_path(c) == rel)
                        })
                    });
                if is_bound_contract_or_ledger {
                    for (open_uri, open_rel) in &self.uri_to_rel {
                        if open_uri != uri && !open_rel.ends_with(".ilvm") {
                            dep_uris.insert(open_uri.clone());
                        }
                    }
                }
                // Also re-analyze any open `.ilvm` spec that uses multi-file `import "..."`
                for (open_uri, open_doc) in &self.open_docs {
                    if open_uri != uri
                        && open_doc.rel_path.ends_with(".ilvm")
                        && open_doc.text.contains("import \"")
                    {
                        dep_uris.insert(open_uri.clone());
                    }
                }
            } else {
                for dep_rel in self.index.dependent_paths(&rel) {
                    if let Some(dep_uri) = self.rel_to_uri.get(&dep_rel)
                        && dep_uri != uri
                    {
                        dep_uris.insert(dep_uri.clone());
                    }
                }
                // Also refresh any open compiled ledger `.ilvm` buffers
                for (open_uri, open_rel) in &self.uri_to_rel {
                    if open_uri != uri
                        && open_rel.ends_with(".ilvm")
                        && self
                            .ilvm_files
                            .get(open_rel)
                            .is_some_and(|s| is_ledger_ilvm_source(s))
                    {
                        dep_uris.insert(open_uri.clone());
                    }
                }
            }

            for dep_uri in dep_uris {
                if let Some(dep_cur) = self.open_docs.get(&dep_uri).cloned() {
                    let td = Instant::now();
                    let mut dep_doc = if dep_cur.rel_path.ends_with(".ilvm") {
                        self.analyze_ilvm_document(&dep_cur.uri, &dep_cur.rel_path, &dep_cur.text)
                    } else {
                        self.analyze_source_document(&dep_cur.uri, &dep_cur.rel_path, &dep_cur.text)
                    };
                    dep_doc.analysis_ms = td.elapsed().as_secs_f64() * 1000.0;
                    let dep_notif = build_publish_diagnostics(&dep_doc);
                    self.open_docs.insert(dep_uri, dep_doc);
                    self.total_published_diagnostics += 1;
                    published.push(dep_notif);
                }
            }
        }

        published
    }

    fn analyze_ilvm_document(&self, uri: &str, rel_path: &str, text: &str) -> OpenDoc {
        if is_ledger_ilvm_source(text) {
            return self.analyze_ledger_ilvm_document(uri, rel_path, text);
        }

        let mut diagnostics = Vec::new();
        let mut hover = String::new();
        let mut mermaid = None;
        let mut mermaid_by_type = BTreeMap::new();
        let mut suggested_invariants = Vec::new();
        let mut adt_refactors = Vec::new();

        let fs_path_str = uri_to_fs_path(uri).to_string_lossy().to_string();
        let mut open_overrides = BTreeMap::new();
        for (open_uri, doc) in &self.open_docs {
            if doc.rel_path.ends_with(".ilvm") {
                let norm = normalize_virtual_path("", &uri_to_fs_path(open_uri).to_string_lossy());
                open_overrides.insert(norm, doc.text.clone());
            }
        }
        let resolver = FsSourceResolver::with_overrides(self.root_raw.clone(), open_overrides);

        let resolved = match resolve_and_merge_module(&fs_path_str, text, &resolver) {
            Ok(r) => r,
            Err(diags) => {
                // Shared `.ilvm` library files may intentionally omit `state { ... }` and export
                // reusable `type`/`struct`/`opaque`/`fn`/`effects` definitions.
                if diags.len() == 1
                    && diags[0].code == "E_PARSE_NO_STATE"
                    && let Ok(lib_mod) = parse_module_with_options(text, false)
                    && (!lib_mod.types.is_empty()
                        || !lib_mod.structs.is_empty()
                        || !lib_mod.opaques.is_empty()
                        || !lib_mod.functions.is_empty()
                        || !lib_mod.effects.is_empty())
                {
                    let _ = write!(
                        hover,
                        "**ILVM Shared Library Module `{}` v{}**\n\n- Exported: {} type(s), {} struct(s), {} opaque(s), {} pure fn(s), {} effect(s)",
                        lib_mod.name,
                        lib_mod.version,
                        lib_mod.types.len(),
                        lib_mod.structs.len(),
                        lib_mod.opaques.len(),
                        lib_mod.functions.len(),
                        lib_mod.effects.len()
                    );
                    return OpenDoc {
                        uri: uri.to_string(),
                        rel_path: rel_path.to_string(),
                        text: text.to_string(),
                        diagnostics,
                        hover_markdown: hover,
                        mermaid,
                        mermaid_by_type,
                        suggested_invariants,
                        adt_refactors,
                        analysis_ms: 0.0,
                        slice_files: 1,
                    };
                }
                for d in &diags {
                    let msg = match d.hint() {
                        Some(h) => format!("{} (help: {h})", d.message),
                        None => d.message.clone(),
                    };
                    diagnostics.push(LspDiagnostic {
                        line: d.span.map(|s| s.line.saturating_sub(1)).unwrap_or(0),
                        col: d.span.map(|s| s.col.saturating_sub(1)).unwrap_or(0),
                        severity: 1,
                        code: d.code.clone(),
                        message: msg,
                    });
                }
                let _ = write!(
                    hover,
                    "**ILVM Parse/Import Error**: {} error(s)",
                    diagnostics.len()
                );
                return OpenDoc {
                    uri: uri.to_string(),
                    rel_path: rel_path.to_string(),
                    text: text.to_string(),
                    diagnostics,
                    hover_markdown: hover,
                    mermaid,
                    mermaid_by_type,
                    suggested_invariants,
                    adt_refactors,
                    analysis_ms: 0.0,
                    slice_files: 1,
                };
            }
        };

        let slice_files = 1 + resolved.loaded_files.len();
        let env = match validate_module(&resolved.module) {
            Ok(e) => e,
            Err(diags) => {
                for d in diags {
                    let msg = match d.hint() {
                        Some(h) => format!("{} (help: {h})", d.message),
                        None => d.message.clone(),
                    };
                    diagnostics.push(LspDiagnostic {
                        line: d.span.map(|s| s.line.saturating_sub(1)).unwrap_or(0),
                        col: d.span.map(|s| s.col.saturating_sub(1)).unwrap_or(0),
                        severity: 1,
                        code: d.code.clone(),
                        message: msg,
                    });
                }
                let _ = write!(
                    hover,
                    "**ILVM Static Validation Failed**: {} error(s)",
                    diagnostics.len()
                );
                return OpenDoc {
                    uri: uri.to_string(),
                    rel_path: rel_path.to_string(),
                    text: text.to_string(),
                    diagnostics,
                    hover_markdown: hover,
                    mermaid,
                    mermaid_by_type,
                    suggested_invariants,
                    adt_refactors,
                    analysis_ms: 0.0,
                    slice_files,
                };
            }
        };

        match lower_module(&resolved.module, &env) {
            Ok(ir) => {
                let cfg = CheckConfig {
                    max_states: 10_000,
                    ..CheckConfig::default()
                };
                match check_module(&ir, &cfg) {
                    Ok(report) => {
                        let mmd = emit_mermaid(&ir, report.violation.as_ref());
                        mermaid_by_type.insert(ir.state_name.clone(), mmd.clone());
                        mermaid = Some(mmd);

                        if let Some(ref cex) = report.violation {
                            let line = ir
                                .invariants
                                .iter()
                                .find(|i| i.id == cex.invariant_id)
                                .map(|i| i.span.line.saturating_sub(1))
                                .unwrap_or(0);
                            let steps: Vec<String> =
                                cex.trace.iter().map(|s| s.event.clone()).collect();
                            diagnostics.push(LspDiagnostic {
                                line,
                                col: 0,
                                severity: 1,
                                code: cex.invariant_id.clone(),
                                message: format!(
                                    "Safety violation `{}` ({}) — trace: {}",
                                    cex.invariant_id,
                                    cex.business_description,
                                    steps.join(" -> ")
                                ),
                            });
                        }
                        if let Some(ref lcex) = report.liveness_violation {
                            let line = ir
                                .liveness
                                .iter()
                                .find(|l| l.id == lcex.property_id)
                                .map(|l| l.span.line.saturating_sub(1))
                                .unwrap_or(0);
                            diagnostics.push(LspDiagnostic {
                                line,
                                col: 0,
                                severity: 1,
                                code: lcex.property_id.clone(),
                                message: format!(
                                    "Liveness violation [{}] `{}`: {}",
                                    lcex.kind, lcex.property_id, lcex.business_description
                                ),
                            });
                        }
                        if report.u64_bound_clipped {
                            diagnostics.push(LspDiagnostic {
                                line: 0,
                                col: 0,
                                severity: 2,
                                code: "W_U64_BOUND_CLIPPED".to_string(),
                                message: format!(
                                    "Bounded BFS clipped transitions at max_u64_bound={}; verify unboundedly with `--emit lean`.",
                                    cfg.max_u64_bound
                                ),
                            });
                        }

                        // Compute ghost-state ratio + mined invariant & ADT refactor suggestions
                        let lint_cfg = GraphLintConfig::default();
                        let ghost_str = if let Ok(ga) = analyze_state_graph(&ir, &lint_cfg) {
                            format!(
                                " | Ghost-State Ratio: {:.1}% ({} / {} Cartesian)",
                                ga.ghost_state_ratio * 100.0,
                                ga.reachable_idle_states,
                                ga.cartesian_states
                            )
                        } else {
                            String::new()
                        };

                        let gap_cfg = InvariantGapConfig {
                            max_states: 2_000,
                            check_mutation_score: false,
                            max_candidates: 4,
                            ..InvariantGapConfig::default()
                        };
                        let inv_insert_line = find_ilvm_invariant_insert_line(text);
                        if let Ok(gap) = analyze_invariant_gaps(&ir, &gap_cfg) {
                            for cand in gap.candidates.iter().take(2) {
                                suggested_invariants.push(InvariantCodeActionCandidate {
                                    type_name: ir.state_name.clone(),
                                    insert_line: inv_insert_line,
                                    expr: cand.expr.clone(),
                                    is_ilvm: true,
                                    is_python: false,
                                });
                            }
                            for adt in gap.adt_refactors {
                                adt_refactors.push(AdtCodeActionCandidate {
                                    type_name: ir.state_name.clone(),
                                    insert_line: 0,
                                    is_python: false,
                                    suggestion: adt,
                                });
                            }
                        }

                        let status = if report.is_ok() { "OK" } else { "FAIL" };
                        let _ = write!(
                            hover,
                            "**ILVM Module `{}` v{}** — `{status}`\n\n- Fields: {} | Invariants: {} | Liveness: {}\n- Reachable States: {} | Edges: {}{ghost_str}",
                            ir.name,
                            ir.version,
                            ir.fields.len(),
                            ir.invariants.len(),
                            ir.liveness.len(),
                            report.states_explored,
                            report.edges_explored
                        );
                        if !adt_refactors.is_empty() {
                            let _ = write!(
                                hover,
                                "\n- Available ADT Refactors: {}",
                                adt_refactors
                                    .iter()
                                    .map(|a| format!(
                                        "`{}` (-{} ghost states)",
                                        a.suggestion.kind.as_str(),
                                        a.suggestion.ghost_states_eliminated
                                    ))
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            );
                        }
                    }
                    Err(d) => {
                        diagnostics.push(LspDiagnostic {
                            line: 0,
                            col: 0,
                            severity: 1,
                            code: d.code,
                            message: d.message,
                        });
                    }
                }
            }
            Err(d) => {
                let msg = match d.hint() {
                    Some(h) => format!("{} (help: {h})", d.message),
                    None => d.message.clone(),
                };
                diagnostics.push(LspDiagnostic {
                    line: d.span.map(|s| s.line.saturating_sub(1)).unwrap_or(0),
                    col: d.span.map(|s| s.col.saturating_sub(1)).unwrap_or(0),
                    severity: 1,
                    code: d.code,
                    message: msg,
                });
            }
        }

        OpenDoc {
            uri: uri.to_string(),
            rel_path: rel_path.to_string(),
            text: text.to_string(),
            diagnostics,
            hover_markdown: hover,
            mermaid,
            mermaid_by_type,
            suggested_invariants,
            adt_refactors,
            analysis_ms: 0.0,
            slice_files,
        }
    }

    fn analyze_ledger_ilvm_document(&self, uri: &str, rel_path: &str, text: &str) -> OpenDoc {
        let mut diagnostics = Vec::new();
        let mut hover = String::new();
        let ws_files = if self.config.workspace_enabled {
            self.index.all_files()
        } else {
            Vec::new()
        };
        let slice_files = ws_files.len().max(1);

        let ledger = match parse_and_validate_ledger(text, &[]) {
            Ok(l) => l,
            Err(diags) => {
                for d in diags {
                    diagnostics.push(LspDiagnostic {
                        line: d.span.map(|s| s.line.saturating_sub(1)).unwrap_or(0),
                        col: d.span.map(|s| s.col.saturating_sub(1)).unwrap_or(0),
                        severity: 1,
                        code: d.code,
                        message: d.message,
                    });
                }
                let _ = write!(
                    hover,
                    "**ILVM Compiled Ledger Error**: {} diagnostic(s)",
                    diagnostics.len()
                );
                return OpenDoc {
                    uri: uri.to_string(),
                    rel_path: rel_path.to_string(),
                    text: text.to_string(),
                    diagnostics,
                    hover_markdown: hover,
                    mermaid: None,
                    mermaid_by_type: BTreeMap::new(),
                    suggested_invariants: Vec::new(),
                    adt_refactors: Vec::new(),
                    analysis_ms: 0.0,
                    slice_files,
                };
            }
        };

        let mut subtype_passed = 0usize;
        let mut subtype_failed = 0usize;
        let check_cfg = CheckConfig {
            max_states: 8_000,
            ..CheckConfig::default()
        };

        if self.config.workspace_enabled {
            for ob in &ledger.obligations {
                let ob_line = find_obligation_line(text, &ob.id);
                if let (Some(contract_rel), Some(bind)) = (&ob.contract, &ob.bind) {
                    let Some(contract_src) = self.read_ilvm_by_rel(contract_rel) else {
                        diagnostics.push(LspDiagnostic {
                            line: ob_line,
                            col: 0,
                            severity: 1,
                            code: "E_LEDGER_CONTRACT_MISSING".to_string(),
                            message: format!(
                                "[{}] contract `{contract_rel}` not found in workspace",
                                ob.id
                            ),
                        });
                        subtype_failed += 1;
                        continue;
                    };
                    let Ok(contract_ir) = compile_source(&contract_src) else {
                        diagnostics.push(LspDiagnostic {
                            line: ob_line,
                            col: 0,
                            severity: 1,
                            code: "E_LEDGER_CONTRACT_COMPILE".to_string(),
                            message: format!("[{}] contract `{contract_rel}` failed to compile", ob.id),
                        });
                        subtype_failed += 1;
                        continue;
                    };

                    let matcher = scope_matcher_for_bind(bind);
                    let matches = find_types_matching_scope(&ws_files, &matcher);
                    if matches.is_empty() {
                        diagnostics.push(LspDiagnostic {
                            line: ob_line,
                            col: 0,
                            severity: 1,
                            code: "E_VACUOUS_CONTRACT_SCOPE".to_string(),
                            message: format!(
                                "[{}] bind `{}` matched 0 concrete types in workspace",
                                ob.id,
                                bind.describe()
                            ),
                        });
                        subtype_failed += 1;
                        continue;
                    }
                    for m in matches {
                        match extract_fsm_from_sources_with_options(
                            ws_files.clone(),
                            &m.type_name,
                            ScanOptions::default(),
                        ) {
                            Ok(fsm) => match compile_source(&fsm.ilvm_source) {
                                Ok(impl_ir) => {
                                    let res = check_behavioral_subtyping(
                                        &ob.id,
                                        &m.type_name,
                                        &contract_ir,
                                        &impl_ir,
                                        ob.mode,
                                        &check_cfg,
                                    );
                                    if let Some(err) = res.failure {
                                        subtype_failed += 1;
                                        diagnostics.push(LspDiagnostic {
                                            line: ob_line,
                                            col: 0,
                                            severity: 1,
                                            code: "E_SUBTYPE_CONTRACT_VIOLATION".to_string(),
                                            message: format!(
                                                "[{}] `{}` ({}) violates `{contract_rel}`: {err}",
                                                ob.id, m.type_name, m.file
                                            ),
                                        });
                                    } else {
                                        subtype_passed += 1;
                                    }
                                }
                                Err(_) => {
                                    subtype_failed += 1;
                                }
                            },
                            Err(e) => {
                                subtype_failed += 1;
                                diagnostics.push(LspDiagnostic {
                                    line: ob_line,
                                    col: 0,
                                    severity: 1,
                                    code: "E_SUBTYPE_EXTRACT".to_string(),
                                    message: format!(
                                        "[{}] failed to extract `{}`: {e}",
                                        ob.id, m.type_name
                                    ),
                                });
                            }
                        }
                    }
                }
            }
        }

        let status = if diagnostics.is_empty() { "OK" } else { "FAIL" };
        let _ = write!(
            hover,
            "**ILVM Compiled Ledger `{}` v{}** — `{status}`\n\n- Obligations: {} | Exemptions: {}\n- Liskov-Wing Behavioral Subtyping: {} passed, {} failed (workspace files: {})",
            ledger.name,
            ledger.version,
            ledger.obligations.len(),
            ledger.exemptions.len(),
            subtype_passed,
            subtype_failed,
            ws_files.len()
        );

        OpenDoc {
            uri: uri.to_string(),
            rel_path: rel_path.to_string(),
            text: text.to_string(),
            diagnostics,
            hover_markdown: hover,
            mermaid: None,
            mermaid_by_type: BTreeMap::new(),
            suggested_invariants: Vec::new(),
            adt_refactors: Vec::new(),
            analysis_ms: 0.0,
            slice_files,
        }
    }

    fn read_ilvm_by_rel(&self, contract_rel: &str) -> Option<String> {
        let norm = normalize_rel_path(contract_rel);
        if let Some(s) = self.ilvm_files.get(&norm) {
            return Some(s.clone());
        }
        if let Some(root) = self.root_canon.as_deref()
            && let Ok(s) = fs::read_to_string(root.join(&norm))
        {
            return Some(s);
        }
        None
    }

    fn analyze_source_document(&self, uri: &str, rel_path: &str, text: &str) -> OpenDoc {
        let mut diagnostics = Vec::new();
        let mut hover = String::new();
        let mut mermaid = None;
        let mut mermaid_by_type = BTreeMap::new();
        let mut suggested_invariants = Vec::new();
        let mut adt_refactors = Vec::new();

        let is_python = detect_language(rel_path) == Some(Language::Python);
        let single_slice = vec![(rel_path, text)];
        let ws_slice: Vec<(&str, &str)> = if self.config.workspace_enabled {
            let s = self.index.related_files_for(rel_path);
            if s.is_empty() { single_slice } else { s }
        } else {
            single_slice
        };
        let slice_files = ws_slice.len();
        let scan_opts = ScanOptions::default();

        // 1. Cross-file AST + CFG radar (scoped to dependency slice via workspace.rs)
        let scan_rep = scan_sources_with_options(ws_slice.iter().copied(), scan_opts);
        for finding in &scan_rep.findings {
            if normalize_rel_path(&finding.file) == rel_path {
                diagnostics.push(LspDiagnostic {
                    line: finding.line.saturating_sub(1),
                    col: 0,
                    severity: 2,
                    code: finding.kind.as_str().to_string(),
                    message: format!("[{}] {}", finding.type_name, finding.summary),
                });
            }
        }

        // 2. Cross-file Code-First `.ilvm` extraction ONLY for types declared in `rel_path`
        //    (reuses already-computed `scan_rep`, zero redundant re-scan or sibling extraction)
        let local_fsms =
            extract_fsms_for_file_from_report(&ws_slice, &scan_rep, rel_path, scan_opts);
        let lint_cfg = GraphLintConfig {
            max_states: 1_024,
            ..GraphLintConfig::default()
        };
        let gap_cfg = InvariantGapConfig {
            max_states: 1_024,
            check_mutation_score: false,
            max_candidates: 4,
            ..InvariantGapConfig::default()
        };

        let mut summary_lines = Vec::new();
        let mut local_types: BTreeMap<String, usize> = BTreeMap::new();
        for fsm in &local_fsms {
            local_types.insert(fsm.type_name.clone(), fsm.line.saturating_sub(1));

            if let Ok(ir) = compile_source(&fsm.ilvm_source)
                && let Ok(analysis) = analyze_state_graph(&ir, &lint_cfg)
            {
                let first_cex = if !analysis.truncated && analysis.reachable_idle_states <= 256 {
                    check_module(
                        &ir,
                        &CheckConfig {
                            max_states: 1_024,
                            ..CheckConfig::default()
                        },
                    )
                    .ok()
                    .and_then(|r| r.violation)
                } else {
                    None
                };
                let mmd = emit_mermaid(&ir, first_cex.as_ref());
                if mermaid.is_none() {
                    mermaid = Some(mmd.clone());
                }
                mermaid_by_type.insert(fsm.type_name.clone(), mmd);

                let insert_line = fsm.line.saturating_sub(1);
                let mut mined_count = 0usize;
                let mut adt_tags = Vec::new();
                if !analysis.truncated
                    && ir.fields.len() <= 12
                    && let Ok(gap) = analyze_invariant_gaps(&ir, &gap_cfg)
                {
                    for cand in gap.candidates.iter().take(2) {
                        mined_count += 1;
                        suggested_invariants.push(InvariantCodeActionCandidate {
                            type_name: fsm.type_name.clone(),
                            insert_line,
                            expr: cand.expr.clone(),
                            is_ilvm: false,
                            is_python,
                        });
                    }
                    for adt in gap.adt_refactors {
                        adt_tags.push(format!(
                            "`{}` (-{} ghost)",
                            adt.kind.as_str(),
                            adt.ghost_states_eliminated
                        ));
                        adt_refactors.push(AdtCodeActionCandidate {
                            type_name: fsm.type_name.clone(),
                            insert_line,
                            is_python,
                            suggestion: adt,
                        });
                    }
                }
                if mined_count == 0
                    && let Some((lhs, rhs)) = analysis.implied_invariants.first()
                {
                    suggested_invariants.push(InvariantCodeActionCandidate {
                        type_name: fsm.type_name.clone(),
                        insert_line,
                        expr: format!("{lhs} => {rhs}"),
                        is_ilvm: false,
                        is_python,
                    });
                }

                let inv_count = ir.invariants.len();
                let mut line_md = format!(
                    "- `{}`: **{} reachable** / {} Cartesian (**{:.1}% ghost**), {} invariant(s), {} violation(s)",
                    fsm.type_name,
                    analysis.reachable_idle_states,
                    analysis.cartesian_states,
                    analysis.ghost_state_ratio * 100.0,
                    inv_count,
                    analysis.violations.len()
                );
                if !adt_tags.is_empty() {
                    let _ = write!(line_md, " — refactors: {}", adt_tags.join(", "));
                }
                summary_lines.push(line_md);

                for v in &analysis.violations {
                    let sev = if v.confidence == TraceConfidence::Exact {
                        1
                    } else {
                        2
                    };
                    diagnostics.push(LspDiagnostic {
                        line: fsm.line.saturating_sub(1),
                        col: 0,
                        severity: sev,
                        code: v.id.clone(),
                        message: format!(
                            "[{} / {}] {}",
                            fsm.type_name,
                            v.confidence.as_str(),
                            v.message
                        ),
                    });
                }
            }
        }

        // 3. Cross-file Compiled Ledger Behavioral Subtyping (`bind implements Trait => Contract`)
        //    Uses cached parsed ledgers; zero cost when no `bind:` obligations exist!
        let mut contract_notes = Vec::new();
        if self.config.workspace_enabled && !self.compiled_ledgers.is_empty() {
            let check_cfg = CheckConfig {
                max_states: 2_048,
                ..CheckConfig::default()
            };
            let single_file_scope = [(rel_path, text)];
            for (ledger_rel, ledger) in &self.compiled_ledgers {
                for ob in &ledger.obligations {
                    let (Some(contract_rel), Some(bind)) = (&ob.contract, &ob.bind) else {
                        continue;
                    };
                    let matcher = scope_matcher_for_bind(bind);
                    let local_matches = find_types_matching_scope(&single_file_scope, &matcher);
                    if local_matches.is_empty() {
                        continue;
                    }
                    let Some(contract_src) = self.read_ilvm_by_rel(contract_rel) else {
                        continue;
                    };
                    let Ok(contract_ir) = compile_source(&contract_src) else {
                        continue;
                    };
                    for m in local_matches {
                        let Ok(fsm) = extract_fsm_from_sources_with_options(
                            ws_slice.iter().copied(),
                            &m.type_name,
                            scan_opts,
                        ) else {
                            continue;
                        };
                        let Ok(impl_ir) = compile_source(&fsm.ilvm_source) else {
                            continue;
                        };
                        let res = check_behavioral_subtyping(
                            &ob.id,
                            &m.type_name,
                            &contract_ir,
                            &impl_ir,
                            ob.mode,
                            &check_cfg,
                        );
                        let diag_line = local_types
                            .get(&m.type_name)
                            .copied()
                            .unwrap_or_else(|| fsm.line.saturating_sub(1));
                        if let Some(err) = res.failure {
                            contract_notes.push(format!(
                                "- Contract `{}` (`{}` via `{ledger_rel}`): **FAIL** — {err}",
                                ob.id, m.type_name
                            ));
                            diagnostics.push(LspDiagnostic {
                                line: diag_line,
                                col: 0,
                                severity: 1,
                                code: "E_SUBTYPE_CONTRACT_VIOLATION".to_string(),
                                message: format!(
                                    "[{} / {}] Liskov-Wing contract `{contract_rel}` violated: {err}",
                                    ob.id, m.type_name
                                ),
                            });
                        } else {
                            contract_notes.push(format!(
                                "- Contract `{}` (`{}` via `{ledger_rel}`): **PASS** (`{contract_rel}`)",
                                ob.id, m.type_name
                            ));
                        }
                    }
                }
            }
        }

        // 4. Build rich hover summary (including workspace cross-file links & related peer FSMs)
        let ws_links = &scan_rep.workspace_links;
        let ws_badge = if self.config.workspace_enabled {
            format!(
                "Workspace Mode (`{}` file(s) in dependency slice; cross-file links: impls={}, supers={}, super_calls={}, wrappers={})",
                slice_files,
                ws_links.cross_file_impls,
                ws_links.cross_file_superclasses,
                ws_links.cross_file_super_calls,
                ws_links.wrapper_inner_links
            )
        } else {
            "Single-File Mode (`--single-file`)".to_string()
        };

        if summary_lines.is_empty() {
            let peer_fsms: Vec<String> = scan_rep
                .matrices
                .iter()
                .filter(|m| normalize_rel_path(&m.file) != rel_path)
                .take(4)
                .map(|m| format!("`{}` ({})", m.type_name, m.file))
                .collect();
            let _ = write!(
                hover,
                "**ILVM Live Analysis** — {ws_badge}\n\n- AST/CFG findings in file: {}",
                diagnostics.len()
            );
            if !peer_fsms.is_empty() {
                let _ = write!(hover, "\n- Linked workspace FSM(s): {}", peer_fsms.join(", "));
            }
        } else {
            let _ = write!(
                hover,
                "**ILVM Live Code-First Verification** — {ws_badge}\n\n{}",
                summary_lines.join("\n")
            );
        }
        if !contract_notes.is_empty() {
            let _ = write!(hover, "\n\n**Bound Ledger Contracts**:\n{}", contract_notes.join("\n"));
        }

        OpenDoc {
            uri: uri.to_string(),
            rel_path: rel_path.to_string(),
            text: text.to_string(),
            diagnostics,
            hover_markdown: hover,
            mermaid,
            mermaid_by_type,
            suggested_invariants,
            adt_refactors,
            analysis_ms: 0.0,
            slice_files,
        }
    }
}

/// Core testable LSP message loop operating over arbitrary `BufRead` / `Write` streams.
pub(crate) fn run_lsp_session_with_config<R: BufRead, W: Write + Send + 'static>(
    reader: &mut R,
    writer: W,
    config: LspConfig,
) -> io::Result<()> {
    let shared = Arc::new((Mutex::new(LspShared::new(config)), Condvar::new()));
    let writer_arc = Arc::new(Mutex::new(writer));

    // Spawn lightweight stdlib background worker for debounced `didChange` analysis.
    let worker_shared = Arc::clone(&shared);
    let worker_writer = Arc::clone(&writer_arc);
    let worker = thread::spawn(move || {
        let (lock, cvar) = &*worker_shared;
        loop {
            let due_uris: Vec<String> = {
                let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                loop {
                    if st.closed
                        || st.lifecycle.state.phase == lsp_lifecycle_v1::SessionPhase::ShuttingDown
                        || st.lifecycle.state.phase == lsp_lifecycle_v1::SessionPhase::Exited
                    {
                        return;
                    }
                    let now = Instant::now();
                    let ready: Vec<String> = st
                        .pending_debounced
                        .iter()
                        .filter(|(_, (deadline, _))| *deadline <= now)
                        .map(|(u, _)| u.clone())
                        .collect();
                    if !ready.is_empty() {
                        for u in &ready {
                            st.pending_debounced.remove(u);
                        }
                        break ready;
                    }
                    if let Some(next_deadline) =
                        st.pending_debounced.values().map(|(d, _)| *d).min()
                    {
                        let wait_dur = next_deadline.saturating_duration_since(now);
                        let (guard, _) = cvar
                            .wait_timeout(st, wait_dur)
                            .unwrap_or_else(|e| e.into_inner());
                        st = guard;
                    } else {
                        st = cvar.wait(st).unwrap_or_else(|e| e.into_inner());
                    }
                }
            };

            for uri in due_uris {
                let notifs = {
                    let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                    if st.closed
                        || st.lifecycle.state.phase != lsp_lifecycle_v1::SessionPhase::Ready
                    {
                        return;
                    }
                    let notifs = st.analyze_uri(&uri, true);
                    if st.lifecycle.state.has_pending_debounce {
                        let still_has_pending = !st.pending_debounced.is_empty();
                        st.drive_lifecycle(
                            lsp_lifecycle_v1::Input::StartFlushDebounce { still_has_pending },
                            |eff, state| match eff {
                                lsp_lifecycle_v1::Effect::PublishDiagnostics => {
                                    state.diagnostics_published = true;
                                    lsp_lifecycle_v1::EffectOutcome::PublishDiagnosticsOk
                                }
                                _ => lsp_lifecycle_v1::EffectOutcome::Rejected,
                            },
                        );
                    }
                    notifs
                };
                if !notifs.is_empty() {
                    let mut w = worker_writer.lock().unwrap_or_else(|e| e.into_inner());
                    for n in notifs {
                        if write_lsp_message(&mut *w, &n).is_err() {
                            return;
                        }
                    }
                }
            }
        }
    });

    let mut shutdown_requested = false;
    let mut loop_err: Option<io::Error> = None;

    loop {
        let payload = match read_lsp_message(reader) {
            Ok(Some(p)) => p,
            Ok(None) => break,
            Err(e) => {
                loop_err = Some(e);
                break;
            }
        };
        let Ok(LJson::Obj(msg)) = parse_ljson(&payload) else {
            continue;
        };
        let method = msg
            .get("method")
            .and_then(|v| match v {
                LJson::Str(s) => Some(s.as_str()),
                _ => None,
            })
            .unwrap_or("");
        let id_raw = msg.get("id").map(format_ljson);

        let write_res: io::Result<()> = match method {
            "initialize" => {
                let root_opt = extract_init_root(&msg);
                let init_debounce = extract_init_debounce_ms(&msg);
                let init_ws_opt = extract_init_workspace_enabled(&msg);
                {
                    let (lock, _) = &*shared;
                    let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                    if let Some(ms) = init_debounce {
                        st.config.debounce_ms = ms;
                    }
                    if let Some(ws_en) = init_ws_opt {
                        st.config.workspace_enabled = ws_en;
                    }
                    let ws_enabled = st.config.workspace_enabled;
                    st.init_workspace(root_opt);
                    if st.lifecycle.state.phase == lsp_lifecycle_v1::SessionPhase::Uninitialized {
                        st.drive_lifecycle(
                            lsp_lifecycle_v1::Input::StartInitializeSession {
                                enable_workspace: ws_enabled,
                            },
                            |eff, state| match eff {
                                lsp_lifecycle_v1::Effect::IndexWorkspace => {
                                    state.workspace_indexed = true;
                                    lsp_lifecycle_v1::EffectOutcome::IndexWorkspaceOk
                                }
                                _ => lsp_lifecycle_v1::EffectOutcome::Rejected,
                            },
                        );
                    }
                }
                if let Some(id) = id_raw {
                    let resp = format!(
                        "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":{{\"capabilities\":{{\"textDocumentSync\":{{\"openClose\":true,\"change\":1,\"save\":{{\"includeText\":true}}}},\"hoverProvider\":true,\"documentFormattingProvider\":true,\"codeActionProvider\":{{\"codeActionKinds\":[\"quickfix\",\"refactor.rewrite\"]}},\"executeCommandProvider\":{{\"commands\":[\"ilvm.mermaidGraph\",\"ilvm.previewAdtRefactor\",\"ilvm.workspaceStatus\"]}}}},\"serverInfo\":{{\"name\":\"ilvm-lsp\",\"version\":\"{}\"}}}}}}",
                        env!("CARGO_PKG_VERSION")
                    );
                    write_shared(&writer_arc, &resp)
                } else {
                    Ok(())
                }
            }
            "initialized" => Ok(()),
            "shutdown" => {
                shutdown_requested = true;
                {
                    let (lock, cvar) = &*shared;
                    let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                    st.pending_debounced.clear();
                    if matches!(
                        st.lifecycle.state.phase,
                        lsp_lifecycle_v1::SessionPhase::Uninitialized
                            | lsp_lifecycle_v1::SessionPhase::Ready
                    ) {
                        st.drive_lifecycle(
                            lsp_lifecycle_v1::Input::StartShutdownSession,
                            |_, _| lsp_lifecycle_v1::EffectOutcome::Rejected,
                        );
                    }
                    cvar.notify_all();
                }
                if let Some(id) = id_raw {
                    let resp = format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":null}}");
                    write_shared(&writer_arc, &resp)
                } else {
                    Ok(())
                }
            }
            "exit" => {
                let _ = shutdown_requested;
                break;
            }
            "textDocument/didOpen" => {
                if let Some((uri, text)) = extract_did_open(&msg) {
                    let notifs = {
                        let (lock, _) = &*shared;
                        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                        st.upsert_open_buffer(&uri, text);
                        st.pending_debounced.remove(&uri);
                        let notifs = st.analyze_uri(&uri, false);
                        if st.lifecycle.state.phase == lsp_lifecycle_v1::SessionPhase::Ready {
                            let remaining_pending = !st.pending_debounced.is_empty();
                            st.drive_lifecycle(
                                lsp_lifecycle_v1::Input::StartOpenDocument { remaining_pending },
                                |eff, state| match eff {
                                    lsp_lifecycle_v1::Effect::PublishDiagnostics => {
                                        state.diagnostics_published = true;
                                        lsp_lifecycle_v1::EffectOutcome::PublishDiagnosticsOk
                                    }
                                    _ => lsp_lifecycle_v1::EffectOutcome::Rejected,
                                },
                            );
                        }
                        notifs
                    };
                    write_many_shared(&writer_arc, &notifs)
                } else {
                    Ok(())
                }
            }
            "textDocument/didChange" => {
                if let Some((uri, text)) = extract_did_change(&msg) {
                    let immediate_notifs = {
                        let (lock, cvar) = &*shared;
                        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                        st.upsert_open_buffer(&uri, text);
                        if st.config.debounce_ms == 0 {
                            st.pending_debounced.remove(&uri);
                            let notifs = st.analyze_uri(&uri, true);
                            if st.lifecycle.state.phase == lsp_lifecycle_v1::SessionPhase::Ready {
                                let remaining_pending = !st.pending_debounced.is_empty();
                                st.drive_lifecycle(
                                    lsp_lifecycle_v1::Input::StartEditDocument {
                                        use_debounce: false,
                                        remaining_pending,
                                    },
                                    |eff, state| match eff {
                                        lsp_lifecycle_v1::Effect::PublishDiagnostics => {
                                            state.diagnostics_published = true;
                                            lsp_lifecycle_v1::EffectOutcome::PublishDiagnosticsOk
                                        }
                                        _ => lsp_lifecycle_v1::EffectOutcome::Rejected,
                                    },
                                );
                            }
                            notifs
                        } else {
                            if st.pending_debounced.contains_key(&uri) {
                                st.debounced_coalesced_count += 1;
                            }
                            st.generation += 1;
                            let gen_id = st.generation;
                            let deadline =
                                Instant::now() + Duration::from_millis(st.config.debounce_ms);
                            st.pending_debounced.insert(uri, (deadline, gen_id));
                            if st.lifecycle.state.phase == lsp_lifecycle_v1::SessionPhase::Ready {
                                st.drive_lifecycle(
                                    lsp_lifecycle_v1::Input::StartEditDocument {
                                        use_debounce: true,
                                        remaining_pending: true,
                                    },
                                    |_, _| lsp_lifecycle_v1::EffectOutcome::Rejected,
                                );
                            }
                            cvar.notify_one();
                            Vec::new()
                        }
                    };
                    write_many_shared(&writer_arc, &immediate_notifs)
                } else {
                    Ok(())
                }
            }
            "textDocument/didSave" => {
                if let Some((uri, text_opt)) = extract_did_save(&msg) {
                    let notifs = {
                        let (lock, _) = &*shared;
                        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                        let text = text_opt
                            .or_else(|| st.open_docs.get(&uri).map(|d| d.text.clone()))
                            .or_else(|| fs::read_to_string(uri_to_fs_path(&uri)).ok());
                        if let Some(t) = text {
                            let rel = st.upsert_open_buffer(&uri, t.clone());
                            if !rel.ends_with(".ilvm") {
                                st.disk_sources.insert(rel, t);
                            }
                            st.pending_debounced.remove(&uri);
                            let notifs = st.analyze_uri(&uri, true);
                            if st.lifecycle.state.phase == lsp_lifecycle_v1::SessionPhase::Ready
                                && st.lifecycle.state.has_open_docs
                            {
                                let still_has_pending = !st.pending_debounced.is_empty();
                                st.drive_lifecycle(
                                    lsp_lifecycle_v1::Input::StartSaveDocument {
                                        still_has_pending,
                                    },
                                    |eff, state| match eff {
                                        lsp_lifecycle_v1::Effect::PublishDiagnostics => {
                                            state.diagnostics_published = true;
                                            lsp_lifecycle_v1::EffectOutcome::PublishDiagnosticsOk
                                        }
                                        _ => lsp_lifecycle_v1::EffectOutcome::Rejected,
                                    },
                                );
                            }
                            notifs
                        } else {
                            Vec::new()
                        }
                    };
                    write_many_shared(&writer_arc, &notifs)
                } else {
                    Ok(())
                }
            }
            "textDocument/didClose" => {
                if let Some(uri) = extract_text_doc_uri(&msg) {
                    {
                        let (lock, _) = &*shared;
                        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                        st.pending_debounced.remove(&uri);
                        st.open_docs.remove(&uri);
                        if let Some(rel) = st.uri_to_rel.remove(&uri) {
                            st.rel_to_uri.remove(&rel);
                            if !rel.ends_with(".ilvm") {
                                if let Some(disk_text) = st.disk_sources.get(&rel).cloned() {
                                    st.index.upsert_file(&rel, disk_text);
                                } else {
                                    st.index.remove_file(&rel);
                                }
                            }
                        }
                        if st.lifecycle.state.phase == lsp_lifecycle_v1::SessionPhase::Ready {
                            let remaining_open = !st.open_docs.is_empty();
                            let remaining_pending = !st.pending_debounced.is_empty();
                            st.drive_lifecycle(
                                lsp_lifecycle_v1::Input::StartCloseDocument {
                                    remaining_open,
                                    remaining_pending,
                                },
                                |_, _| lsp_lifecycle_v1::EffectOutcome::Rejected,
                            );
                        }
                    }
                    let clear = format!(
                        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/publishDiagnostics\",\"params\":{{\"uri\":\"{}\",\"diagnostics\":[]}}}}",
                        json_esc(&uri)
                    );
                    write_shared(&writer_arc, &clear)
                } else {
                    Ok(())
                }
            }
            "textDocument/hover" => {
                if let Some(id) = id_raw {
                    let (pending_notifs, resp) = {
                        let (lock, _) = &*shared;
                        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                        let mut notifs = Vec::new();
                        if let Some(uri) = extract_text_doc_uri(&msg) {
                            if st.pending_debounced.remove(&uri).is_some() {
                                notifs = st.analyze_uri(&uri, true);
                                if st.lifecycle.state.phase == lsp_lifecycle_v1::SessionPhase::Ready
                                    && st.lifecycle.state.has_pending_debounce
                                {
                                    let still_has_pending = !st.pending_debounced.is_empty();
                                    st.drive_lifecycle(
                                        lsp_lifecycle_v1::Input::StartFlushDebounce {
                                            still_has_pending,
                                        },
                                        |eff, state| match eff {
                                            lsp_lifecycle_v1::Effect::PublishDiagnostics => {
                                                state.diagnostics_published = true;
                                                lsp_lifecycle_v1::EffectOutcome::PublishDiagnosticsOk
                                            }
                                            _ => lsp_lifecycle_v1::EffectOutcome::Rejected,
                                        },
                                    );
                                }
                            }
                            let resp = if let Some(doc) = st.open_docs.get(&uri) {
                                format!(
                                    "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":{{\"contents\":{{\"kind\":\"markdown\",\"value\":\"{}\"}}}}}}",
                                    json_esc(&doc.hover_markdown)
                                )
                            } else {
                                format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":null}}")
                            };
                            (notifs, resp)
                        } else {
                            (
                                notifs,
                                format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":null}}"),
                            )
                        }
                    };
                    write_many_shared(&writer_arc, &pending_notifs)
                        .and_then(|_| write_shared(&writer_arc, &resp))
                } else {
                    Ok(())
                }
            }
            "textDocument/codeAction" => {
                if let Some(id) = id_raw {
                    let (pending_notifs, resp) = {
                        let (lock, _) = &*shared;
                        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                        let mut notifs = Vec::new();
                        let mut actions = Vec::new();
                        if let Some(uri) = extract_text_doc_uri(&msg) {
                            if st.pending_debounced.remove(&uri).is_some() {
                                notifs = st.analyze_uri(&uri, true);
                                if st.lifecycle.state.phase == lsp_lifecycle_v1::SessionPhase::Ready
                                    && st.lifecycle.state.has_pending_debounce
                                {
                                    let still_has_pending = !st.pending_debounced.is_empty();
                                    st.drive_lifecycle(
                                        lsp_lifecycle_v1::Input::StartFlushDebounce {
                                            still_has_pending,
                                        },
                                        |eff, state| match eff {
                                            lsp_lifecycle_v1::Effect::PublishDiagnostics => {
                                                state.diagnostics_published = true;
                                                lsp_lifecycle_v1::EffectOutcome::PublishDiagnosticsOk
                                            }
                                            _ => lsp_lifecycle_v1::EffectOutcome::Rejected,
                                        },
                                    );
                                }
                            }
                            if let Some(doc) = st.open_docs.get(&uri) {
                                build_code_actions(doc, &mut actions);
                            }
                        }
                        let resp = format!(
                            "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":[{}]}}",
                            actions.join(",")
                        );
                        (notifs, resp)
                    };
                    write_many_shared(&writer_arc, &pending_notifs)
                        .and_then(|_| write_shared(&writer_arc, &resp))
                } else {
                    Ok(())
                }
            }
            "textDocument/formatting" => {
                if let Some(id) = id_raw {
                    let resp = {
                        let (lock, _) = &*shared;
                        let st = lock.lock().unwrap_or_else(|e| e.into_inner());
                        if let Some(uri) = extract_text_doc_uri(&msg)
                            && let Some(doc) = st.open_docs.get(&uri)
                            && doc.rel_path.ends_with(".ilvm")
                        {
                            match format_ilvm_source(&doc.text) {
                                Ok(formatted) if formatted == doc.text => {
                                    format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":[]}}")
                                }
                                Ok(formatted) => {
                                    let end_line = doc.text.lines().count();
                                    let last_line_len = doc
                                        .text
                                        .rsplit_once('\n')
                                        .map(|(_, tail)| tail.encode_utf16().count())
                                        .unwrap_or_else(|| doc.text.encode_utf16().count());
                                    format!(
                                        "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":[{{\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":{end_line},\"character\":{last_line_len}}}}},\"newText\":\"{}\"}}]}}",
                                        json_esc(&formatted)
                                    )
                                }
                                Err(_) => {
                                    format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":null}}")
                                }
                            }
                        } else {
                            format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":[]}}")
                        }
                    };
                    write_shared(&writer_arc, &resp)
                } else {
                    Ok(())
                }
            }
            "workspace/executeCommand" => {
                if let Some(id) = id_raw {
                    let (pending_notifs, resp) = {
                        let (lock, _) = &*shared;
                        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                        let mut notifs = Vec::new();
                        if let Some(arg_uri) = extract_command_first_arg(&msg)
                            && st.pending_debounced.remove(&arg_uri).is_some()
                        {
                            notifs = st.analyze_uri(&arg_uri, true);
                            if st.lifecycle.state.phase == lsp_lifecycle_v1::SessionPhase::Ready
                                && st.lifecycle.state.has_pending_debounce
                            {
                                let still_has_pending = !st.pending_debounced.is_empty();
                                st.drive_lifecycle(
                                    lsp_lifecycle_v1::Input::StartFlushDebounce {
                                        still_has_pending,
                                    },
                                    |eff, state| match eff {
                                        lsp_lifecycle_v1::Effect::PublishDiagnostics => {
                                            state.diagnostics_published = true;
                                            lsp_lifecycle_v1::EffectOutcome::PublishDiagnosticsOk
                                        }
                                        _ => lsp_lifecycle_v1::EffectOutcome::Rejected,
                                    },
                                );
                            }
                        }
                        let result_json = handle_execute_command(&msg, &st);
                        let resp =
                            format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":{result_json}}}");
                        (notifs, resp)
                    };
                    write_many_shared(&writer_arc, &pending_notifs)
                        .and_then(|_| write_shared(&writer_arc, &resp))
                } else {
                    Ok(())
                }
            }
            _ => {
                if let Some(id) = id_raw {
                    let resp = format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":null}}");
                    write_shared(&writer_arc, &resp)
                } else {
                    Ok(())
                }
            }
        };

        if let Err(e) = write_res {
            loop_err = Some(e);
            break;
        }
    }

    // Signal background debounce worker to exit cleanly and join it.
    {
        let (lock, cvar) = &*shared;
        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
        st.closed = true;
        st.pending_debounced.clear();
        st.open_docs.clear();
        if st.lifecycle.state.phase != lsp_lifecycle_v1::SessionPhase::Exited {
            st.drive_lifecycle(lsp_lifecycle_v1::Input::StartExitSession, |_, _| {
                lsp_lifecycle_v1::EffectOutcome::Rejected
            });
        }
        cvar.notify_all();
    }
    let _ = worker.join();

    if let Some(e) = loop_err {
        Err(e)
    } else {
        Ok(())
    }
}

fn write_shared<W: Write>(writer_arc: &Arc<Mutex<W>>, body: &str) -> io::Result<()> {
    let mut w = writer_arc.lock().unwrap_or_else(|e| e.into_inner());
    write_lsp_message(&mut *w, body)
}

fn write_many_shared<W: Write>(writer_arc: &Arc<Mutex<W>>, bodies: &[String]) -> io::Result<()> {
    if bodies.is_empty() {
        return Ok(());
    }
    let mut w = writer_arc.lock().unwrap_or_else(|e| e.into_inner());
    for b in bodies {
        write_lsp_message(&mut *w, b)?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Actionable CodeActions (Exact Ambiguous Insertion, Mined @ilvm-invariant, ADT Previews)
// ---------------------------------------------------------------------------

fn build_code_actions(doc: &OpenDoc, actions: &mut Vec<String>) {
    // 1. Exact Fail-Closed `Ambiguous` handler quick-fix inside `.ilvm` `on { ... }` blocks
    let mut fixed_amb_lines = BTreeSet::new();
    for d in &doc.diagnostics {
        if d.code == "E_MISSING_AMBIGUOUS_HANDLER" && fixed_amb_lines.insert(d.line) {
            let (ins_line, ins_col, new_text) = compute_ambiguous_insert(&doc.text, d.line);
            actions.push(format!(
                "{{\"title\":\"Add Fail-Closed Ambiguous arm\",\"kind\":\"quickfix\",\"edit\":{{\"changes\":{{\"{}\":[{{\"range\":{{\"start\":{{\"line\":{},\"character\":{}}},\"end\":{{\"line\":{},\"character\":{}}}}},\"newText\":\"{}\"}}]}}}}}}",
                json_esc(&doc.uri),
                ins_line,
                ins_col,
                ins_line,
                ins_col,
                json_esc(&new_text)
            ));
        }
    }

    // 2. Insert mined `@ilvm-invariant` (or `.ilvm` `invariant ...`) directly above target type
    for (idx, cand) in doc.suggested_invariants.iter().enumerate() {
        let indent = line_leading_whitespace(&doc.text, cand.insert_line);
        let (title, new_text) = if cand.is_ilvm {
            (
                format!("Insert mined invariant: {}", cand.expr),
                format!(
                    "{indent}invariant INV_MINED_{} \"mined contract\" {{ {} }}\n",
                    idx + 1,
                    cand.expr
                ),
            )
        } else {
            let prefix = if cand.is_python { "#" } else { "//" };
            (
                format!("Insert @ilvm-invariant for {}: {}", cand.type_name, cand.expr),
                format!(
                    "{indent}{prefix} @ilvm-invariant INV_MINED_{}: {}\n",
                    idx + 1,
                    cand.expr
                ),
            )
        };
        actions.push(format!(
            "{{\"title\":\"{}\",\"kind\":\"quickfix\",\"edit\":{{\"changes\":{{\"{}\":[{{\"range\":{{\"start\":{{\"line\":{},\"character\":0}},\"end\":{{\"line\":{},\"character\":0}}}},\"newText\":\"{}\"}}]}}}}}}",
            json_esc(&title),
            json_esc(&doc.uri),
            cand.insert_line,
            cand.insert_line,
            json_esc(&new_text)
        ));
    }

    // 3. Preview `ADT_MUTEX_ENUM` / `ADT_BUNDLE` / `ADT_NEST` / `ADT_LIFECYCLE_ENUM` refactorings
    for adt in &doc.adt_refactors {
        let s = &adt.suggestion;
        let title = format!(
            "Preview {} refactor for {} (eliminates {} ghost states: {} -> {})",
            s.kind.as_str(),
            adt.type_name,
            s.ghost_states_eliminated,
            s.cartesian_before,
            s.adt_states_after
        );
        let indent = line_leading_whitespace(&doc.text, adt.insert_line);
        let prefix = if adt.is_python { "#" } else { "//" };
        let mut block = String::new();
        let _ = writeln!(
            block,
            "{indent}{prefix} [ILVM {} Refactor Preview for `{}`: fields [{}], {} -> {} states (-{} ghost)]",
            s.kind.as_str(),
            adt.type_name,
            s.fields.join(", "),
            s.cartesian_before,
            s.adt_states_after,
            s.ghost_states_eliminated
        );
        for sk_line in s.skeleton.lines() {
            let _ = writeln!(block, "{indent}{prefix} {sk_line}");
        }
        actions.push(format!(
            "{{\"title\":\"{}\",\"kind\":\"refactor.rewrite\",\"edit\":{{\"changes\":{{\"{}\":[{{\"range\":{{\"start\":{{\"line\":{},\"character\":0}},\"end\":{{\"line\":{},\"character\":0}}}},\"newText\":\"{}\"}}]}}}}}}",
            json_esc(&title),
            json_esc(&doc.uri),
            adt.insert_line,
            adt.insert_line,
            json_esc(&block)
        ));
    }
}

/// Find the exact `(line, character)` immediately before the closing `}` of the `on { ... }`
/// block starting at or after `diag_line` so inserting `Ambiguous => { return Err("ambiguous"); }`
/// always yields valid `.ilvm` syntax (both single-line and multi-line forms).
fn compute_ambiguous_insert(text: &str, diag_line: usize) -> (usize, usize, String) {
    let lines: Vec<&str> = text.lines().collect();
    if lines.is_empty() {
        return (0, 0, "    Ambiguous => { return Err(\"ambiguous\"); }\n".to_string());
    }

    // Locate `on` followed by `{` starting from diag_line (searching upward by 1 line if needed)
    let search_start = diag_line.saturating_sub(1);
    let mut open_pos: Option<(usize, usize)> = None;
    for (li, line_str) in lines.iter().enumerate().skip(search_start) {
        if let Some(brace_col) = find_on_open_brace(line_str) {
            open_pos = Some((li, brace_col));
            break;
        }
    }
    let Some((open_line, open_col)) = open_pos else {
        return (
            diag_line,
            0,
            "    Ambiguous => { return Err(\"ambiguous\"); }\n".to_string(),
        );
    };

    // Walk forward tracking brace depth & string literals to find the matching `}`
    let mut depth: usize = 0;
    let mut in_str = false;
    let mut escaped = false;
    for (li, line_str) in lines.iter().enumerate().skip(open_line) {
        let start_col = if li == open_line { open_col } else { 0 };
        for (ci, ch) in line_str.char_indices().skip_while(|(i, _)| *i < start_col) {
            if in_str {
                if escaped {
                    escaped = false;
                } else if ch == '\\' {
                    escaped = true;
                } else if ch == '"' {
                    in_str = false;
                }
                continue;
            }
            match ch {
                '"' => in_str = true,
                '{' => depth += 1,
                '}' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        if li == open_line {
                            return (
                                li,
                                ci,
                                " Ambiguous => { return Err(\"ambiguous\"); } ".to_string(),
                            );
                        }
                        let indent = line_leading_whitespace(text, li);
                        return (
                            li,
                            0,
                            format!("{indent}    Ambiguous => {{ return Err(\"ambiguous\"); }}\n"),
                        );
                    }
                }
                _ => {}
            }
        }
    }

    (
        diag_line,
        0,
        "    Ambiguous => { return Err(\"ambiguous\"); }\n".to_string(),
    )
}

fn find_on_open_brace(line: &str) -> Option<usize> {
    let bytes = line.as_bytes();
    let mut i = 0;
    let mut in_str = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        if bytes[i..].starts_with(b"on") {
            let prev_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let next_i = i + 2;
            let next_ok = next_i < bytes.len()
                && !(bytes[next_i].is_ascii_alphanumeric() || bytes[next_i] == b'_');
            if prev_ok && next_ok {
                let mut j = next_i;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if bytes.get(j) == Some(&b'{') {
                    return Some(j);
                }
            }
        }
        i += 1;
    }
    None
}

fn find_ilvm_invariant_insert_line(text: &str) -> usize {
    for (idx, line) in text.lines().enumerate() {
        let t = line.trim_start();
        if t.starts_with("flow ") || t.starts_with("invariant ") {
            return idx;
        }
    }
    text.lines().count()
}

fn find_obligation_line(text: &str, ob_id: &str) -> usize {
    for (idx, line) in text.lines().enumerate() {
        if line.contains("obligation") && line.contains(ob_id) {
            return idx;
        }
    }
    0
}

fn line_leading_whitespace(text: &str, line_idx: usize) -> String {
    text.lines()
        .nth(line_idx)
        .map(|l| l.chars().take_while(|c| *c == ' ' || *c == '\t').collect())
        .unwrap_or_default()
}

fn scope_matcher_for_bind(bind: &ContractBindTarget) -> ScopeMatcher {
    match bind {
        ContractBindTarget::Implements(t) => ScopeMatcher::Implements(t.clone()),
        ContractBindTarget::Extends(b) => ScopeMatcher::Extends(b.clone()),
        ContractBindTarget::TypeName(n) => ScopeMatcher::TypeName(n.clone()),
        ContractBindTarget::PathPrefix(p) => ScopeMatcher::PathPrefix(p.clone()),
    }
}

// ---------------------------------------------------------------------------
// `workspace/executeCommand` Handlers
// ---------------------------------------------------------------------------

fn handle_execute_command(msg: &BTreeMap<String, LJson>, st: &LspShared) -> String {
    let Some(LJson::Obj(params)) = msg.get("params") else {
        return "null".to_string();
    };
    let cmd = params
        .get("command")
        .and_then(|v| match v {
            LJson::Str(s) => Some(s.as_str()),
            _ => None,
        })
        .unwrap_or("");
    let args = params.get("arguments").and_then(|v| match v {
        LJson::Arr(a) => Some(a.as_slice()),
        _ => None,
    });
    let arg0 = args
        .and_then(|a| a.first())
        .and_then(|v| match v {
            LJson::Str(s) => Some(s.as_str()),
            _ => None,
        })
        .unwrap_or("");
    let arg1 = args.and_then(|a| a.get(1)).and_then(|v| match v {
        LJson::Str(s) => Some(s.as_str()),
        _ => None,
    });

    match cmd {
        "ilvm.mermaidGraph" => {
            if let Some(doc) = st.open_docs.get(arg0) {
                let mmd = arg1
                    .and_then(|ty| doc.mermaid_by_type.get(ty).map(String::as_str))
                    .or(doc.mermaid.as_deref())
                    .unwrap_or("");
                format!(
                    "{{\"uri\":\"{}\",\"mermaid\":\"{}\",\"diagnostic_count\":{},\"slice_files\":{}}}",
                    json_esc(arg0),
                    json_esc(mmd),
                    doc.diagnostics.len(),
                    doc.slice_files
                )
            } else {
                "null".to_string()
            }
        }
        "ilvm.previewAdtRefactor" => {
            if let Some(doc) = st.open_docs.get(arg0) {
                let items: Vec<String> = doc
                    .adt_refactors
                    .iter()
                    .map(|a| {
                        let s = &a.suggestion;
                        format!(
                            "{{\"type_name\":\"{}\",\"kind\":\"{}\",\"fields\":[{}],\"cartesian_before\":{},\"adt_states_after\":{},\"ghost_states_eliminated\":{},\"skeleton\":\"{}\"}}",
                            json_esc(&a.type_name),
                            json_esc(s.kind.as_str()),
                            s.fields
                                .iter()
                                .map(|f| format!("\"{}\"", json_esc(f)))
                                .collect::<Vec<_>>()
                                .join(","),
                            s.cartesian_before,
                            s.adt_states_after,
                            s.ghost_states_eliminated,
                            json_esc(&s.skeleton)
                        )
                    })
                    .collect();
                format!(
                    "{{\"uri\":\"{}\",\"refactors\":[{}]}}",
                    json_esc(arg0),
                    items.join(",")
                )
            } else {
                "null".to_string()
            }
        }
        "ilvm.workspaceStatus" => {
            let root_str = st
                .root_canon
                .as_deref()
                .map(|p| p.to_string_lossy().to_string())
                .unwrap_or_default();
            format!(
                "{{\"workspace_enabled\":{},\"root\":\"{}\",\"indexed_source_files\":{},\"indexed_ilvm_files\":{},\"open_documents\":{},\"debounce_ms\":{},\"cold_index_ms\":{:.3},\"last_analysis_ms\":{:.3},\"published_diagnostics\":{},\"debounced_coalesced\":{}}}",
                st.config.workspace_enabled,
                json_esc(&root_str),
                st.index.len(),
                st.ilvm_files.len(),
                st.open_docs.len(),
                st.config.debounce_ms,
                st.cold_index_ms,
                st.last_analysis_ms,
                st.total_published_diagnostics,
                st.debounced_coalesced_count
            )
        }
        _ => "null".to_string(),
    }
}

fn build_publish_diagnostics(doc: &OpenDoc) -> String {
    let mut items = Vec::with_capacity(doc.diagnostics.len());
    for d in &doc.diagnostics {
        items.push(format!(
            "{{\"range\":{{\"start\":{{\"line\":{},\"character\":{}}},\"end\":{{\"line\":{},\"character\":{}}}}},\"severity\":{},\"code\":\"{}\",\"source\":\"ilvm\",\"message\":\"{}\"}}",
            d.line,
            d.col,
            d.line,
            d.col + 1,
            d.severity,
            json_esc(&d.code),
            json_esc(&d.message)
        ));
    }
    format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/publishDiagnostics\",\"params\":{{\"uri\":\"{}\",\"diagnostics\":[{}]}}}}",
        json_esc(&doc.uri),
        items.join(",")
    )
}

// ---------------------------------------------------------------------------
// Workspace File Walker & URI Helpers
// ---------------------------------------------------------------------------

fn collect_lsp_workspace_files(
    dir: &Path,
    src_out: &mut Vec<PathBuf>,
    ilvm_out: &mut Vec<PathBuf>,
) {
    if src_out.len() + ilvm_out.len() >= MAX_COLD_INDEX_FILES {
        return;
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut children: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|de| de.path())).collect();
    children.sort();
    for path in children {
        if src_out.len() + ilvm_out.len() >= MAX_COLD_INDEX_FILES {
            return;
        }
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if path.is_dir() {
            if name.starts_with("build-")
                || matches!(
                    name,
                    "target"
                        | ".git"
                        | ".cache"
                        | "repos"
                        | ".next"
                        | ".nuxt"
                        | ".astro"
                        | ".output"
                        | ".vercel"
                        | "coverage"
                        | "test"
                        | "tests"
                        | "test-utils"
                        | "testing"
                        | "__tests__"
                        | "__pycache__"
                        | ".venv"
                        | "venv"
                        | "benches"
                        | "docs"
                        | "docs_src"
                        | "node_modules"
                        | "dist"
                        | "build"
                        | "vendor"
                        | ".gradle"
                        | "out"
                        | "bin"
                )
            {
                continue;
            }
            collect_lsp_workspace_files(&path, src_out, ilvm_out);
        } else if name.ends_with(".ilvm") {
            ilvm_out.push(path);
        } else if !name.ends_with(".test.ts")
            && !name.ends_with(".spec.ts")
            && !name.ends_with(".d.ts")
            && !name.ends_with(".min.js")
            && !name.ends_with(".min.mjs")
            && !name.ends_with(".bundle.js")
            && !name.ends_with(".bundle.mjs")
            && !name.starts_with("test_")
            && !name.ends_with("_test.py")
            && !name.ends_with("_test.go")
            && !name.ends_with("Test.java")
            && !name.ends_with("Tests.java")
            && !name.ends_with("IT.java")
            && !name.contains("test-util")
            && !name.contains("test_util")
            && name != "testing.rs"
            && name != "conftest.py"
            && detect_language(name).is_some()
        {
            src_out.push(path);
        }
    }
}

fn uri_to_fs_path(uri: &str) -> PathBuf {
    let raw = uri.strip_prefix("file://").unwrap_or(uri);
    let decoded = percent_decode(raw);
    // On Windows `file:///C:/foo` strips to `/C:/foo` -> `C:/foo`
    let cleaned = if decoded.len() >= 3
        && decoded.starts_with('/')
        && decoded.as_bytes()[1].is_ascii_alphabetic()
        && decoded.as_bytes()[2] == b':'
    {
        &decoded[1..]
    } else {
        decoded.as_str()
    };
    PathBuf::from(cleaned)
}

fn percent_decode(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let Ok(hex_str) = std::str::from_utf8(&bytes[i + 1..i + 3])
            && let Ok(val) = u8::from_str_radix(hex_str, 16)
        {
            out.push(val);
            i += 3;
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8(out).unwrap_or_else(|_| s.to_string())
}

fn rel_path_from_roots(
    root_raw: Option<&Path>,
    root_canon: Option<&Path>,
    path: &Path,
) -> String {
    if let Some(rc) = root_canon {
        if let Ok(rel) = path.strip_prefix(rc) {
            return normalize_rel_path(&rel.to_string_lossy());
        }
        if let Ok(pc) = fs::canonicalize(path)
            && let Ok(rel) = pc.strip_prefix(rc)
        {
            return normalize_rel_path(&rel.to_string_lossy());
        }
    }
    if let Some(rr) = root_raw
        && let Ok(rel) = path.strip_prefix(rr)
    {
        return normalize_rel_path(&rel.to_string_lossy());
    }
    normalize_rel_path(&path.to_string_lossy())
}

// ---------------------------------------------------------------------------
// LSP Content-Length Framing & Minimal JSON Helpers
// ---------------------------------------------------------------------------

pub(crate) fn read_lsp_message<R: BufRead>(reader: &mut R) -> io::Result<Option<String>> {
    let mut content_len: Option<usize> = None;
    loop {
        let mut line = String::new();
        let n = reader.read_line(&mut line)?;
        if n == 0 {
            return Ok(None);
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':')
            && k.trim().eq_ignore_ascii_case("Content-Length")
        {
            content_len = v.trim().parse::<usize>().ok();
        }
    }
    let Some(len) = content_len else {
        return Ok(None);
    };
    let mut buf = vec![0u8; len];
    reader.read_exact(&mut buf)?;
    String::from_utf8(buf)
        .map(Some)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
}

pub(crate) fn write_lsp_message<W: Write>(writer: &mut W, body: &str) -> io::Result<()> {
    write!(writer, "Content-Length: {}\r\n\r\n{}", body.len(), body)?;
    writer.flush()
}

fn extract_init_root(msg: &BTreeMap<String, LJson>) -> Option<PathBuf> {
    let LJson::Obj(params) = msg.get("params")? else {
        return None;
    };
    if let Some(LJson::Arr(folders)) = params.get("workspaceFolders")
        && let Some(LJson::Obj(first)) = folders.first()
        && let Some(LJson::Str(uri)) = first.get("uri")
        && !uri.is_empty()
    {
        return Some(uri_to_fs_path(uri));
    }
    if let Some(LJson::Str(uri)) = params.get("rootUri")
        && !uri.is_empty()
    {
        return Some(uri_to_fs_path(uri));
    }
    if let Some(LJson::Str(rp)) = params.get("rootPath")
        && !rp.is_empty()
    {
        return Some(PathBuf::from(rp));
    }
    None
}

fn extract_init_debounce_ms(msg: &BTreeMap<String, LJson>) -> Option<u64> {
    let LJson::Obj(params) = msg.get("params")? else {
        return None;
    };
    let LJson::Obj(opts) = params.get("initializationOptions")? else {
        return None;
    };
    match opts.get("debounceMs")? {
        LJson::Num(n) if *n >= 0 => Some(*n as u64),
        _ => None,
    }
}

fn extract_init_workspace_enabled(msg: &BTreeMap<String, LJson>) -> Option<bool> {
    let LJson::Obj(params) = msg.get("params")? else {
        return None;
    };
    let LJson::Obj(opts) = params.get("initializationOptions")? else {
        return None;
    };
    match opts.get("workspaceEnabled")? {
        LJson::Bool(b) => Some(*b),
        _ => None,
    }
}

fn extract_command_first_arg(msg: &BTreeMap<String, LJson>) -> Option<String> {
    let LJson::Obj(params) = msg.get("params")? else {
        return None;
    };
    let LJson::Arr(args) = params.get("arguments")? else {
        return None;
    };
    match args.first()? {
        LJson::Str(s) => Some(s.clone()),
        _ => None,
    }
}

fn extract_text_doc_uri(msg: &BTreeMap<String, LJson>) -> Option<String> {
    let LJson::Obj(params) = msg.get("params")? else {
        return None;
    };
    let LJson::Obj(td) = params.get("textDocument")? else {
        return None;
    };
    match td.get("uri")? {
        LJson::Str(s) => Some(s.clone()),
        _ => None,
    }
}

fn extract_did_open(msg: &BTreeMap<String, LJson>) -> Option<(String, String)> {
    let LJson::Obj(params) = msg.get("params")? else {
        return None;
    };
    let LJson::Obj(td) = params.get("textDocument")? else {
        return None;
    };
    let LJson::Str(uri) = td.get("uri")? else {
        return None;
    };
    let LJson::Str(text) = td.get("text")? else {
        return None;
    };
    Some((uri.clone(), text.clone()))
}

fn extract_did_change(msg: &BTreeMap<String, LJson>) -> Option<(String, String)> {
    let uri = extract_text_doc_uri(msg)?;
    let LJson::Obj(params) = msg.get("params")? else {
        return None;
    };
    let LJson::Arr(changes) = params.get("contentChanges")? else {
        return None;
    };
    let LJson::Obj(last) = changes.last()? else {
        return None;
    };
    let LJson::Str(text) = last.get("text")? else {
        return None;
    };
    Some((uri, text.clone()))
}

fn extract_did_save(msg: &BTreeMap<String, LJson>) -> Option<(String, Option<String>)> {
    let uri = extract_text_doc_uri(msg)?;
    let LJson::Obj(params) = msg.get("params")? else {
        return Some((uri, None));
    };
    let text = match params.get("text") {
        Some(LJson::Str(s)) => Some(s.clone()),
        _ => None,
    };
    Some((uri, text))
}

#[derive(Debug, Clone)]
enum LJson {
    Null,
    Bool(bool),
    Num(i64),
    Str(String),
    Arr(Vec<LJson>),
    Obj(BTreeMap<String, LJson>),
}

fn format_ljson(v: &LJson) -> String {
    match v {
        LJson::Null => "null".to_string(),
        LJson::Bool(b) => b.to_string(),
        LJson::Num(n) => n.to_string(),
        LJson::Str(s) => format!("\"{}\"", json_esc(s)),
        LJson::Arr(a) => format!(
            "[{}]",
            a.iter().map(format_ljson).collect::<Vec<_>>().join(",")
        ),
        LJson::Obj(m) => {
            let items: Vec<String> = m
                .iter()
                .map(|(k, val)| format!("\"{}\":{}", json_esc(k), format_ljson(val)))
                .collect();
            format!("{{{}}}", items.join(","))
        }
    }
}

fn parse_ljson(src: &str) -> Result<LJson, String> {
    let mut p = LParser {
        b: src.as_bytes(),
        i: 0,
    };
    p.val()
}

struct LParser<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> LParser<'a> {
    fn ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\t' | b'\r' | b'\n') {
            self.i += 1;
        }
    }
    fn peek(&mut self) -> Option<u8> {
        self.ws();
        self.b.get(self.i).copied()
    }
    fn val(&mut self) -> Result<LJson, String> {
        match self.peek() {
            Some(b'{') => self.obj(),
            Some(b'[') => self.arr(),
            Some(b'"') => self.str().map(LJson::Str),
            Some(b't') if self.b[self.i..].starts_with(b"true") => {
                self.i += 4;
                Ok(LJson::Bool(true))
            }
            Some(b'f') if self.b[self.i..].starts_with(b"false") => {
                self.i += 5;
                Ok(LJson::Bool(false))
            }
            Some(b'n') if self.b[self.i..].starts_with(b"null") => {
                self.i += 4;
                Ok(LJson::Null)
            }
            Some(c) if c == b'-' || c.is_ascii_digit() => {
                let st = self.i;
                if c == b'-' {
                    self.i += 1;
                }
                while self.i < self.b.len() && self.b[self.i].is_ascii_digit() {
                    self.i += 1;
                }
                let s = std::str::from_utf8(&self.b[st..self.i]).map_err(|e| e.to_string())?;
                s.parse::<i64>()
                    .map(LJson::Num)
                    .map_err(|e| e.to_string())
            }
            other => Err(format!("unexpected json token {other:?}")),
        }
    }
    fn str(&mut self) -> Result<String, String> {
        self.ws();
        if self.b.get(self.i) != Some(&b'"') {
            return Err("expected '\"'".to_string());
        }
        self.i += 1;
        let mut out = String::new();
        while self.i < self.b.len() {
            let c = self.b[self.i];
            self.i += 1;
            if c == b'"' {
                return Ok(out);
            }
            if c == b'\\' && self.i < self.b.len() {
                let e = self.b[self.i];
                self.i += 1;
                match e {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' if self.i + 4 <= self.b.len() => {
                        let hex = std::str::from_utf8(&self.b[self.i..self.i + 4])
                            .map_err(|err| err.to_string())?;
                        self.i += 4;
                        if let Ok(code) = u32::from_str_radix(hex, 16)
                            && let Some(ch) = char::from_u32(code)
                        {
                            out.push(ch);
                        }
                    }
                    other => out.push(other as char),
                }
            } else {
                let start = self.i - 1;
                let width = if c & 0x80 == 0 {
                    1
                } else if c & 0xE0 == 0xC0 {
                    2
                } else if c & 0xF0 == 0xE0 {
                    3
                } else {
                    4
                };
                if start + width > self.b.len() {
                    return Err("truncated utf8".to_string());
                }
                let s = std::str::from_utf8(&self.b[start..start + width])
                    .map_err(|err| err.to_string())?;
                self.i = start + width;
                out.push_str(s);
            }
        }
        Err("unterminated string".to_string())
    }
    fn arr(&mut self) -> Result<LJson, String> {
        self.i += 1;
        let mut out = Vec::new();
        if self.peek() == Some(b']') {
            self.i += 1;
            return Ok(LJson::Arr(out));
        }
        loop {
            out.push(self.val()?);
            match self.peek() {
                Some(b',') => self.i += 1,
                Some(b']') => {
                    self.i += 1;
                    return Ok(LJson::Arr(out));
                }
                _ => return Err("expected ',' or ']'".to_string()),
            }
        }
    }
    fn obj(&mut self) -> Result<LJson, String> {
        self.i += 1;
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.i += 1;
            return Ok(LJson::Obj(map));
        }
        loop {
            let k = self.str()?;
            self.ws();
            if self.b.get(self.i) != Some(&b':') {
                return Err("expected ':'".to_string());
            }
            self.i += 1;
            let v = self.val()?;
            map.insert(k, v);
            match self.peek() {
                Some(b',') => self.i += 1,
                Some(b'}') => {
                    self.i += 1;
                    return Ok(LJson::Obj(map));
                }
                _ => return Err("expected ',' or '}'".to_string()),
            }
        }
    }
}
