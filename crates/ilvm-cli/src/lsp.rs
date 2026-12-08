//! Zero-Dependency Stdio Language Server Protocol (`ilvm lsp`, `INV-ILVM-43`).
//!
//! Provides a real-time IDE / AI Agent feedback loop over standard LSP JSON-RPC 2.0
//! (`Content-Length` framing on stdin/stdout) with zero external crates:
//! - Live `textDocument/publishDiagnostics` on `didOpen` / `didChange` / `didSave` for both
//!   `.ilvm` specs (parse, validate, Fail-Closed `Ambiguous`, `secret<T>`, BFS safety & Tarjan
//!   SCC liveness counterexamples) and 5-language source code (`.rs`/`.ts`/`.py`/`.go`/`.java`
//!   AST+CFG radar & extracted BFS semantic lints);
//! - `textDocument/hover` showing live state-space metrics, invariants & ghost-state ratio;
//! - `textDocument/codeAction` offering quick-fixes (`Ambiguous` arm, `@ilvm-invariant` hints);
//! - `workspace/executeCommand` (`ilvm.mermaidGraph`) returning live Mermaid state diagrams
//!   with red counterexample highlighting.

use std::collections::BTreeMap;
use std::fmt::Write as FmtWrite;
use std::io::{self, BufRead, BufReader, Write};
use std::process::ExitCode;

use ilvm_core::checker::{CheckConfig, check_module};
use ilvm_core::emit::mermaid::emit_mermaid;
use ilvm_core::graph_lint::{GraphLintConfig, analyze_state_graph};
use ilvm_core::parser::parse_module;
use ilvm_core::validate::validate_module;
use ilvm_core::compile_source;
use ilvm_scan::extract::extract_all_stateful_fsms_with_options;
use ilvm_scan::model::ScanOptions;
use ilvm_scan::scan_sources_with_options;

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

/// Run the stdio LSP server until `exit` notification or EOF.
pub(crate) fn cmd_lsp() -> ExitCode {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = stdout.lock();
    match run_lsp_session(&mut reader, &mut writer) {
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
struct OpenDoc {
    uri: String,
    text: String,
    diagnostics: Vec<LspDiagnostic>,
    hover_markdown: String,
    mermaid: Option<String>,
    suggested_invariant: Option<String>,
}

/// Core testable LSP message loop operating over arbitrary `BufRead` / `Write` streams.
pub(crate) fn run_lsp_session<R: BufRead, W: Write>(
    reader: &mut R,
    writer: &mut W,
) -> io::Result<()> {
    let mut docs: BTreeMap<String, OpenDoc> = BTreeMap::new();
    let mut shutdown_requested = false;

    while let Some(payload) = read_lsp_message(reader)? {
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

        match method {
            "initialize" => {
                if let Some(id) = id_raw {
                    let resp = format!(
                        "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":{{\"capabilities\":{{\"textDocumentSync\":1,\"hoverProvider\":true,\"codeActionProvider\":true,\"executeCommandProvider\":{{\"commands\":[\"ilvm.mermaidGraph\"]}}}},\"serverInfo\":{{\"name\":\"ilvm-lsp\",\"version\":\"{}\"}}}}}}",
                        env!("CARGO_PKG_VERSION")
                    );
                    write_lsp_message(writer, &resp)?;
                }
            }
            "initialized" => {}
            "shutdown" => {
                shutdown_requested = true;
                if let Some(id) = id_raw {
                    let resp = format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":null}}");
                    write_lsp_message(writer, &resp)?;
                }
            }
            "exit" => {
                let _ = shutdown_requested;
                break;
            }
            "textDocument/didOpen" => {
                if let Some((uri, text)) = extract_did_open(&msg) {
                    let doc = analyze_document(&uri, &text);
                    let notif = build_publish_diagnostics(&doc);
                    docs.insert(uri, doc);
                    write_lsp_message(writer, &notif)?;
                }
            }
            "textDocument/didChange" => {
                if let Some((uri, text)) = extract_did_change(&msg) {
                    let doc = analyze_document(&uri, &text);
                    let notif = build_publish_diagnostics(&doc);
                    docs.insert(uri, doc);
                    write_lsp_message(writer, &notif)?;
                }
            }
            "textDocument/didSave" => {
                if let Some((uri, text_opt)) = extract_did_save(&msg) {
                    let text = text_opt.or_else(|| docs.get(&uri).map(|d| d.text.clone()));
                    if let Some(t) = text {
                        let doc = analyze_document(&uri, &t);
                        let notif = build_publish_diagnostics(&doc);
                        docs.insert(uri, doc);
                        write_lsp_message(writer, &notif)?;
                    }
                }
            }
            "textDocument/didClose" => {
                if let Some(uri) = extract_text_doc_uri(&msg) {
                    docs.remove(&uri);
                    let clear = format!(
                        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/publishDiagnostics\",\"params\":{{\"uri\":\"{}\",\"diagnostics\":[]}}}}",
                        json_esc(&uri)
                    );
                    write_lsp_message(writer, &clear)?;
                }
            }
            "textDocument/hover" => {
                if let Some(id) = id_raw {
                    let resp = if let Some(uri) = extract_text_doc_uri(&msg)
                        && let Some(doc) = docs.get(&uri)
                    {
                        format!(
                            "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":{{\"contents\":{{\"kind\":\"markdown\",\"value\":\"{}\"}}}}}}",
                            json_esc(&doc.hover_markdown)
                        )
                    } else {
                        format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":null}}")
                    };
                    write_lsp_message(writer, &resp)?;
                }
            }
            "textDocument/codeAction" => {
                if let Some(id) = id_raw {
                    let mut actions = Vec::new();
                    if let Some(uri) = extract_text_doc_uri(&msg)
                        && let Some(doc) = docs.get(&uri)
                    {
                        for d in &doc.diagnostics {
                            if d.code == "E_MISSING_AMBIGUOUS_HANDLER" {
                                actions.push(format!(
                                    "{{\"title\":\"Add Fail-Closed Ambiguous arm\",\"kind\":\"quickfix\",\"edit\":{{\"changes\":{{\"{}\":[{{\"range\":{{\"start\":{{\"line\":{},\"character\":0}},\"end\":{{\"line\":{},\"character\":0}}}},\"newText\":\"    Ambiguous => {{ return Err(\\\"ambiguous\\\"); }}\\n\"}}]}}}}}}",
                                    json_esc(&uri),
                                    d.line,
                                    d.line
                                ));
                            }
                        }
                        if let Some(ref inv) = doc.suggested_invariant {
                            actions.push(format!(
                                "{{\"title\":\"Insert @ilvm-invariant: {}\",\"kind\":\"quickfix\",\"edit\":{{\"changes\":{{\"{}\":[{{\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":0,\"character\":0}}}},\"newText\":\"// @ilvm-invariant: {}\\n\"}}]}}}}}}",
                                json_esc(inv),
                                json_esc(&uri),
                                json_esc(inv)
                            ));
                        }
                    }
                    let resp = format!(
                        "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":[{}]}}",
                        actions.join(",")
                    );
                    write_lsp_message(writer, &resp)?;
                }
            }
            "workspace/executeCommand" => {
                if let Some(id) = id_raw {
                    let result_json = handle_execute_command(&msg, &docs);
                    let resp =
                        format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":{result_json}}}");
                    write_lsp_message(writer, &resp)?;
                }
            }
            _ => {
                if let Some(id) = id_raw {
                    let resp = format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":null}}");
                    write_lsp_message(writer, &resp)?;
                }
            }
        }
    }

    Ok(())
}

fn handle_execute_command(
    msg: &BTreeMap<String, LJson>,
    docs: &BTreeMap<String, OpenDoc>,
) -> String {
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
    if cmd != "ilvm.mermaidGraph" {
        return "null".to_string();
    }
    let uri = params
        .get("arguments")
        .and_then(|v| match v {
            LJson::Arr(a) => a.first().and_then(|x| match x {
                LJson::Str(s) => Some(s.as_str()),
                _ => None,
            }),
            _ => None,
        })
        .unwrap_or("");
    if let Some(doc) = docs.get(uri) {
        let mmd = doc.mermaid.as_deref().unwrap_or("");
        format!(
            "{{\"uri\":\"{}\",\"mermaid\":\"{}\",\"diagnostic_count\":{}}}",
            json_esc(uri),
            json_esc(mmd),
            doc.diagnostics.len()
        )
    } else {
        "null".to_string()
    }
}

fn analyze_document(uri: &str, text: &str) -> OpenDoc {
    let path_str = uri.strip_prefix("file://").unwrap_or(uri);
    if path_str.ends_with(".ilvm") {
        return analyze_ilvm_document(uri, text);
    }
    analyze_source_document(uri, path_str, text)
}

fn analyze_ilvm_document(uri: &str, text: &str) -> OpenDoc {
    let mut diagnostics = Vec::new();
    let mut hover = String::new();
    let mut mermaid = None;

    let ast = match parse_module(text) {
        Ok(m) => m,
        Err(d) => {
            diagnostics.push(LspDiagnostic {
                line: d.span.map(|s| s.line.saturating_sub(1)).unwrap_or(0),
                col: d.span.map(|s| s.col.saturating_sub(1)).unwrap_or(0),
                severity: 1,
                code: d.code.clone(),
                message: d.message.clone(),
            });
            let _ = write!(hover, "**ILVM Parse Error** (`{}`): {}", d.code, d.message);
            return OpenDoc {
                uri: uri.to_string(),
                text: text.to_string(),
                diagnostics,
                hover_markdown: hover,
                mermaid,
                suggested_invariant: None,
            };
        }
    };

    if let Err(diags) = validate_module(&ast) {
        for d in diags {
            diagnostics.push(LspDiagnostic {
                line: d.span.map(|s| s.line.saturating_sub(1)).unwrap_or(0),
                col: d.span.map(|s| s.col.saturating_sub(1)).unwrap_or(0),
                severity: 1,
                code: d.code.clone(),
                message: d.message.clone(),
            });
        }
        let _ = write!(
            hover,
            "**ILVM Static Validation Failed**: {} error(s)",
            diagnostics.len()
        );
        return OpenDoc {
            uri: uri.to_string(),
            text: text.to_string(),
            diagnostics,
            hover_markdown: hover,
            mermaid,
            suggested_invariant: None,
        };
    }

    match compile_source(text) {
        Ok(ir) => {
            let cfg = CheckConfig {
                max_states: 10_000,
                ..CheckConfig::default()
            };
            match check_module(&ir, &cfg) {
                Ok(report) => {
                    mermaid = Some(emit_mermaid(&ir, report.violation.as_ref()));
                    if let Some(ref cex) = report.violation {
                        let line = ir
                            .invariants
                            .iter()
                            .find(|i| i.id == cex.invariant_id)
                            .map(|i| i.span.line.saturating_sub(1))
                            .unwrap_or(0);
                        let steps: Vec<String> = cex
                            .trace
                            .iter()
                            .map(|s| s.event.clone())
                            .collect();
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
                                "Bounded BFS clipped transitions at max_u64_bound={}; verify unboundedly with `--emit-lean` or `--emit smt`.",
                                cfg.max_u64_bound
                            ),
                        });
                    }
                    let status = if report.is_ok() { "OK" } else { "FAIL" };
                    let _ = write!(
                        hover,
                        "**ILVM Module `{}` v{}** — `{status}`\n\n- Fields: {} | Invariants: {} | Liveness: {}\n- Reachable States: {} | Edges: {}",
                        ir.name,
                        ir.version,
                        ir.fields.len(),
                        ir.invariants.len(),
                        ir.liveness.len(),
                        report.states_explored,
                        report.edges_explored
                    );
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
        }
    }

    OpenDoc {
        uri: uri.to_string(),
        text: text.to_string(),
        diagnostics,
        hover_markdown: hover,
        mermaid,
        suggested_invariant: None,
    }
}

fn analyze_source_document(uri: &str, path_str: &str, text: &str) -> OpenDoc {
    let mut diagnostics = Vec::new();
    let mut hover = String::new();
    let mut mermaid = None;
    let mut suggested_invariant = None;

    let files = [(path_str, text)];
    let scan_opts = ScanOptions::default();

    // 1. Fast Tier-1 AST + CFG radar
    let scan_rep = scan_sources_with_options(files.iter().copied(), scan_opts);
    for finding in &scan_rep.findings {
        diagnostics.push(LspDiagnostic {
            line: finding.line.saturating_sub(1),
            col: 0,
            severity: 2,
            code: finding.kind.as_str().to_string(),
            message: format!("[{}] {}", finding.type_name, finding.summary),
        });
    }

    // 2. Tier-2 Code-First `.ilvm` extraction + native BFS semantic lint
    let fsms = extract_all_stateful_fsms_with_options(files.iter().copied(), scan_opts);
    let lint_cfg = GraphLintConfig::default();
    let mut summary_lines = Vec::new();
    for fsm in &fsms {
        if let Ok(ir) = compile_source(&fsm.ilvm_source)
            && let Ok(analysis) = analyze_state_graph(&ir, &lint_cfg)
        {
            if mermaid.is_none() {
                mermaid = Some(emit_mermaid(&ir, None));
            }
            if suggested_invariant.is_none()
                && let Some((lhs, rhs)) = analysis.implied_invariants.first()
            {
                suggested_invariant = Some(format!("{lhs} => {rhs}"));
            }
            summary_lines.push(format!(
                "- `{}`: {} reachable / {} Cartesian ({:.1}% ghost), {} violation(s)",
                fsm.type_name,
                analysis.reachable_idle_states,
                analysis.cartesian_states,
                analysis.ghost_state_ratio * 100.0,
                analysis.violations.len()
            ));
            for v in &analysis.violations {
                let sev = if v.confidence == ilvm_core::graph_lint::TraceConfidence::Exact {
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

    if summary_lines.is_empty() {
        let _ = write!(
            hover,
            "**ILVM Live Analysis**: {} AST/CFG finding(s), 0 stateful FSMs extracted.",
            scan_rep.findings.len()
        );
    } else {
        let _ = write!(
            hover,
            "**ILVM Live Code-First Verification**\n\n{}",
            summary_lines.join("\n")
        );
    }

    OpenDoc {
        uri: uri.to_string(),
        text: text.to_string(),
        diagnostics,
        hover_markdown: hover,
        mermaid,
        suggested_invariant,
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
