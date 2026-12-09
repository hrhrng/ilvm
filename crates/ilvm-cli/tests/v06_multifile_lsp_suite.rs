//! Multi-File 5-Language Project-Wide Stdio LSP Integration Suite (Issue #9):
//! 1. Cross-file workspace resolution (`OFF --single-file` vs `ON` workspace.rs) across
//!    all 5 languages (Rust split-file impls, TypeScript `extends`/`super.close()`,
//!    Python relative import subclass, Go split-file package receivers, Java cross-file
//!    inheritance) + compiled `spec/ledger.ilvm` Liskov-Wing behavioral subtyping.
//! 2. Real CodeAction `WorkspaceEdit` extraction, literal buffer application, and
//!    re-check verification for:
//!    - `.ilvm` `E_MISSING_AMBIGUOUS_HANDLER` quickfix (single-line & multi-line);
//!    - Mined `@ilvm-invariant` insertion (Rust `//` and Python `#`);
//!    - `ADT_MUTEX_ENUM` / `ADT_BUNDLE` refactor preview CodeAction + `ilvm.previewAdtRefactor`.
//! 3. Background debounced `didChange` burst coalescing + `ilvm.workspaceStatus`.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::thread;
use std::time::Duration;

fn ilvm_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ilvm")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ilvm_v06_lsp_{}_{}", tag, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn path_to_uri(p: &Path) -> String {
    let s = p.to_string_lossy().replace('\\', "/");
    if s.starts_with('/') {
        format!("file://{s}")
    } else {
        format!("file:///{s}")
    }
}

fn json_esc(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

fn send_lsp(stdin: &mut impl Write, body: &str) {
    write!(stdin, "Content-Length: {}\r\n\r\n{}", body.len(), body).expect("write lsp");
    stdin.flush().expect("flush lsp");
}

fn recv_lsp(reader: &mut impl BufRead) -> String {
    let mut len: Option<usize> = None;
    loop {
        let mut line = String::new();
        let n = reader.read_line(&mut line).expect("read header");
        assert!(n > 0, "unexpected EOF from ilvm lsp");
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':')
            && k.trim().eq_ignore_ascii_case("Content-Length")
        {
            len = Some(v.trim().parse().expect("parse Content-Length"));
        }
    }
    let content_len = len.expect("missing Content-Length header");
    let mut buf = vec![0u8; content_len];
    reader.read_exact(&mut buf).expect("read body");
    String::from_utf8(buf).expect("utf8 body")
}

struct LspHarness {
    child: Child,
    stdin: ChildStdin,
    reader: BufReader<ChildStdout>,
    next_id: i64,
}

impl LspHarness {
    fn spawn(extra_args: &[&str]) -> Self {
        let mut cmd = Command::new(ilvm_bin());
        cmd.arg("lsp")
            .args(extra_args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = cmd.spawn().expect("spawn ilvm lsp");
        let stdin = child.stdin.take().unwrap();
        let reader = BufReader::new(child.stdout.take().unwrap());
        Self {
            child,
            stdin,
            reader,
            next_id: 1,
        }
    }

    fn req(&mut self, method: &str, params_json: &str) -> (i64, String) {
        let id = self.next_id;
        self.next_id += 1;
        send_lsp(
            &mut self.stdin,
            &format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"{method}\",\"params\":{params_json}}}"),
        );
        // Drain any interleaved notifications until we get the response matching `id`
        let id_pat = format!("\"id\":{id}");
        loop {
            let msg = recv_lsp(&mut self.reader);
            if msg.contains(&id_pat) {
                return (id, msg);
            }
        }
    }

    fn notify(&mut self, method: &str, params_json: &str) {
        send_lsp(
            &mut self.stdin,
            &format!("{{\"jsonrpc\":\"2.0\",\"method\":\"{method}\",\"params\":{params_json}}}"),
        );
    }

    fn initialize(&mut self, root: &Path) -> String {
        let root_uri = path_to_uri(root);
        let (_, resp) = self.req(
            "initialize",
            &format!(
                "{{\"processId\":null,\"rootUri\":\"{}\",\"capabilities\":{{}}}}",
                json_esc(&root_uri)
            ),
        );
        self.notify("initialized", "{}");
        resp
    }

    fn did_open(&mut self, file: &Path, lang: &str, text: &str) -> String {
        let uri = path_to_uri(file);
        self.notify(
            "textDocument/didOpen",
            &format!(
                "{{\"textDocument\":{{\"uri\":\"{}\",\"languageId\":\"{}\",\"version\":1,\"text\":\"{}\"}}}}",
                json_esc(&uri),
                lang,
                json_esc(text)
            ),
        );
        recv_lsp(&mut self.reader)
    }

    fn did_change(&mut self, file: &Path, version: i64, text: &str) {
        let uri = path_to_uri(file);
        self.notify(
            "textDocument/didChange",
            &format!(
                "{{\"textDocument\":{{\"uri\":\"{}\",\"version\":{version}}},\"contentChanges\":[{{\"text\":\"{}\"}}]}}",
                json_esc(&uri),
                json_esc(text)
            ),
        );
    }

    fn did_save(&mut self, file: &Path, text: &str) -> String {
        let uri = path_to_uri(file);
        self.notify(
            "textDocument/didSave",
            &format!(
                "{{\"textDocument\":{{\"uri\":\"{}\"}},\"text\":\"{}\"}}",
                json_esc(&uri),
                json_esc(text)
            ),
        );
        recv_lsp(&mut self.reader)
    }

    fn hover(&mut self, file: &Path) -> String {
        let uri = path_to_uri(file);
        let (_, resp) = self.req(
            "textDocument/hover",
            &format!(
                "{{\"textDocument\":{{\"uri\":\"{}\"}},\"position\":{{\"line\":0,\"character\":0}}}}",
                json_esc(&uri)
            ),
        );
        resp
    }

    fn code_action(&mut self, file: &Path) -> String {
        let uri = path_to_uri(file);
        let (_, resp) = self.req(
            "textDocument/codeAction",
            &format!(
                "{{\"textDocument\":{{\"uri\":\"{}\"}},\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":50,\"character\":0}}}},\"context\":{{\"diagnostics\":[]}}}}",
                json_esc(&uri)
            ),
        );
        resp
    }

    fn exec_cmd(&mut self, command: &str, args_json: &str) -> String {
        let (_, resp) = self.req(
            "workspace/executeCommand",
            &format!("{{\"command\":\"{command}\",\"arguments\":{args_json}}}"),
        );
        resp
    }

    fn shutdown_and_exit(mut self) {
        let _ = self.req("shutdown", "null");
        self.notify("exit", "null");
        drop(self.stdin);
        let st = self.child.wait().expect("wait lsp exit");
        assert!(st.success(), "ilvm lsp must exit 0 cleanly");
    }
}

/// Extract the first `TextEdit` `(start_line, start_char, end_line, end_char, new_text)`
/// inside a CodeAction whose `title` contains `title_substr` and apply it verbatim to `text`.
fn apply_code_action_edit(text: &str, ca_resp: &str, title_substr: &str) -> String {
    let title_pos = ca_resp
        .find(title_substr)
        .unwrap_or_else(|| panic!("missing CodeAction '{title_substr}' in:\n{ca_resp}"));
    let tail = &ca_resp[title_pos..];

    let start_line = parse_json_int_after(tail, "\"start\":{\"line\":");
    let start_char = parse_json_int_after(tail, "\"character\":");
    let end_pos = tail.find("\"end\":{").expect("end range");
    let end_tail = &tail[end_pos..];
    let end_line = parse_json_int_after(end_tail, "\"line\":");
    let end_char = parse_json_int_after(end_tail, "\"character\":");
    let new_text = parse_json_str_after(tail, "\"newText\":\"");

    let start_off = line_col_to_byte_offset(text, start_line, start_char);
    let end_off = line_col_to_byte_offset(text, end_line, end_char);
    let mut out = String::with_capacity(text.len() + new_text.len());
    out.push_str(&text[..start_off]);
    out.push_str(&new_text);
    out.push_str(&text[end_off..]);
    out
}

fn parse_json_int_after(hay: &str, needle: &str) -> usize {
    let idx = hay.find(needle).unwrap_or_else(|| panic!("missing '{needle}' in {hay}"));
    let rest = &hay[idx + needle.len()..];
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse().expect("parse int")
}

fn parse_json_str_after(hay: &str, needle: &str) -> String {
    let idx = hay.find(needle).unwrap_or_else(|| panic!("missing '{needle}' in {hay}"));
    let bytes = &hay.as_bytes()[idx + needle.len()..];
    let mut out = String::new();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        i += 1;
        if b == b'"' {
            break;
        }
        if b == b'\\' && i < bytes.len() {
            let e = bytes[i];
            i += 1;
            match e {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                b'n' => out.push('\n'),
                b'r' => out.push('\r'),
                b't' => out.push('\t'),
                other => out.push(other as char),
            }
        } else {
            out.push(b as char);
        }
    }
    out
}

fn line_col_to_byte_offset(text: &str, target_line: usize, target_col: usize) -> usize {
    let mut line = 0usize;
    let mut col = 0usize;
    for (idx, ch) in text.char_indices() {
        if line == target_line && col == target_col {
            return idx;
        }
        if ch == '\n' {
            if line == target_line {
                return idx;
            }
            line += 1;
            col = 0;
        } else {
            col += 1;
        }
    }
    text.len()
}

#[test]
fn test_v06_lsp_multifile_5lang_workspace_resolution_off_vs_on() {
    let root = temp_dir("multifile_5lang");

    // --- 1. Rust split-file struct + impls + trait bound to compiled ledger ---
    let rs_dir = root.join("src/conn");
    fs::create_dir_all(&rs_dir).unwrap();
    let rs_state = rs_dir.join("state.rs");
    let rs_ops = rs_dir.join("ops.rs");
    let rs_close = rs_dir.join("close.rs");

    let rs_state_src = r#"pub trait CleanCloseContract {}
pub struct Handle(u32);

pub struct SplitConn {
    pub closed: bool,
    pub active: bool,
    pub handle: Option<Handle>,
}

impl CleanCloseContract for SplitConn {}
"#;
    let rs_ops_src = r#"use super::state::{Handle, SplitConn};

impl SplitConn {
    pub fn open(&mut self) -> Result<(), &'static str> {
        if self.closed {
            return Err("closed");
        }
        self.active = true;
        self.handle = Some(Handle(1));
        self.handshake()?;
        Ok(())
    }

    fn handshake(&self) -> Result<(), &'static str> {
        Ok(())
    }
}
"#;
    let rs_close_src = r#"use super::state::SplitConn;

impl SplitConn {
    pub fn close(&mut self) {
        self.closed = true;
        self.active = false;
        // BUG: forgets to clear self.handle!
    }
}
"#;
    fs::write(&rs_state, rs_state_src).unwrap();
    fs::write(&rs_ops, rs_ops_src).unwrap();
    fs::write(&rs_close, rs_close_src).unwrap();

    // --- 2. Compiled Ledger + Liskov-Wing Contract bound to CleanCloseContract ---
    let spec_dir = root.join("spec");
    fs::create_dir_all(&spec_dir).unwrap();
    let contract_file = spec_dir.join("clean_close.ilvm");
    let ledger_file = spec_dir.join("ledger.ilvm");
    fs::write(
        &contract_file,
        r#"module clean_close_contract version 1
state CleanCloseContract {
    closed: bool = false,
    has_handle: bool = false
}
invariant INV_CONTRACT_CLEAN "Closed connection must not leak handle" {
    closed => !has_handle
}
flow close() {
    closed = true;
    has_handle = false;
    return Ok();
}
"#,
    )
    .unwrap();
    let ledger_src = r#"ledger workspace_demo version 1

obligation INV-DEMO-1 {
    category: Subtyping,
    description: "Every CleanCloseContract implementation must clear handle on close",
    contract: "spec/clean_close.ilvm",
    bind: implements CleanCloseContract,
    mode: subtyping,
    anti_vacuity: "test_v06_lsp_multifile_5lang_workspace_resolution_off_vs_on",
}
"#;
    fs::write(&ledger_file, ledger_src).unwrap();

    // --- 3. TypeScript cross-file inheritance (`super.close()`) ---
    let ts_dir = root.join("ts");
    fs::create_dir_all(&ts_dir).unwrap();
    let ts_base = ts_dir.join("base.ts");
    let ts_sub = ts_dir.join("sub.ts");
    let ts_base_src = r#"export class BaseTransport {
    protected timer: ReturnType<typeof setInterval> | null = null;
    public close(): void {
        if (this.timer) {
            clearInterval(this.timer);
            this.timer = null;
        }
    }
}
"#;
    let ts_sub_src = r#"import { BaseTransport } from "./base";

export class SubTransport extends BaseTransport {
    private open = false;
    private pending = new Map<string, number>();

    public start(k: string): void {
        if (this.open) return;
        this.open = true;
        this.timer = setInterval(() => {}, 1000);
        this.pending.set(k, 1);
    }

    public close(): void {
        this.open = false;
        this.pending.clear();
        super.close();
    }
}
"#;
    fs::write(&ts_base, ts_base_src).unwrap();
    fs::write(&ts_sub, ts_sub_src).unwrap();

    // --- 4. Python cross-file relative import inheritance ---
    let py_dir = root.join("py");
    fs::create_dir_all(&py_dir).unwrap();
    let py_base = py_dir.join("base.py");
    let py_sub = py_dir.join("sub.py");
    fs::write(
        &py_base,
        r#"class BaseClient:
    def __init__(self):
        self._task = None

    def close(self):
        if self._task is not None:
            self._task.cancel()
            self._task = None
"#,
    )
    .unwrap();
    let py_sub_src = r#"from .base import BaseClient

class SubClient(BaseClient):
    def __init__(self):
        super().__init__()
        self._active = False
        self._pending = {}

    def start(self, k):
        if self._active:
            return
        self._active = True
        self._task = object()
        self._pending[k] = 1

    def close(self):
        self._active = False
        self._pending.clear()
        super().close()
"#;
    fs::write(&py_sub, py_sub_src).unwrap();

    // --- 5. Go split-file package receivers ---
    let go_dir = root.join("go_pkg");
    fs::create_dir_all(&go_dir).unwrap();
    let go_state = go_dir.join("state.go");
    let go_ops = go_dir.join("ops.go");
    let go_close = go_dir.join("close.go");
    let go_state_src = r#"package conn

import "time"

type GoConn struct {
    closed  bool
    active  bool
    timer   *time.Timer
    pending map[string]int
}
"#;
    fs::write(&go_state, go_state_src).unwrap();
    fs::write(
        &go_ops,
        r#"package conn

import "time"

func (c *GoConn) Open(k string) error {
    if c.closed {
        return nil
    }
    c.active = true
    c.timer = time.NewTimer(1)
    c.pending[k] = 1
    if err := dial(); err != nil {
        return err
    }
    return nil
}

func dial() error { return nil }
"#,
    )
    .unwrap();
    fs::write(
        &go_close,
        r#"package conn

func (c *GoConn) Close() error {
    c.closed = true
    c.active = false
    clear(c.pending)
    return nil
}
"#,
    )
    .unwrap();

    // --- 6. Java cross-file superclass inheritance ---
    let java_dir = root.join("java/com/demo");
    fs::create_dir_all(&java_dir).unwrap();
    let java_base = java_dir.join("BasePeer.java");
    let java_sub = java_dir.join("SubPeer.java");
    fs::write(
        &java_base,
        r#"package com.demo;

import java.util.Timer;

public class BasePeer {
    protected Timer heartbeat;
    public void close() {
        if (this.heartbeat != null) {
            this.heartbeat.cancel();
            this.heartbeat = null;
        }
    }
}
"#,
    )
    .unwrap();
    let java_sub_src = r#"package com.demo;

import java.util.HashMap;
import java.util.Map;
import java.util.Timer;

public class SubPeer extends BasePeer {
    private boolean open = false;
    private final Map<String, Object> inflight = new HashMap<>();

    public void start(String k) {
        if (open) return;
        open = true;
        heartbeat = new Timer();
        inflight.put(k, new Object());
    }

    public void close() {
        open = false;
        inflight.clear();
        super.close();
    }
}
"#;
    fs::write(&java_sub, java_sub_src).unwrap();

    // === A. OFF Baseline (`--single-file`): misses cross-file SplitConn, GoConn, and ledger contract ===
    let mut lsp_off = LspHarness::spawn(&["--single-file", "--debounce-ms", "0"]);
    lsp_off.initialize(&root);
    let off_rs_diag = lsp_off.did_open(&rs_state, "rust", rs_state_src);
    assert!(
        !off_rs_diag.contains("IMPLICIT_FSM")
            && !off_rs_diag.contains("E_SUBTYPE_CONTRACT_VIOLATION"),
        "OFF single-file mode must NOT see cross-file Rust impls or ledger contract: {off_rs_diag}"
    );
    let off_go_diag = lsp_off.did_open(&go_state, "go", go_state_src);
    assert!(
        !off_go_diag.contains("IMPLICIT_FSM") && !off_go_diag.contains("ASYMMETRIC_CLEANUP"),
        "OFF single-file mode must NOT see split-file Go methods: {off_go_diag}"
    );
    lsp_off.shutdown_and_exit();

    // === B. ON Project-Wide Workspace Mode (default): resolves ALL 5 languages + compiled ledger ===
    let mut lsp_on = LspHarness::spawn(&["--debounce-ms", "0"]);
    let init_resp = lsp_on.initialize(&root);
    assert!(
        init_resp.contains("ilvm.previewAdtRefactor")
            && init_resp.contains("ilvm.workspaceStatus"),
        "initialize must advertise new commands: {init_resp}"
    );

    let ws_status = lsp_on.exec_cmd("ilvm.workspaceStatus", "[]");
    assert!(
        ws_status.contains("\"workspace_enabled\":true")
            && ws_status.contains("\"indexed_source_files\":12")
            && ws_status.contains("\"indexed_ilvm_files\":2"),
        "workspaceStatus must report all 12 indexed source files & 2 .ilvm files: {ws_status}"
    );

    // 1. Rust split-file: catches IMPLICIT_FSM + E_SUBTYPE_CONTRACT_VIOLATION across 3 files + ledger!
    let on_rs_diag = lsp_on.did_open(&rs_state, "rust", rs_state_src);
    assert!(
        on_rs_diag.contains("IMPLICIT_FSM") && on_rs_diag.contains("E_SUBTYPE_CONTRACT_VIOLATION"),
        "workspace LSP must resolve cross-file Rust impls & bound ledger contract: {on_rs_diag}"
    );
    let on_rs_hover = lsp_on.hover(&rs_state);
    assert!(
        on_rs_hover.contains("Workspace Mode")
            && on_rs_hover.contains("Bound Ledger Contracts")
            && on_rs_hover.contains("INV-DEMO-1"),
        "Rust hover must include workspace links and bound contract status: {on_rs_hover}"
    );
    let on_rs_mmd = lsp_on.exec_cmd(
        "ilvm.mermaidGraph",
        &format!("[\"{}\"]", json_esc(&path_to_uri(&rs_state))),
    );
    assert!(
        on_rs_mmd.contains("flowchart TD") && on_rs_mmd.contains("\"slice_files\":3"),
        "Rust Mermaid graph must be computed from 3-file slice: {on_rs_mmd}"
    );

    // 2. Compiled ledger live check inside LSP!
    let ledger_diag = lsp_on.did_open(&ledger_file, "ilvm", ledger_src);
    assert!(
        ledger_diag.contains("E_SUBTYPE_CONTRACT_VIOLATION") && ledger_diag.contains("SplitConn"),
        "opening spec/ledger.ilvm must live-report SplitConn contract violation: {ledger_diag}"
    );

    // 3. TypeScript cross-file `super.close()` -> clean (no false AsymmetricCleanup), AND
    //    editing `base.ts` live-refreshes open `sub.ts`!
    let on_ts_diag = lsp_on.did_open(&ts_sub, "typescript", ts_sub_src);
    assert!(
        !on_ts_diag.contains("ASYMMETRIC_CLEANUP"),
        "cross-file TS super.close() must prevent false ASYMMETRIC_CLEANUP: {on_ts_diag}"
    );
    let on_ts_hover = lsp_on.hover(&ts_sub);
    assert!(
        on_ts_hover.contains("supers=1") && on_ts_hover.contains("super_calls=1"),
        "TS hover must report cross-file superclass & super_call links: {on_ts_hover}"
    );
    // Open base.ts and break BaseTransport.close() -> triggers dependent refresh on sub.ts!
    let _ = lsp_on.did_open(&ts_base, "typescript", ts_base_src);
    let broken_base_src = r#"export class BaseTransport {
    protected timer: ReturnType<typeof setInterval> | null = null;
    public close(): void {
        // BUG: removed clearInterval/null!
    }
}
"#;
    let save_notif_1 = lsp_on.did_save(&ts_base, broken_base_src);
    let save_notif_2 = recv_lsp(&mut lsp_on.reader);
    let save_notif_3 = recv_lsp(&mut lsp_on.reader);
    let combined_notifs = format!("{save_notif_1}\n{save_notif_2}\n{save_notif_3}");
    assert!(
        combined_notifs.contains("sub.ts") && combined_notifs.contains("ASYMMETRIC_CLEANUP"),
        "editing base.ts must automatically re-publish ASYMMETRIC_CLEANUP to open dependent sub.ts:\n{combined_notifs}"
    );

    // 4. Python cross-file `from .base import BaseClient` + `super().close()`
    let on_py_diag = lsp_on.did_open(&py_sub, "python", py_sub_src);
    assert!(
        !on_py_diag.contains("ASYMMETRIC_CLEANUP"),
        "cross-file Python super().close() must prevent false ASYMMETRIC_CLEANUP: {on_py_diag}"
    );
    let on_py_hover = lsp_on.hover(&py_sub);
    assert!(
        on_py_hover.contains("supers=1") && on_py_hover.contains("super_calls=1"),
        "Python hover must report cross-file inheritance links: {on_py_hover}"
    );

    // 5. Go split-file package receivers (`state.go` + `ops.go` + `close.go`)
    let on_go_diag = lsp_on.did_open(&go_state, "go", go_state_src);
    assert!(
        on_go_diag.contains("IMPLICIT_FSM") && on_go_diag.contains("ASYMMETRIC_CLEANUP"),
        "workspace LSP must resolve split-file Go package methods & catch timer leak: {on_go_diag}"
    );
    let on_go_hover = lsp_on.hover(&go_state);
    assert!(
        on_go_hover.contains("impls=2"),
        "Go hover must report cross_file_impls=2: {on_go_hover}"
    );

    // 6. Java cross-file superclass (`extends BasePeer` + `super.close()`)
    let on_java_diag = lsp_on.did_open(&java_sub, "java", java_sub_src);
    assert!(
        !on_java_diag.contains("ASYMMETRIC_CLEANUP"),
        "cross-file Java super.close() must prevent false ASYMMETRIC_CLEANUP: {on_java_diag}"
    );
    let on_java_hover = lsp_on.hover(&java_sub);
    assert!(
        on_java_hover.contains("supers=1") && on_java_hover.contains("super_calls=1"),
        "Java hover must report cross-file inheritance links: {on_java_hover}"
    );

    lsp_on.shutdown_and_exit();
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn test_v06_lsp_verified_codeactions_apply_and_recheck() {
    let root = temp_dir("codeactions_verify");
    let mut lsp = LspHarness::spawn(&["--debounce-ms", "0"]);
    lsp.initialize(&root);

    // 1. Single-line `.ilvm` missing Fail-Closed Ambiguous arm -> apply edit -> re-check 0 errors!
    let ilvm_single = root.join("single_line.ilvm");
    let bad_single = "module t version 1\nstate S { x: bool = false }\neffects { mutating w() -> (); }\nflow f() { @c perform w() on { Rejected => { return Err(\"r\"); } }; return Ok(); }\n";
    let d1 = lsp.did_open(&ilvm_single, "ilvm", bad_single);
    assert!(d1.contains("E_MISSING_AMBIGUOUS_HANDLER"), "{d1}");
    let ca1 = lsp.code_action(&ilvm_single);
    let fixed_single = apply_code_action_edit(bad_single, &ca1, "Add Fail-Closed Ambiguous arm");
    lsp.did_change(&ilvm_single, 2, &fixed_single);
    let d1_after = recv_lsp(&mut lsp.reader);
    assert!(
        d1_after.contains("\"diagnostics\":[]"),
        "single-line Ambiguous quickfix MUST produce valid `.ilvm` with 0 diagnostics!\nEdited:\n{fixed_single}\nDiag:\n{d1_after}"
    );

    // 2. Multi-line `.ilvm` missing Fail-Closed Ambiguous arm -> apply edit -> re-check 0 errors!
    let ilvm_multi = root.join("multi_line.ilvm");
    let bad_multi = "module t2 version 1\nstate S { x: bool = false }\neffects { mutating w() -> (); }\nflow f() {\n    @c perform w() on {\n        Rejected => { return Err(\"r\"); }\n    };\n    return Ok();\n}\n";
    let d2 = lsp.did_open(&ilvm_multi, "ilvm", bad_multi);
    assert!(d2.contains("E_MISSING_AMBIGUOUS_HANDLER"), "{d2}");
    let ca2 = lsp.code_action(&ilvm_multi);
    let fixed_multi = apply_code_action_edit(bad_multi, &ca2, "Add Fail-Closed Ambiguous arm");
    lsp.did_change(&ilvm_multi, 2, &fixed_multi);
    let d2_after = recv_lsp(&mut lsp.reader);
    assert!(
        d2_after.contains("\"diagnostics\":[]"),
        "multi-line Ambiguous quickfix MUST produce valid `.ilvm` with 0 diagnostics!\nEdited:\n{fixed_multi}\nDiag:\n{d2_after}"
    );

    // 3. Rust source with mutually exclusive flags (`connecting` / `connected`) ->
    //    mined `@ilvm-invariant` + `ADT_MUTEX_ENUM` refactor preview CodeActions -> apply & re-check!
    let rs_file = root.join("channel.rs");
    let rs_src = r#"pub struct Channel {
    connecting: bool,
    connected: bool,
    closed: bool,
}

impl Channel {
    pub fn new() -> Self {
        Self { connecting: false, connected: false, closed: false }
    }
    pub fn begin_connect(&mut self) {
        if self.closed || self.connected { return; }
        self.connecting = true;
    }
    pub fn finish_connect(&mut self) {
        if !self.connecting || self.closed { return; }
        self.connecting = false;
        self.connected = true;
    }
    pub fn close(&mut self) {
        self.connecting = false;
        self.connected = false;
        self.closed = true;
    }
}
"#;
    let _ = lsp.did_open(&rs_file, "rust", rs_src);
    let ca_rs = lsp.code_action(&rs_file);
    assert!(
        ca_rs.contains("Insert @ilvm-invariant for Channel"),
        "expected mined @ilvm-invariant CodeAction for Channel:\n{ca_rs}"
    );
    assert!(
        ca_rs.contains("Preview ADT_"),
        "expected ADT refactor preview CodeAction for Channel:\n{ca_rs}"
    );

    // Apply mined `@ilvm-invariant` edit verbatim and re-check!
    let rs_with_inv = apply_code_action_edit(rs_src, &ca_rs, "Insert @ilvm-invariant for Channel");
    assert!(rs_with_inv.contains("// @ilvm-invariant INV_MINED_1:"));
    lsp.did_change(&rs_file, 2, &rs_with_inv);
    let _ = recv_lsp(&mut lsp.reader);
    let hover_after_inv = lsp.hover(&rs_file);
    assert!(
        hover_after_inv.contains("1 invariant(s)") || hover_after_inv.contains("2 invariant(s)"),
        "re-checking after applying mined @ilvm-invariant must register the declared invariant:\n{rs_with_inv}\nHover:\n{hover_after_inv}"
    );

    // Apply ADT refactor preview edit verbatim and verify zero syntax errors on re-check!
    let rs_with_adt = apply_code_action_edit(rs_src, &ca_rs, "Preview ADT_");
    assert!(rs_with_adt.contains("[ILVM ADT_"));
    lsp.did_change(&rs_file, 3, &rs_with_adt);
    let adt_diag = recv_lsp(&mut lsp.reader);
    assert!(
        !adt_diag.contains("parse error"),
        "applying ADT preview comment must remain syntactically valid Rust:\n{rs_with_adt}\n{adt_diag}"
    );

    // Structured `ilvm.previewAdtRefactor` executeCommand
    let preview_cmd = lsp.exec_cmd(
        "ilvm.previewAdtRefactor",
        &format!("[\"{}\"]", json_esc(&path_to_uri(&rs_file))),
    );
    assert!(
        preview_cmd.contains("ADT_") && preview_cmd.contains("\"ghost_states_eliminated\":"),
        "ilvm.previewAdtRefactor must return structured refactor preview:\n{preview_cmd}"
    );

    // 4. Python mined `# @ilvm-invariant` CodeAction uses `#` comment syntax and re-checks cleanly!
    let py_file = root.join("pipe.py");
    let py_src = r#"class Pipe:
    def __init__(self):
        self.connecting = False
        self.connected = False

    def begin(self):
        if self.connected:
            return
        self.connecting = True

    def finish(self):
        if not self.connecting:
            return
        self.connecting = False
        self.connected = True
"#;
    let _ = lsp.did_open(&py_file, "python", py_src);
    let ca_py = lsp.code_action(&py_file);
    let py_with_inv = apply_code_action_edit(py_src, &ca_py, "Insert @ilvm-invariant for Pipe");
    assert!(
        py_with_inv.contains("# @ilvm-invariant INV_MINED_1:"),
        "Python CodeAction must use `#` comment prefix:\n{py_with_inv}"
    );
    lsp.did_change(&py_file, 2, &py_with_inv);
    let _ = recv_lsp(&mut lsp.reader);
    let py_hover = lsp.hover(&py_file);
    assert!(
        py_hover.contains("1 invariant(s)") || py_hover.contains("2 invariant(s)"),
        "Python re-check must parse inserted `# @ilvm-invariant`:\n{py_hover}"
    );

    lsp.shutdown_and_exit();
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn test_v06_lsp_debounced_didchange_coalescing_and_workspace_status() {
    let root = temp_dir("debounce");
    let ilvm_file = root.join("burst.ilvm");
    let valid_spec = "module burst version 1\nstate S { ok: bool = true }\ninvariant INV_OK \"always ok\" { ok }\nflow noop() { return Ok(); }\n";
    let invalid_spec = "module burst version 1\nstate S { ok: bool = true }\nflow broken( { }\n";

    let mut lsp = LspHarness::spawn(&["--debounce-ms", "120"]);
    lsp.initialize(&root);
    let _ = lsp.did_open(&ilvm_file, "ilvm", valid_spec);

    // Fire 6 rapid `didChange` notifications within <5ms: 5 broken intermediate states + 1 final valid state
    for v in 2..=6 {
        lsp.did_change(&ilvm_file, v, invalid_spec);
    }
    lsp.did_change(&ilvm_file, 7, valid_spec);

    // Wait for debounce window to fire once for version 7
    thread::sleep(Duration::from_millis(220));
    let status = lsp.exec_cmd("ilvm.workspaceStatus", "[]");
    assert!(
        status.contains("\"debounce_ms\":120"),
        "expected debounce_ms=120: {status}"
    );
    let coalesced = parse_json_int_after(&status, "\"debounced_coalesced\":");
    assert!(
        coalesced >= 4,
        "burst of 6 rapid didChanges must coalesce >= 4 edits, got {coalesced}: {status}"
    );

    let hover = lsp.hover(&ilvm_file);
    assert!(
        hover.contains("OK") && hover.contains("burst"),
        "final coalesced state must reflect version 7 valid spec: {hover}"
    );

    lsp.shutdown_and_exit();
    let _ = fs::remove_dir_all(&root);
}
