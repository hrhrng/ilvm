//! Phase 5 — v1.0 CLI & Live Runtime End-to-End Test Suite (`INV-ILVM-39` .. `INV-ILVM-43`):
//! 1. Certifying Model Checking CLI (`--emit-cert` / `--verify-cert` + tamper rejection)
//! 2. True Iterative CEGAR Predicate Refinement Loop (`--verify-repro --cegar-max-iters 4`)
//!    LIVE on compiled Rust code: refutes shorter depth-2 spurious SYMBOLIC path at iter 1,
//!    lifts blocking predicate into `M × A_{¬Π}`, and UNMASKS & CONFIRMS deeper depth-3 real bug!
//! 3. Consistency History CLI (`ilvm trace consistency`), Middleware Presets (`--middleware`),
//!    Middleware Port Emission (`--emit middleware-port`), SMT-LIB 2.6 (`--emit-smt`), and
//!    Cluster Cutoff JSON (`cutoff_certificate`).
//! 4. Live Zero-Dependency Stdio LSP Server (`ilvm lsp`) over real `Content-Length` JSON-RPC pipes:
//!    `initialize`, `didOpen`, `codeAction`, `didChange`, `hover`, `workspace/executeCommand`
//!    (`ilvm.mermaidGraph`), Rust source diagnostics, `shutdown`, and `exit`.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn ilvm_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ilvm")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ilvm_v10_e2e_{}_{}", tag, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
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

#[test]
fn test_v10_cli_cert_emit_verify_and_tamper_e2e() {
    let dir = temp_dir("cert");
    let cert_path = dir.join("retry_cert.json");
    let spec = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/liveness_retry_ok.ilvm"
    );

    // 1. Emit certificate for `liveness_retry_ok.ilvm` (Safety + SF Streett Liveness)
    let emit_out = Command::new(ilvm_bin())
        .args(["check", spec, "--emit-cert", cert_path.to_str().unwrap()])
        .output()
        .expect("emit-cert");
    assert!(
        emit_out.status.success(),
        "emit-cert failed:\n{}",
        String::from_utf8_lossy(&emit_out.stderr)
    );
    assert!(cert_path.is_file());

    // 2. Independently verify via De Bruijn kernel (`--verify-cert`)
    let ver_out = Command::new(ilvm_bin())
        .args(["check", spec, "--verify-cert", cert_path.to_str().unwrap()])
        .output()
        .expect("verify-cert");
    let ver_stdout = String::from_utf8_lossy(&ver_out.stdout);
    assert!(
        ver_out.status.success() && ver_stdout.contains("CERTIFIED OK"),
        "verify-cert failed:\nstdout: {ver_stdout}\nstderr: {}",
        String::from_utf8_lossy(&ver_out.stderr)
    );

    // 3. Tamper certificate JSON -> De Bruijn kernel MUST reject!
    let raw = fs::read_to_string(&cert_path).unwrap();
    let tampered = raw.replacen("\"fnv1a64:", "\"fnv1a64:deadbeef", 1);
    let bad_path = dir.join("tampered_cert.json");
    fs::write(&bad_path, tampered).unwrap();
    let bad_out = Command::new(ilvm_bin())
        .args(["check", spec, "--verify-cert", bad_path.to_str().unwrap()])
        .output()
        .expect("verify tampered");
    assert!(
        !bad_out.status.success(),
        "tampered certificate must be rejected by De Bruijn kernel"
    );

    // 4. Bisimulation certificate via `ilvm diff --mode bisim --emit-cert / --verify-cert`
    let left_spec = dir.join("left.ilvm");
    let right_spec = dir.join("right.ilvm");
    let bisim_cert = dir.join("bisim_cert.json");
    fs::write(
        &left_spec,
        r#"
module l_mod version 1
state S { active: bool = false }
effects {}
flow on() requires !active { active = true; return Ok(); }
flow off() requires active { active = false; return Ok(); }
"#,
    )
    .unwrap();
    fs::write(
        &right_spec,
        r#"
module r_mod version 1
type Mode = enum { Off, On }
state S { mode: Mode = Off }
effects {}
flow on() requires mode == Off { mode = On; return Ok(); }
flow off() requires mode == On { mode = Off; return Ok(); }
"#,
    )
    .unwrap();

    let b_emit = Command::new(ilvm_bin())
        .args([
            "diff",
            left_spec.to_str().unwrap(),
            right_spec.to_str().unwrap(),
            "--mode",
            "bisim",
            "--proj",
            "active=mode == On",
            "--emit-cert",
            bisim_cert.to_str().unwrap(),
        ])
        .output()
        .expect("emit bisim cert");
    assert!(
        b_emit.status.success(),
        "bisim emit-cert failed:\n{}",
        String::from_utf8_lossy(&b_emit.stderr)
    );

    let b_ver = Command::new(ilvm_bin())
        .args([
            "diff",
            left_spec.to_str().unwrap(),
            right_spec.to_str().unwrap(),
            "--mode",
            "bisim",
            "--proj",
            "active=mode == On",
            "--verify-cert",
            bisim_cert.to_str().unwrap(),
        ])
        .output()
        .expect("verify bisim cert");
    let b_stdout = String::from_utf8_lossy(&b_ver.stdout);
    assert!(
        b_ver.status.success() && b_stdout.contains("CERTIFIED OK"),
        "bisim verify-cert failed:\nstdout: {b_stdout}\nstderr: {}",
        String::from_utf8_lossy(&b_ver.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_v10_cli_true_iterative_cegar_unmasks_real_deeper_rust_bug() {
    let dir = temp_dir("cegar_loop");
    let rs_file = dir.join("dual_path_session.rs");

    // Non-Clone, untouched production Rust struct with:
    // - Shorter depth-2 SPURIOUS SYMBOLIC `INV_TEARDOWN_CLEAN`: `open() -> close()` via impossible
    //   data-plane guard `self.quota > 10 && self.quota < 5` (ALWAYS false at runtime!)
    // - Deeper depth-3 REAL `INV_TEARDOWN_CLEAN` BUG: `open() -> arm() -> close()` returns early
    //   when `self.armed == true` without clearing `self.handle`!
    // Old 1-shot filtering would falsely delete `INV_TEARDOWN_CLEAN`; True Iterative CEGAR MUST:
    //   Iter 1: refute `open -> close(true)` via live `rustc`, lift blocking predicate into `M × A_{¬Π}`
    //   Next iter: re-BFS, unmask `open -> arm -> close(false)`, and CONFIRM live on compiled Rust!
    fs::write(
        &rs_file,
        r#"
pub struct NonCloneHandle(u32);

pub struct DualPathSession {
    closed: bool,
    armed: bool,
    handle: Option<NonCloneHandle>,
    quota: u64,
}

impl DualPathSession {
    pub fn new() -> Self {
        Self {
            closed: false,
            armed: false,
            handle: None,
            quota: 5,
        }
    }

    pub fn open(&mut self) {
        if self.closed {
            return;
        }
        self.handle = Some(NonCloneHandle(1));
    }

    pub fn arm(&mut self) {
        if self.closed {
            return;
        }
        if self.handle.is_some() {
            self.armed = true;
        }
    }

    pub fn close(&mut self) {
        self.closed = true;
        if self.quota > 10 && self.quota < 5 {
            return;
        }
        if self.armed {
            return;
        }
        self.handle = None;
    }
}
"#,
    )
    .unwrap();

    let out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            rs_file.to_str().unwrap(),
            "--type",
            "DualPathSession",
            "--verify-repro",
            "--cegar-max-iters",
            "4",
        ])
        .output()
        .expect("run iterative cegar");

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let combined = format!("{stdout}\n{stderr}");

    assert!(
        !out.status.success(),
        "True CEGAR must unmask & fail on the real deeper depth-3 bug!\n{combined}"
    );
    assert!(
        combined.contains("refuted at CEGAR iter 1"),
        "Iter 1 must refute the shorter spurious SYMBOLIC path:\n{combined}"
    );
    assert!(
        combined.contains("CEGAR-CONFIRMED ON REAL CODE")
            && combined.contains("unmasked at CEGAR iter "),
        "Iterative CEGAR must unmask and confirm the real deeper bug on live compiled Rust:\n{combined}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_v10_cli_consistency_middleware_smt_and_cutoff_e2e() {
    let dir = temp_dir("mw_smt_cutoff");

    // 1. `ilvm trace consistency` (SI allows Write Skew, SER rejects with G2-item!)
    let hist_file = dir.join("write_skew.jsonl");
    fs::write(
        &hist_file,
        r#"{"init": {"x": "1", "y": "1"}}
{"tx": "T1", "status": "committed", "ops": [{"kind": "read", "key": "x", "value": "1"}, {"kind": "read", "key": "y", "value": "1"}, {"kind": "write", "key": "x", "value": "0"}]}
{"tx": "T2", "status": "committed", "ops": [{"kind": "read", "key": "x", "value": "1"}, {"kind": "read", "key": "y", "value": "1"}, {"kind": "write", "key": "y", "value": "0"}]}
"#,
    )
    .unwrap();

    let si_out = Command::new(ilvm_bin())
        .args(["trace", "consistency", hist_file.to_str().unwrap(), "--model", "si"])
        .output()
        .expect("consistency si");
    assert!(si_out.status.success(), "SI should permit Write Skew");

    let ser_out = Command::new(ilvm_bin())
        .args([
            "trace",
            "consistency",
            hist_file.to_str().unwrap(),
            "--model",
            "ser",
            "--format",
            "json",
        ])
        .output()
        .expect("consistency ser");
    assert!(!ser_out.status.success(), "SER must reject Write Skew");
    assert!(String::from_utf8_lossy(&ser_out.stdout).contains("\"anomaly\": \"G2-item\""));

    // 2. `ilvm check --middleware` + `ilvm build --emit middleware-port`
    let mw_si = Command::new(ilvm_bin())
        .args(["check", "--middleware", "storage:si"])
        .output()
        .expect("mw si");
    assert!(!mw_si.status.success());

    let mw_ser = Command::new(ilvm_bin())
        .args(["check", "--middleware", "storage:ser"])
        .output()
        .expect("mw ser");
    assert!(mw_ser.status.success());

    let port_dir = dir.join("ports");
    let port_out = Command::new(ilvm_bin())
        .args([
            "build",
            "--emit",
            "middleware-port",
            "--out",
            port_dir.to_str().unwrap(),
        ])
        .output()
        .expect("build middleware-port");
    assert!(port_out.status.success());
    assert!(port_dir.join("ilvm_middleware_ports.rs").is_file());

    // 3. `ilvm check --emit-smt` + `ilvm build --emit smt`
    let sb_spec = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/sandbox_migrate_v1.ilvm"
    );
    let smt_file = dir.join("sandbox.smt2");
    let smt_out = Command::new(ilvm_bin())
        .args([
            "check",
            sb_spec,
            "--emit-smt",
            smt_file.to_str().unwrap(),
            "--smt-mode",
            "k-induction",
            "--smt-k",
            "2",
        ])
        .output()
        .expect("emit-smt");
    assert!(smt_out.status.success());
    let smt_text = fs::read_to_string(&smt_file).unwrap();
    assert!(smt_text.contains("(set-logic ALL)") && smt_text.contains("step_machine"));

    // 4. `ilvm cluster-check` outputs Emerson-Kahlon `cutoff_certificate` JSON
    let raft_spec = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/distributed_leader_lease.ilvm"
    );
    let cl_out = Command::new(ilvm_bin())
        .args(["cluster-check", raft_spec, "--format", "json"])
        .output()
        .expect("cluster-check cutoff");
    assert!(cl_out.status.success());
    let cl_json = String::from_utf8_lossy(&cl_out.stdout);
    assert!(
        cl_json.contains("\"cutoff_certificate\"")
            && cl_json.contains("QUORUM_PARAMETRIC_NO_CONSTANT_CUTOFF"),
        "cluster-check JSON must include cutoff_certificate:\n{cl_json}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_v10_cli_stdio_lsp_server_live_diagnostics_hover_codeaction_mermaid() {
    let mut child = Command::new(ilvm_bin())
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn ilvm lsp");

    let mut stdin = child.stdin.take().unwrap();
    let mut reader = BufReader::new(child.stdout.take().unwrap());

    // 1. initialize
    send_lsp(
        &mut stdin,
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"processId":null,"rootUri":null,"capabilities":{}}}"#,
    );
    let init_resp = recv_lsp(&mut reader);
    assert!(
        init_resp.contains("ilvm-lsp")
            && init_resp.contains("hoverProvider")
            && init_resp.contains("ilvm.mermaidGraph"),
        "unexpected initialize response: {init_resp}"
    );

    // 2. didOpen on `.ilvm` missing Fail-Closed Ambiguous arm -> Error + Quickfix codeAction
    let bad_amb = "module t version 1\\nstate S { x: bool = false }\\neffects { mutating w() -> (); }\\nflow f() { @c perform w() on { Rejected => { return Err(\\\"r\\\"); } }; return Ok(); }\\n";
    send_lsp(
        &mut stdin,
        &format!(
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"file:///test.ilvm\",\"languageId\":\"ilvm\",\"version\":1,\"text\":\"{bad_amb}\"}}}}}}"
        ),
    );
    let diag1 = recv_lsp(&mut reader);
    assert!(
        diag1.contains("publishDiagnostics") && diag1.contains("E_MISSING_AMBIGUOUS_HANDLER"),
        "expected E_MISSING_AMBIGUOUS_HANDLER diagnostic: {diag1}"
    );

    send_lsp(
        &mut stdin,
        r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/codeAction","params":{"textDocument":{"uri":"file:///test.ilvm"},"range":{"start":{"line":0,"character":0},"end":{"line":4,"character":0}},"context":{"diagnostics":[]}}}"#,
    );
    let ca_resp = recv_lsp(&mut reader);
    assert!(
        ca_resp.contains("Add Fail-Closed Ambiguous arm"),
        "expected Ambiguous quickfix code action: {ca_resp}"
    );

    // 3. didChange to buggy BFS spec -> live counterexample diagnostic + hover + Mermaid graph!
    let buggy_bfs = "module m version 1\\nstate S { a: bool = false, b: bool = false }\\neffects { mutating w() -> () apply { a = true; }; }\\ninvariant INV_MUTEX \\\"not both\\\" { !(a && b) }\\nflow run() { @c perform w() on { Rejected => { return Err(\\\"r\\\"); } Ambiguous => { b = true; return Err(\\\"a\\\"); } }; return Ok(); }\\n";
    send_lsp(
        &mut stdin,
        &format!(
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{\"textDocument\":{{\"uri\":\"file:///test.ilvm\",\"version\":2}},\"contentChanges\":[{{\"text\":\"{buggy_bfs}\"}}]}}}}"
        ),
    );
    let diag2 = recv_lsp(&mut reader);
    assert!(
        diag2.contains("INV_MUTEX"),
        "expected live BFS counterexample diagnostic INV_MUTEX: {diag2}"
    );

    send_lsp(
        &mut stdin,
        r#"{"jsonrpc":"2.0","id":3,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///test.ilvm"},"position":{"line":0,"character":0}}}"#,
    );
    let hover_resp = recv_lsp(&mut reader);
    assert!(
        hover_resp.contains("Reachable States") && hover_resp.contains("FAIL"),
        "expected hover with reachable states: {hover_resp}"
    );

    send_lsp(
        &mut stdin,
        r#"{"jsonrpc":"2.0","id":4,"method":"workspace/executeCommand","params":{"command":"ilvm.mermaidGraph","arguments":["file:///test.ilvm"]}}"#,
    );
    let mmd_resp = recv_lsp(&mut reader);
    assert!(
        mmd_resp.contains("flowchart TD") && mmd_resp.contains("VIOLATION"),
        "expected live Mermaid graph with VIOLATION highlight: {mmd_resp}"
    );

    // 4. didOpen on Rust source code -> live AST/BFS lint diagnostics
    let bad_rs = "pub struct Conn(u32);\\npub struct S { closed: bool, handle: Option<Conn> }\\nimpl S { pub fn new() -> Self { Self { closed: false, handle: None } } pub fn open(&mut self) { if self.closed { return; } self.handle = Some(Conn(1)); } pub fn detach(&mut self) { if self.handle.is_some() { self.handle = None; } } pub fn close(&mut self) { self.closed = true; } }\\n";
    send_lsp(
        &mut stdin,
        &format!(
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"file:///session.rs\",\"languageId\":\"rust\",\"version\":1,\"text\":\"{bad_rs}\"}}}}}}"
        ),
    );
    let diag_rs = recv_lsp(&mut reader);
    assert!(
        diag_rs.contains("INV_TEARDOWN_CLEAN"),
        "expected live Code-First BFS diagnostic INV_TEARDOWN_CLEAN on Rust file: {diag_rs}"
    );

    // 5. shutdown & exit cleanly
    send_lsp(
        &mut stdin,
        r#"{"jsonrpc":"2.0","id":5,"method":"shutdown","params":null}"#,
    );
    let shut_resp = recv_lsp(&mut reader);
    assert!(shut_resp.contains("\"id\":5"));
    send_lsp(
        &mut stdin,
        r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
    );
    drop(stdin);

    let status = child.wait().expect("wait lsp exit");
    assert!(status.success(), "ilvm lsp must exit 0 after shutdown+exit");
}
