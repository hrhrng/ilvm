use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(prefix: &str) -> PathBuf {
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "ilvm_tier28_{prefix}_{}_{}",
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn ilvm_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ilvm")
}

#[test]
fn test_concrete_repro_cegar_and_stateless_replay_live_rust_python_js() {
    let root = fresh_temp_dir("all3");

    // -----------------------------------------------------------------------
    // 1A. RUST — Genuine async-cancel + teardown leak on a NON-Clone/NON-Hash struct
    //     (zero production edits, zero derives, zero external crates)
    // -----------------------------------------------------------------------
    let rust_bug_dir = root.join("rust_bug");
    let rust_bug_out = root.join("rust_bug_out");
    fs::create_dir_all(&rust_bug_dir).unwrap();
    let rust_bug_file = rust_bug_dir.join("live_worker.rs");
    fs::write(
        &rust_bug_file,
        r#"
use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll};

// Intentionally NO #[derive(Clone, Hash, Eq, Debug)]!
pub struct RawSocket(u32);

struct YieldOnce(bool);
impl Future for YieldOnce {
    type Output = ();
    fn poll(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            Poll::Ready(())
        } else {
            self.0 = true;
            Poll::Pending
        }
    }
}

pub struct LiveWorker {
    closed: bool,
    conn: Option<RawSocket>,
}

impl LiveWorker {
    pub fn new() -> Self {
        Self { closed: false, conn: None }
    }

    pub async fn connect(&mut self) -> Result<(), &'static str> {
        if self.closed {
            return Err("closed");
        }
        self.conn = Some(RawSocket(7));
        YieldOnce(false).await;
        Ok(())
    }

    pub fn close(&mut self) {
        // Bug: marks closed without clearing `conn`!
        self.closed = true;
    }
}
"#,
    )
    .unwrap();

    let out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            rust_bug_file.to_str().unwrap(),
            "--type",
            "LiveWorker",
            "--emit-repro",
            rust_bug_out.to_str().unwrap(),
            "--emit-replay",
            rust_bug_out.to_str().unwrap(),
        ])
        .output()
        .expect("run ilvm fsm-check on rust_bug");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success(),
        "expected abstract BFS failure on buggy LiveWorker.\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let repro_rs = rust_bug_out.join("repro_live_worker.rs");
    assert!(repro_rs.is_file(), "repro_live_worker.rs must be emitted");

    // Compile & run emitted Rust CEGAR repro harness via `rustc --test`!
    let repro_bin = rust_bug_out.join("repro_live_worker_bin");
    let compile = Command::new("rustc")
        .args([
            "--edition",
            "2021",
            "--test",
            repro_rs.to_str().unwrap(),
            "-o",
            repro_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile emitted rust repro");
    assert!(
        compile.status.success(),
        "emitted Rust repro must compile cleanly with rustc!\nstderr:\n{}\ncode:\n{}",
        String::from_utf8_lossy(&compile.stderr),
        fs::read_to_string(&repro_rs).unwrap()
    );
    let run_repro = Command::new(&repro_bin)
        .arg("--nocapture")
        .output()
        .expect("run compiled rust repro");
    let run_out = String::from_utf8_lossy(&run_repro.stdout);
    assert!(
        run_repro.status.success() && run_out.contains("verdict=CONFIRMED_REAL_BUG"),
        "expected CONFIRMED_REAL_BUG on real LiveWorker!\nstdout:\n{run_out}\nstderr:\n{}",
        String::from_utf8_lossy(&run_repro.stderr)
    );

    // -----------------------------------------------------------------------
    // 1B. RUST — CEGAR Spurious-Path Refutation (SYMBOLIC abstract bug blocked
    //     by concrete data-plane arithmetic guard on real code)
    // -----------------------------------------------------------------------
    let rust_spur_dir = root.join("rust_spurious");
    let rust_spur_out = root.join("rust_spurious_out");
    fs::create_dir_all(&rust_spur_dir).unwrap();
    let rust_spur_file = rust_spur_dir.join("guarded_pool.rs");
    fs::write(
        &rust_spur_file,
        r#"
pub struct NonCloneLease(u32);

pub struct GuardedPool {
    closed: bool,
    lease: Option<NonCloneLease>,
    quota: u64,
}

impl GuardedPool {
    pub fn new() -> Self {
        Self { closed: false, lease: None, quota: 7 }
    }

    pub fn acquire(&mut self) {
        if self.closed {
            return;
        }
        self.lease = Some(NonCloneLease(1));
    }

    pub fn close(&mut self) {
        self.closed = true;
        // Data-plane impossible condition (always false in concrete execution,
        // abstracted as an external SYMBOLIC bool by Tier 2!)
        if self.quota > 10 && self.quota < 5 {
            return;
        }
        self.lease = None;
    }
}
"#,
    )
    .unwrap();

    let spur_check = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            rust_spur_file.to_str().unwrap(),
            "--type",
            "GuardedPool",
            "--emit-repro",
            rust_spur_out.to_str().unwrap(),
        ])
        .output()
        .expect("run ilvm fsm-check on rust_spurious");
    let spur_stdout = String::from_utf8_lossy(&spur_check.stdout);
    assert!(
        spur_stdout.contains("SYMBOLIC"),
        "expected abstract SYMBOLIC violation on GuardedPool.\nstdout:\n{spur_stdout}"
    );
    let spur_repro_rs = rust_spur_out.join("repro_guarded_pool.rs");
    let spur_bin = rust_spur_out.join("repro_guarded_pool_bin");
    let spur_compile = Command::new("rustc")
        .args([
            "--edition",
            "2021",
            "--test",
            spur_repro_rs.to_str().unwrap(),
            "-o",
            spur_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile spurious repro");
    assert!(
        spur_compile.status.success(),
        "spurious Rust repro must compile!\nstderr:\n{}",
        String::from_utf8_lossy(&spur_compile.stderr)
    );
    let spur_run = Command::new(&spur_bin)
        .arg("--nocapture")
        .output()
        .expect("run spurious repro");
    let spur_run_out = String::from_utf8_lossy(&spur_run.stdout);
    assert!(
        spur_run.status.success() && spur_run_out.contains("verdict=SPURIOUS_ABSTRACT_PATH"),
        "CEGAR concretization must refute impossible data-plane path!\nstdout:\n{spur_run_out}"
    );

    // -----------------------------------------------------------------------
    // 1C. RUST — Zero-Clone Stateless Replay discovers a PURE DATA-PLANE
    //     ARITHMETIC BUG (`count == 3`) invisible to abstract boolean BFS!
    // -----------------------------------------------------------------------
    let rust_arith_dir = root.join("rust_arith");
    let rust_arith_out = root.join("rust_arith_out");
    fs::create_dir_all(&rust_arith_dir).unwrap();
    let rust_arith_file = rust_arith_dir.join("metered_gate.rs");
    fs::write(
        &rust_arith_file,
        r#"
pub struct NonCloneToken(u32);

// Intentionally NO Clone, NO Hash, NO Eq, NO Debug!
pub struct MeteredGate {
    closed: bool,
    token: Option<NonCloneToken>,
    ticks: u64,
}

impl MeteredGate {
    pub fn new() -> Self {
        Self { closed: false, token: None, ticks: 0 }
    }

    pub fn tick(&mut self) {
        if self.closed {
            return;
        }
        self.token = Some(NonCloneToken(1));
        self.ticks += 1;
        // Concrete arithmetic invariant bug only triggered on the 3rd tick!
        assert!(self.ticks < 3, "arithmetic threshold exceeded at ticks == 3");
    }

    pub fn close(&mut self) {
        self.closed = true;
        self.token = None;
    }
}
"#,
    )
    .unwrap();

    let arith_check = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            rust_arith_file.to_str().unwrap(),
            "--type",
            "MeteredGate",
            "--emit-replay",
            rust_arith_out.to_str().unwrap(),
            "--replay-depth",
            "4",
        ])
        .output()
        .expect("run ilvm fsm-check --emit-replay on MeteredGate");
    assert!(
        arith_check.status.success(),
        "abstract boolean BFS sees MeteredGate as OK (proving abstract model missed the arithmetic bug!).\nstdout:\n{}",
        String::from_utf8_lossy(&arith_check.stdout)
    );
    let replay_rs = rust_arith_out.join("replay_metered_gate.rs");
    let replay_bin = rust_arith_out.join("replay_metered_gate_bin");
    let replay_compile = Command::new("rustc")
        .args([
            "--edition",
            "2021",
            replay_rs.to_str().unwrap(),
            "-o",
            replay_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile emitted rust replay");
    assert!(
        replay_compile.status.success(),
        "emitted Rust Stateless Replay must compile cleanly!\nstderr:\n{}\ncode:\n{}",
        String::from_utf8_lossy(&replay_compile.stderr),
        fs::read_to_string(&replay_rs).unwrap()
    );
    let replay_run = Command::new(&replay_bin).output().expect("run rust replay");
    let replay_out = String::from_utf8_lossy(&replay_run.stdout);
    assert!(
        replay_run.status.success()
            && replay_out.contains("ILVM_REPLAY_VERDICT status=VIOLATION")
            && replay_out.contains("CONCRETE_PANIC")
            && replay_out.contains("ILVM_REPLAY_JSONL"),
        "Zero-Clone Stateless Replay must catch the pure arithmetic bug at ticks == 3!\nstdout:\n{replay_out}\nstderr:\n{}",
        String::from_utf8_lossy(&replay_run.stderr)
    );

    // -----------------------------------------------------------------------
    // 2. PYTHON — Live asyncio.CancelledError mid-await cancel leak + Replay
    // -----------------------------------------------------------------------
    let py_dir = root.join("py_bug");
    let py_out = root.join("py_out");
    fs::create_dir_all(&py_dir).unwrap();
    let py_file = py_dir.join("async_pool.py");
    fs::write(
        &py_file,
        r#"
import asyncio

class AsyncSessionPool:
    def __init__(self):
        self._closed = False
        self._handle = None

    async def open(self):
        if self._closed:
            return
        self._handle = object()
        try:
            await asyncio.sleep(0.05)
        except Exception:
            # Python 3.8+ CancelledError is BaseException, so it bypasses this cleanup!
            self._handle = None
            raise
        self._handle = None

    def close(self):
        self._closed = True
        self._handle = None
"#,
    )
    .unwrap();

    let py_check = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            py_file.to_str().unwrap(),
            "--type",
            "AsyncSessionPool",
            "--emit-repro",
            py_out.to_str().unwrap(),
            "--emit-replay",
            py_out.to_str().unwrap(),
            "--replay-depth",
            "2",
        ])
        .output()
        .expect("run ilvm fsm-check on python");
    assert!(
        !py_check.status.success(),
        "expected abstract BFS cancel-leak violation on AsyncSessionPool.\nstdout:\n{}",
        String::from_utf8_lossy(&py_check.stdout)
    );
    let py_repro = py_out.join("repro_async_session_pool.py");
    let py_replay = py_out.join("replay_async_session_pool.py");
    let py_repro_run = Command::new("python3")
        .arg(&py_repro)
        .output()
        .expect("run emitted python repro");
    let py_repro_out = String::from_utf8_lossy(&py_repro_run.stdout);
    assert!(
        py_repro_run.status.success() && py_repro_out.contains("verdict=CONFIRMED_REAL_BUG"),
        "live python3 must confirm CancelledError handle leak!\nstdout:\n{py_repro_out}\nstderr:\n{}",
        String::from_utf8_lossy(&py_repro_run.stderr)
    );
    let py_replay_run = Command::new("python3")
        .arg(&py_replay)
        .output()
        .expect("run emitted python replay");
    let py_replay_out = String::from_utf8_lossy(&py_replay_run.stdout);
    assert!(
        py_replay_run.status.success()
            && py_replay_out.contains("ILVM_REPLAY_VERDICT status=VIOLATION"),
        "live python3 Stateless Replay must catch the async cancel leak!\nstdout:\n{py_replay_out}\nstderr:\n{}",
        String::from_utf8_lossy(&py_replay_run.stderr)
    );

    // -----------------------------------------------------------------------
    // 3. JAVASCRIPT / TYPESCRIPT — Live Node terminal resurrection + Replay
    // -----------------------------------------------------------------------
    let js_dir = root.join("js_bug");
    let js_out = root.join("js_out");
    fs::create_dir_all(&js_dir).unwrap();
    let js_file = js_dir.join("stream_endpoint.mjs");
    fs::write(
        &js_file,
        r#"
export class StreamEndpoint {
    constructor() {
        this.closed = false;
        this.pending = new Map();
    }

    open() {
        // Bug: missing `if (this.closed) return;` -> resurrects after close()!
        this.pending.set('req1', true);
    }

    close() {
        this.closed = true;
        this.pending.clear();
    }
}
"#,
    )
    .unwrap();

    let js_check = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            js_file.to_str().unwrap(),
            "--type",
            "StreamEndpoint",
            "--emit-repro",
            js_out.to_str().unwrap(),
            "--emit-replay",
            js_out.to_str().unwrap(),
            "--replay-depth",
            "3",
        ])
        .output()
        .expect("run ilvm fsm-check on js");
    assert!(
        !js_check.status.success(),
        "expected TERMINAL_RESURRECTION violation on StreamEndpoint.\nstdout:\n{}",
        String::from_utf8_lossy(&js_check.stdout)
    );
    let js_repro = js_out.join("repro_stream_endpoint.mjs");
    let js_replay = js_out.join("replay_stream_endpoint.mjs");
    let js_repro_run = Command::new("node")
        .arg(&js_repro)
        .output()
        .expect("run emitted node repro");
    let js_repro_out = String::from_utf8_lossy(&js_repro_run.stdout);
    assert!(
        js_repro_run.status.success() && js_repro_out.contains("verdict=CONFIRMED_REAL_BUG"),
        "live node must confirm terminal resurrection!\nstdout:\n{js_repro_out}\nstderr:\n{}",
        String::from_utf8_lossy(&js_repro_run.stderr)
    );
    let js_replay_run = Command::new("node")
        .arg(&js_replay)
        .output()
        .expect("run emitted node replay");
    let js_replay_out = String::from_utf8_lossy(&js_replay_run.stdout);
    assert!(
        js_replay_run.status.success()
            && js_replay_out.contains("ILVM_REPLAY_VERDICT status=VIOLATION")
            && js_replay_out.contains("TERMINAL_RESURRECTION"),
        "live node Stateless Replay must catch terminal resurrection!\nstdout:\n{js_replay_out}\nstderr:\n{}",
        String::from_utf8_lossy(&js_replay_run.stderr)
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn test_cli_concurrent_race_on_real_impure_rust_and_one_command_verify_repro_cegar() {
    let root = fresh_temp_dir("conc_cegar");

    // 1. Real impure Rust async struct: sequentially clean, FAILS under `--concurrency 2`!
    let race_file = root.join("async_race_client.rs");
    fs::write(
        &race_file,
        r#"
use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll};

pub struct LiveConn(u32);
struct YieldOnce(bool);
impl Future for YieldOnce {
    type Output = ();
    fn poll(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<()> {
        if self.0 { Poll::Ready(()) } else { self.0 = true; Poll::Pending }
    }
}

pub struct AsyncRaceClient {
    closed: bool,
    conn: Option<LiveConn>,
}

impl AsyncRaceClient {
    pub fn new() -> Self {
        Self { closed: false, conn: None }
    }

    pub async fn connect(&mut self) -> Result<(), &'static str> {
        if self.closed {
            return Err("closed");
        }
        YieldOnce(false).await;
        // Concurrent async TOCTOU bug: `close()` can run during `.await`,
        // then `connect()` wakes up and installs `conn` AFTER close!
        self.conn = Some(LiveConn(42));
        Ok(())
    }

    pub fn close(&mut self) {
        self.closed = true;
        self.conn = None;
    }
}
"#,
    )
    .unwrap();

    // Sequential `--concurrency 1`: passes!
    let seq = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            race_file.to_str().unwrap(),
            "--type",
            "AsyncRaceClient",
            "--concurrency",
            "1",
        ])
        .output()
        .expect("run seq fsm-check");
    assert!(
        seq.status.success(),
        "sequential fsm-check should pass on AsyncRaceClient.\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&seq.stdout),
        String::from_utf8_lossy(&seq.stderr)
    );

    // Concurrent `--concurrency 2`: catches the async close race directly on untouched Rust!
    let conc = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            race_file.to_str().unwrap(),
            "--type",
            "AsyncRaceClient",
            "--concurrency",
            "2",
        ])
        .output()
        .expect("run concurrent fsm-check");
    let conc_out = String::from_utf8_lossy(&conc.stdout);
    assert!(
        !conc.status.success() && conc_out.contains("concurrent call teardown_close()"),
        "expected --concurrency 2 to catch concurrent close race!\nstdout:\n{conc_out}\nstderr:\n{}",
        String::from_utf8_lossy(&conc.stderr)
    );

    // 2. One-command `--verify-repro` live CEGAR refutation vs. confirmation!
    let spur_file = root.join("cegar_spurious.rs");
    fs::write(
        &spur_file,
        r#"
pub struct NonCloneHandle(u32);
pub struct CegarSpurious {
    closed: bool,
    handle: Option<NonCloneHandle>,
    quota: u64,
}
impl CegarSpurious {
    pub fn new() -> Self { Self { closed: false, handle: None, quota: 5 } }
    pub fn open(&mut self) {
        if self.closed { return; }
        self.handle = Some(NonCloneHandle(1));
    }
    pub fn close(&mut self) {
        self.closed = true;
        if self.quota > 10 && self.quota < 5 {
            return;
        }
        self.handle = None;
    }
}
"#,
    )
    .unwrap();

    // Without `--verify-repro`: abstract SYMBOLIC alarm fails exit code
    let abs_only = Command::new(ilvm_bin())
        .args(["fsm-check", spur_file.to_str().unwrap(), "--type", "CegarSpurious"])
        .output()
        .expect("run abs fsm-check");
    assert!(!abs_only.status.success());

    // WITH `--verify-repro`: live concrete execution refutes the impossible SYMBOLIC path -> exit 0!
    let verified_spur = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            spur_file.to_str().unwrap(),
            "--type",
            "CegarSpurious",
            "--verify-repro",
        ])
        .output()
        .expect("run --verify-repro on spurious");
    let vs_out = String::from_utf8_lossy(&verified_spur.stdout);
    assert!(
        verified_spur.status.success() && vs_out.contains("[CEGAR-REFUTED]"),
        "expected --verify-repro to refute spurious SYMBOLIC violation and exit 0!\nstdout:\n{vs_out}\nstderr:\n{}",
        String::from_utf8_lossy(&verified_spur.stderr)
    );

    // Genuine bug WITH `--verify-repro`: confirmed on real code -> exit != 0!
    let real_bug_file = root.join("cegar_real_bug.rs");
    fs::write(
        &real_bug_file,
        r#"
pub struct NonCloneHandle(u32);
pub struct CegarRealBug {
    closed: bool,
    handle: Option<NonCloneHandle>,
}
impl CegarRealBug {
    pub fn new() -> Self { Self { closed: false, handle: None } }
    pub fn open(&mut self) {
        if self.closed { return; }
        self.handle = Some(NonCloneHandle(1));
    }
    pub fn close(&mut self) {
        self.closed = true;
    }
}
"#,
    )
    .unwrap();
    let verified_bug = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            real_bug_file.to_str().unwrap(),
            "--type",
            "CegarRealBug",
            "--verify-repro",
        ])
        .output()
        .expect("run --verify-repro on real bug");
    let vb_out = String::from_utf8_lossy(&verified_bug.stdout);
    assert!(
        !verified_bug.status.success() && vb_out.contains("CEGAR-CONFIRMED ON REAL CODE"),
        "expected --verify-repro to confirm real bug on real code!\nstdout:\n{vb_out}\nstderr:\n{}",
        String::from_utf8_lossy(&verified_bug.stderr)
    );

    let _ = fs::remove_dir_all(&root);
}
