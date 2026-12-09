//! Issue #7 Live 5-Language Test Suite: Control-Plane Guided Data-Plane Replay Bridge
//!
//! Verifies end-to-end live execution across Rust (`rustc`), TypeScript/JS (`node`),
//! Python (`python3`), Go (`go test`), and Java (`javac + java -ea`):
//! 1. Zero production intrusion (no `Clone`/`Hash`/`Eq`/`Model` traits on production types).
//! 2. Controlled `OFF` (`--no-replay-guided`) vs `ON` contrast proving AST branch-threshold
//!    boundary synthesis + BFS control-plane prefix seeding reproduces deep data-plane bugs
//!    (window arithmetic, map key consistency, multi-step protocol thresholds) that blind
//!    random replay misses.
//! 3. Deterministic `--replay-seed` reproduction (identical failing trace across repeated runs).
//! 4. Exported `.jsonl` traces pass `ilvm trace check` AND `ilvm trace cov` cleanly.
//! 5. Zero false positives on fixed clean implementations.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(prefix: &str) -> PathBuf {
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "ilvm_v06_replay_{prefix}_{}_{}",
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
fn test_v06_guided_replay_rust_window_and_map_consistency_off_vs_on_and_trace_cov() {
    let root = fresh_temp_dir("rust");

    // -----------------------------------------------------------------------
    // 1. Multi-step handshake + HTTP/2 window boundary arithmetic bug (`h2-1002` class)
    //    No Clone/Hash/Eq, invisible to abstract boolean BFS!
    // -----------------------------------------------------------------------
    let win_file = root.join("h2_window.rs");
    fs::write(
        &win_file,
        r#"
pub struct RawSocket(u32);

pub struct H2FlowWindow {
    authed: bool,
    handshaked: bool,
    opened: bool,
    closed: bool,
    sock: Option<RawSocket>,
    window: u32,
}

const MAX_WINDOW: u32 = 65535;

impl H2FlowWindow {
    pub fn new() -> Self {
        Self {
            authed: false,
            handshaked: false,
            opened: false,
            closed: false,
            sock: None,
            window: 0,
        }
    }

    pub fn step_auth(&mut self) {
        if self.closed { return; }
        self.authed = true;
    }

    pub fn step_handshake(&mut self) {
        if self.closed || !self.authed { return; }
        self.handshaked = true;
    }

    pub fn step_open(&mut self) {
        if self.closed || !self.handshaked { return; }
        self.opened = true;
        self.sock = Some(RawSocket(1));
    }

    pub fn release_capacity(&mut self, delta: u32) {
        if self.closed || !self.opened {
            return;
        }
        // Bug: checks `delta == 0` but forgets to reject `window + delta > MAX_WINDOW`!
        if delta == 0 {
            return;
        }
        self.window = self.window.saturating_add(delta);
        assert!(
            self.window <= MAX_WINDOW,
            "flow control window overflowed MAX_WINDOW={MAX_WINDOW}: {}",
            self.window
        );
    }

    pub fn close(&mut self) {
        self.closed = true;
        self.sock = None;
    }
}
"#,
    )
    .unwrap();

    // Abstract BFS alone misses this pure data-plane arithmetic bug (exit 0).
    let abs_only = Command::new(ilvm_bin())
        .args(["fsm-check", win_file.to_str().unwrap(), "--type", "H2FlowWindow"])
        .output()
        .expect("run abstract fsm-check");
    assert!(
        abs_only.status.success(),
        "abstract BFS should pass on pure data-plane window bug.\nstdout:\n{}",
        String::from_utf8_lossy(&abs_only.stdout)
    );

    // Ablation OFF (--no-replay-guided): blind replay only has {0, 1, 2} and cannot reach 65535!
    let off_run = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            win_file.to_str().unwrap(),
            "--type",
            "H2FlowWindow",
            "--run-replay",
            "--no-replay-guided",
            "--replay-depth",
            "3",
            "--replay-runs",
            "80",
            "--replay-trials",
            "64",
            "--replay-steps",
            "10",
            "--replay-seed",
            "12345",
        ])
        .output()
        .expect("run OFF replay");
    let off_out = String::from_utf8_lossy(&off_run.stdout);
    assert!(
        off_run.status.success() && off_out.contains("[REPLAY-OK]") && off_out.contains("guided=0"),
        "blind replay (OFF) should miss the deep 65535 window boundary!\nstdout:\n{off_out}\nstderr:\n{}",
        String::from_utf8_lossy(&off_run.stderr)
    );

    // Ablation ON (default): control-plane BFS seeds [step_auth, step_handshake, step_open]
    // AND AST extracts MAX_WINDOW=65535 -> synthesizes 65535/65536 -> catches bug immediately!
    let out_dir_1 = root.join("on_out_1");
    let out_dir_2 = root.join("on_out_2");
    let on_run_1 = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            win_file.to_str().unwrap(),
            "--type",
            "H2FlowWindow",
            "--emit-replay",
            out_dir_1.to_str().unwrap(),
            "--run-replay",
            "--replay-depth",
            "3",
            "--replay-runs",
            "80",
            "--replay-trials",
            "64",
            "--replay-steps",
            "10",
            "--replay-seed",
            "12345",
        ])
        .output()
        .expect("run ON replay #1");
    let on_out_1 = String::from_utf8_lossy(&on_run_1.stdout);
    assert!(
        !on_run_1.status.success()
            && on_out_1.contains("[REPLAY-VIOLATION]")
            && on_out_1.contains("guided=1")
            && on_out_1.contains("seed=12345")
            && on_out_1.contains("CONCRETE_PANIC"),
        "guided replay (ON) must catch the 65535 window overflow bug!\nstdout:\n{on_out_1}\nstderr:\n{}",
        String::from_utf8_lossy(&on_run_1.stderr)
    );

    // Deterministic seed replay: second run with same seed reproduces identical trace!
    let on_run_2 = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            win_file.to_str().unwrap(),
            "--type",
            "H2FlowWindow",
            "--emit-replay",
            out_dir_2.to_str().unwrap(),
            "--run-replay",
            "--replay-depth",
            "3",
            "--replay-runs",
            "80",
            "--replay-trials",
            "64",
            "--replay-steps",
            "10",
            "--replay-seed",
            "12345",
        ])
        .output()
        .expect("run ON replay #2");
    let jsonl_1 = fs::read_to_string(out_dir_1.join("h2_flow_window_failing.jsonl"))
        .expect("failing jsonl #1 exported");
    let jsonl_2 = fs::read_to_string(out_dir_2.join("h2_flow_window_failing.jsonl"))
        .expect("failing jsonl #2 exported");
    assert!(!on_run_2.status.success());
    assert_eq!(
        jsonl_1, jsonl_2,
        "deterministic --replay-seed must reproduce identical JSONL counterexample trace!"
    );

    // Exported `.ilvm` + `_failing.jsonl` must pass `ilvm trace check` AND `ilvm trace cov`!
    let spec_path = out_dir_1.join("h2_flow_window.ilvm");
    let trace_path = out_dir_1.join("h2_flow_window_failing.jsonl");
    assert!(spec_path.is_file(), "extracted .ilvm spec must be written alongside replay");
    let tc = Command::new(ilvm_bin())
        .args([
            "trace",
            "check",
            spec_path.to_str().unwrap(),
            trace_path.to_str().unwrap(),
        ])
        .output()
        .expect("run ilvm trace check");
    assert!(
        tc.status.success(),
        "exported failing JSONL must be valid for `ilvm trace check`!\njsonl:\n{jsonl_1}\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&tc.stdout),
        String::from_utf8_lossy(&tc.stderr)
    );
    let tcov = Command::new(ilvm_bin())
        .args([
            "trace",
            "cov",
            spec_path.to_str().unwrap(),
            trace_path.to_str().unwrap(),
        ])
        .output()
        .expect("run ilvm trace cov");
    assert!(
        tcov.status.success(),
        "exported failing JSONL must be valid for `ilvm trace cov`!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&tcov.stdout),
        String::from_utf8_lossy(&tcov.stderr)
    );

    // -----------------------------------------------------------------------
    // 2. Clean fixed version: MUST produce zero false positives + valid coverage JSONL!
    // -----------------------------------------------------------------------
    let clean_file = root.join("h2_window_fixed.rs");
    let clean_out_dir = root.join("clean_out");
    fs::write(
        &clean_file,
        r#"
pub struct RawSocket(u32);

pub struct H2FlowWindowFixed {
    authed: bool,
    opened: bool,
    closed: bool,
    sock: Option<RawSocket>,
    window: u32,
}

const MAX_WINDOW: u32 = 65535;

impl H2FlowWindowFixed {
    pub fn new() -> Self {
        Self { authed: false, opened: false, closed: false, sock: None, window: 0 }
    }
    pub fn step_auth(&mut self) {
        if self.closed { return; }
        self.authed = true;
    }
    pub fn step_open(&mut self) {
        if self.closed || !self.authed { return; }
        self.opened = true;
        self.sock = Some(RawSocket(1));
    }
    pub fn release_capacity(&mut self, delta: u32) -> Result<(), &'static str> {
        if self.closed || !self.opened { return Err("not open"); }
        if delta == 0 || delta > MAX_WINDOW - self.window {
            return Err("window overflow");
        }
        self.window += delta;
        assert!(self.window <= MAX_WINDOW);
        Ok(())
    }
    pub fn close(&mut self) {
        self.closed = true;
        self.sock = None;
    }
}
"#,
    )
    .unwrap();
    let clean_run = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            clean_file.to_str().unwrap(),
            "--type",
            "H2FlowWindowFixed",
            "--emit-replay",
            clean_out_dir.to_str().unwrap(),
            "--run-replay",
            "--replay-depth",
            "3",
            "--replay-runs",
            "64",
            "--replay-trials",
            "48",
            "--replay-steps",
            "8",
        ])
        .output()
        .expect("run replay on fixed window");
    let clean_out = String::from_utf8_lossy(&clean_run.stdout);
    assert!(
        clean_run.status.success() && clean_out.contains("[REPLAY-OK]"),
        "fixed implementation must pass guided replay with 0 false positives!\nstdout:\n{clean_out}\nstderr:\n{}",
        String::from_utf8_lossy(&clean_run.stderr)
    );
    let clean_tc = Command::new(ilvm_bin())
        .args([
            "trace",
            "check",
            clean_out_dir.join("h2_flow_window_fixed.ilvm").to_str().unwrap(),
            clean_out_dir.join("h2_flow_window_fixed_trace.jsonl").to_str().unwrap(),
        ])
        .output()
        .expect("trace check clean replay");
    assert!(
        clean_tc.status.success(),
        "clean replay coverage JSONL must pass `ilvm trace check`!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&clean_tc.stdout),
        String::from_utf8_lossy(&clean_tc.stderr)
    );

    // -----------------------------------------------------------------------
    // 3. Map key/value consistency (`libp2p-6710` / `tower-874` class: 2 distinct keys!)
    // -----------------------------------------------------------------------
    let map_file = root.join("peer_map.rs");
    fs::write(
        &map_file,
        r#"
use std::collections::HashMap;

pub struct PeerIndex {
    closed: bool,
    peers: HashMap<String, u32>,
    active_keys: Vec<String>,
}

impl PeerIndex {
    pub fn new() -> Self {
        Self { closed: false, peers: HashMap::new(), active_keys: Vec::new() }
    }

    pub fn register(&mut self, peer: String) {
        if self.closed || peer.is_empty() {
            return;
        }
        if self.peers.insert(peer.clone(), 1).is_none() {
            self.active_keys.push(peer);
        }
    }

    pub fn evict(&mut self, peer: String) {
        if self.closed || peer.is_empty() {
            return;
        }
        if self.peers.remove(&peer).is_some() {
            // Bug: pops last entry instead of removing `peer`!
            // Invisible with 1 key; triggers ONLY when 2 distinct non-empty keys exist!
            self.active_keys.pop();
            for k in &self.active_keys {
                assert!(self.peers.contains_key(k), "stale key `{k}` left in active_keys");
            }
        }
    }

    pub fn close(&mut self) {
        self.closed = true;
        self.peers.clear();
        self.active_keys.clear();
    }
}
"#,
    )
    .unwrap();
    let map_off = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            map_file.to_str().unwrap(),
            "--type",
            "PeerIndex",
            "--run-replay",
            "--no-replay-guided",
            "--replay-depth",
            "3",
            "--replay-runs",
            "80",
            "--replay-trials",
            "48",
            "--replay-steps",
            "8",
        ])
        .output()
        .expect("run OFF on PeerIndex");
    assert!(
        map_off.status.success(),
        "OFF replay only has 1 non-empty key (`ilvm`) and cannot trigger 2-key stale-eviction bug!\nstdout:\n{}",
        String::from_utf8_lossy(&map_off.stdout)
    );
    let map_on = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            map_file.to_str().unwrap(),
            "--type",
            "PeerIndex",
            "--run-replay",
            "--replay-depth",
            "3",
            "--replay-runs",
            "120",
            "--replay-trials",
            "64",
            "--replay-steps",
            "8",
        ])
        .output()
        .expect("run ON on PeerIndex");
    let map_on_out = String::from_utf8_lossy(&map_on.stdout);
    assert!(
        !map_on.status.success() && map_on_out.contains("[REPLAY-VIOLATION]"),
        "ON guided replay with k1/k2 keys must catch the 2-key stale-eviction bug!\nstdout:\n{map_on_out}\nstderr:\n{}",
        String::from_utf8_lossy(&map_on.stderr)
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn test_v06_guided_replay_live_ts_python_go_java_and_trace_check() {
    let root = fresh_temp_dir("4langs");

    // -----------------------------------------------------------------------
    // 1. TypeScript/JS (`node`) — Quota boundary + `@ilvm-invariant` check
    // -----------------------------------------------------------------------
    let js_file = root.join("quota_stream.mjs");
    let js_out_dir = root.join("js_out");
    fs::write(
        &js_file,
        r#"
import assert from 'node:assert';

const MAX_BYTES = 4096;

// @ilvm-invariant INV_OPEN_BUFFER "Closed stream must clear buffer": closed => !has_buffer
export class QuotaStream {
    constructor() {
        this.armed = false;
        this.closed = false;
        this.buffer = null;
        this.used = 0;
    }

    arm() {
        if (this.closed) return;
        this.armed = true;
        this.buffer = { bytes: 0 };
    }

    pushBytes(n) {
        if (this.closed || !this.armed || typeof n !== 'number' || n <= 0) return;
        this.used += n;
        // Bug: forgets to enforce MAX_BYTES=4096 cap!
        assert.ok(this.used <= MAX_BYTES, `quota exceeded: ${this.used}`);
    }

    close() {
        this.closed = true;
        this.buffer = null;
    }
}
"#,
    )
    .unwrap();
    let js_off = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            js_file.to_str().unwrap(),
            "--type",
            "QuotaStream",
            "--run-replay",
            "--no-replay-guided",
            "--replay-depth",
            "3",
            "--replay-runs",
            "64",
            "--replay-trials",
            "32",
            "--replay-steps",
            "8",
        ])
        .output()
        .expect("run JS OFF replay");
    assert!(
        js_off.status.success(),
        "JS OFF replay should miss MAX_BYTES=4096.\nstdout:\n{}",
        String::from_utf8_lossy(&js_off.stdout)
    );
    let js_on = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            js_file.to_str().unwrap(),
            "--type",
            "QuotaStream",
            "--emit-replay",
            js_out_dir.to_str().unwrap(),
            "--run-replay",
            "--replay-depth",
            "3",
            "--replay-runs",
            "64",
            "--replay-trials",
            "32",
            "--replay-steps",
            "8",
        ])
        .output()
        .expect("run JS ON replay");
    let js_on_out = String::from_utf8_lossy(&js_on.stdout);
    assert!(
        !js_on.status.success() && js_on_out.contains("[REPLAY-VIOLATION]"),
        "JS ON guided replay must catch MAX_BYTES=4096 under live node!\nstdout:\n{js_on_out}\nstderr:\n{}",
        String::from_utf8_lossy(&js_on.stderr)
    );
    let js_tc = Command::new(ilvm_bin())
        .args([
            "trace",
            "check",
            js_out_dir.join("quota_stream.ilvm").to_str().unwrap(),
            js_out_dir.join("quota_stream_failing.jsonl").to_str().unwrap(),
        ])
        .output()
        .expect("trace check JS jsonl");
    assert!(
        js_tc.status.success(),
        "JS exported JSONL must pass `ilvm trace check`!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&js_tc.stdout),
        String::from_utf8_lossy(&js_tc.stderr)
    );

    // -----------------------------------------------------------------------
    // 2. Python (`python3`) — Multi-step protocol + batch threshold 256
    // -----------------------------------------------------------------------
    let py_file = root.join("batch_writer.py");
    let py_out_dir = root.join("py_out");
    fs::write(
        &py_file,
        r#"
MAX_BATCH = 256

class BatchWriter:
    def __init__(self):
        self.ready = False
        self.closed = False
        self.handle = None
        self.buffered = 0

    def open(self):
        if self.closed:
            return
        self.ready = True
        self.handle = object()

    def write_batch(self, count: int):
        if self.closed or not self.ready or count <= 0:
            return
        self.buffered += count
        # Bug: fails to flush before exceeding MAX_BATCH=256!
        assert self.buffered <= MAX_BATCH, f"batch overflow: {self.buffered}"

    def close(self):
        self.closed = True
        self.handle = None
"#,
    )
    .unwrap();
    let py_off = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            py_file.to_str().unwrap(),
            "--type",
            "BatchWriter",
            "--run-replay",
            "--no-replay-guided",
            "--replay-depth",
            "3",
            "--replay-runs",
            "64",
            "--replay-trials",
            "32",
            "--replay-steps",
            "8",
        ])
        .output()
        .expect("run Python OFF replay");
    assert!(
        py_off.status.success(),
        "Python OFF replay should miss MAX_BATCH=256.\nstdout:\n{}",
        String::from_utf8_lossy(&py_off.stdout)
    );
    let py_on = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            py_file.to_str().unwrap(),
            "--type",
            "BatchWriter",
            "--emit-replay",
            py_out_dir.to_str().unwrap(),
            "--run-replay",
            "--replay-depth",
            "3",
            "--replay-runs",
            "64",
            "--replay-trials",
            "32",
            "--replay-steps",
            "8",
        ])
        .output()
        .expect("run Python ON replay");
    let py_on_out = String::from_utf8_lossy(&py_on.stdout);
    assert!(
        !py_on.status.success() && py_on_out.contains("[REPLAY-VIOLATION]"),
        "Python ON guided replay must catch MAX_BATCH=256 under live python3!\nstdout:\n{py_on_out}\nstderr:\n{}",
        String::from_utf8_lossy(&py_on.stderr)
    );
    let py_tc = Command::new(ilvm_bin())
        .args([
            "trace",
            "check",
            py_out_dir.join("batch_writer.ilvm").to_str().unwrap(),
            py_out_dir.join("batch_writer_failing.jsonl").to_str().unwrap(),
        ])
        .output()
        .expect("trace check Python jsonl");
    assert!(
        py_tc.status.success(),
        "Python exported JSONL must pass `ilvm trace check`!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&py_tc.stdout),
        String::from_utf8_lossy(&py_tc.stderr)
    );

    // -----------------------------------------------------------------------
    // 3. Go (`go test`) — Credit limit boundary + multi-return `(int, error)`
    // -----------------------------------------------------------------------
    let go_dir = root.join("go_pkg");
    let go_out_dir = root.join("go_out");
    fs::create_dir_all(&go_dir).unwrap();
    let go_file = go_dir.join("limiter.go");
    fs::write(
        &go_file,
        r#"
package limiter

import "errors"

const maxCredit = 1000

type CreditLimiter struct {
	armed  bool
	closed bool
	res    *int
	credit int
}

func NewCreditLimiter() *CreditLimiter {
	return &CreditLimiter{}
}

func (c *CreditLimiter) Arm() {
	if c.closed {
		return
	}
	c.armed = true
	v := 1
	c.res = &v
}

func (c *CreditLimiter) Grant(n int) (int, error) {
	if c.closed || !c.armed {
		return 0, errors.New("not armed")
	}
	if n <= 0 {
		return c.credit, nil
	}
	c.credit += n
	if c.credit > maxCredit {
		panic("credit limit exceeded")
	}
	return c.credit, nil
}

func (c *CreditLimiter) Close() {
	c.closed = true
	c.res = nil
}
"#,
    )
    .unwrap();
    let go_on = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            go_file.to_str().unwrap(),
            "--type",
            "CreditLimiter",
            "--emit-replay",
            go_out_dir.to_str().unwrap(),
            "--run-replay",
            "--replay-depth",
            "3",
            "--replay-runs",
            "64",
            "--replay-trials",
            "32",
            "--replay-steps",
            "8",
        ])
        .output()
        .expect("run Go ON replay");
    let go_on_out = String::from_utf8_lossy(&go_on.stdout);
    assert!(
        !go_on.status.success() && go_on_out.contains("[REPLAY-VIOLATION]"),
        "Go ON guided replay must catch maxCredit=1000 panic under live `go test`!\nstdout:\n{go_on_out}\nstderr:\n{}",
        String::from_utf8_lossy(&go_on.stderr)
    );
    let go_tc = Command::new(ilvm_bin())
        .args([
            "trace",
            "check",
            go_out_dir.join("credit_limiter.ilvm").to_str().unwrap(),
            go_out_dir.join("credit_limiter_failing.jsonl").to_str().unwrap(),
        ])
        .output()
        .expect("trace check Go jsonl");
    assert!(
        go_tc.status.success(),
        "Go exported JSONL must pass `ilvm trace check`!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&go_tc.stdout),
        String::from_utf8_lossy(&go_tc.stderr)
    );

    // -----------------------------------------------------------------------
    // 4. Java (`javac + java -ea`) — Slot limit boundary 512
    // -----------------------------------------------------------------------
    let java_dir = root.join("java_pkg");
    let java_out_dir = root.join("java_out");
    fs::create_dir_all(&java_dir).unwrap();
    let java_file = java_dir.join("SlotPool.java");
    fs::write(
        &java_file,
        r#"
public class SlotPool {
    private static final int MAX_SLOTS = 512;
    private boolean opened = false;
    private boolean closed = false;
    private Object handle = null;
    private int used = 0;

    public SlotPool() {}

    public void open() {
        if (this.closed) return;
        this.opened = true;
        this.handle = new Object();
    }

    public void allocate(int n) {
        if (this.closed || !this.opened || n <= 0) return;
        this.used += n;
        assert this.used <= MAX_SLOTS : "slot overflow: " + this.used;
    }

    public void close() {
        this.closed = true;
        this.handle = null;
    }
}
"#,
    )
    .unwrap();
    let java_on = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            java_file.to_str().unwrap(),
            "--type",
            "SlotPool",
            "--emit-replay",
            java_out_dir.to_str().unwrap(),
            "--run-replay",
            "--replay-depth",
            "3",
            "--replay-runs",
            "64",
            "--replay-trials",
            "32",
            "--replay-steps",
            "8",
        ])
        .output()
        .expect("run Java ON replay");
    let java_on_out = String::from_utf8_lossy(&java_on.stdout);
    assert!(
        !java_on.status.success() && java_on_out.contains("[REPLAY-VIOLATION]"),
        "Java ON guided replay must catch MAX_SLOTS=512 under live `javac + java -ea`!\nstdout:\n{java_on_out}\nstderr:\n{}",
        String::from_utf8_lossy(&java_on.stderr)
    );
    let java_tc = Command::new(ilvm_bin())
        .args([
            "trace",
            "check",
            java_out_dir.join("slot_pool.ilvm").to_str().unwrap(),
            java_out_dir.join("slot_pool_failing.jsonl").to_str().unwrap(),
        ])
        .output()
        .expect("trace check Java jsonl");
    assert!(
        java_tc.status.success(),
        "Java exported JSONL must pass `ilvm trace check`!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&java_tc.stdout),
        String::from_utf8_lossy(&java_tc.stderr)
    );

    let _ = fs::remove_dir_all(&root);
}
