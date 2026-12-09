//! Live 5-Runtime CEGAR Test Suite for Issue #6:
//! 1. True Predicate-Lifting CEGAR (`ON`) vs Prefix-Only CEGAR (`OFF` / `--no-cegar-v06`)
//!    on compiled Rust with 16+ spurious prefixes masking a deeper real bug.
//! 2. Concrete `@ilvm-invariant` evaluation (both `CONFIRMED_REAL_BUG` and `CEGAR-REFUTED`)
//!    executed LIVE across ALL 5 real runtimes (`rustc`, `node`, `python3`, `go test`, `javac+java`),
//!    covering non-trivial constructors (`Result<Self>`, TS `abstract class` + returned closure,
//!    Python DI collaborator, standalone Go without `go.mod` + multi-return ctor/method,
//!    Java `private` fields + `Objects.requireNonNull` DI interface constructor).

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn ilvm_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ilvm")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ilvm_v06_cegar_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn test_v06_predicate_lifting_unmasks_deeper_rust_bug_where_prefix_cegar_fails() {
    let dir = temp_dir("pred_lift_rust");
    let rs_file = dir.join("multi_mode_session.rs");

    // 4 orthogonal toggles (`m1..m4`) generate 16 prefixes hitting the impossible symbolic branch
    // `self.quota > 10 && self.quota < 5` in `close()`, masking the genuine depth-5 leak when `armed == true`.
    fs::write(
        &rs_file,
        r#"
pub struct Lease(u32);

pub struct MultiModeSession {
    closed: bool,
    m1: bool,
    m2: bool,
    m3: bool,
    m4: bool,
    armed: bool,
    lease: Option<Lease>,
    quota: u64,
}

impl MultiModeSession {
    pub fn new() -> Self {
        Self {
            closed: false,
            m1: false,
            m2: false,
            m3: false,
            m4: false,
            armed: false,
            lease: None,
            quota: 5,
        }
    }

    pub fn open(&mut self) {
        if self.closed || self.lease.is_some() {
            return;
        }
        self.lease = Some(Lease(1));
    }

    pub fn toggle_1(&mut self) {
        if self.closed || self.lease.is_none() || self.m1 {
            return;
        }
        self.m1 = true;
    }

    pub fn toggle_2(&mut self) {
        if self.closed || self.lease.is_none() || self.m2 {
            return;
        }
        self.m2 = true;
    }

    pub fn toggle_3(&mut self) {
        if self.closed || self.lease.is_none() || self.m3 {
            return;
        }
        self.m3 = true;
    }

    pub fn toggle_4(&mut self) {
        if self.closed || self.lease.is_none() || self.m4 {
            return;
        }
        self.m4 = true;
    }

    pub fn arm(&mut self) {
        if self.closed || self.lease.is_none() || !self.m1 || !self.m2 || self.armed {
            return;
        }
        self.armed = true;
    }

    pub fn close(&mut self) {
        self.closed = true;
        if self.quota > 10 && self.quota < 5 {
            return;
        }
        if self.armed {
            return;
        }
        self.lease = None;
    }
}
"#,
    )
    .unwrap();

    // 1. OFF (`--no-cegar-v06`): legacy prefix-only CEGAR exhausts 4 iterations without unmasking the real bug.
    let off_out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            rs_file.to_str().unwrap(),
            "--type",
            "MultiModeSession",
            "--verify-repro",
            "--cegar-max-iters",
            "4",
            "--no-cegar-v06",
        ])
        .output()
        .expect("run prefix-only CEGAR OFF");
    let off_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&off_out.stdout),
        String::from_utf8_lossy(&off_out.stderr)
    );
    assert!(
        !off_combined.contains("CEGAR-CONFIRMED ON REAL CODE"),
        "Prefix-only CEGAR (OFF) must NOT unmask the depth-5 real bug within 4 iters:\n{off_combined}"
    );

    // 2. ON (default v0.6 Predicate-Lifting CEGAR): lifts `(teardown_close, cond_0=true)` at iter 1
    //    and immediately unmasks + confirms the real deeper bug at iter 2!
    let on_out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            rs_file.to_str().unwrap(),
            "--type",
            "MultiModeSession",
            "--verify-repro",
            "--cegar-max-iters",
            "4",
        ])
        .output()
        .expect("run predicate-lifting CEGAR ON");
    let on_combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&on_out.stdout),
        String::from_utf8_lossy(&on_out.stderr)
    );
    assert!(
        !on_out.status.success(),
        "Predicate-lifting CEGAR (ON) must fail exit code on confirmed real deeper bug:\n{on_combined}"
    );
    assert!(
        on_combined.contains("refuted at CEGAR iter 1")
            && on_combined.contains("refuted_step=")
            && on_combined.contains("CEGAR-CONFIRMED ON REAL CODE")
            && on_combined.contains("unmasked at CEGAR iter 2"),
        "Predicate-lifting CEGAR (ON) must refute at iter 1 with divergence hint and confirm real bug at iter 2:\n{on_combined}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_v06_concrete_ilvm_invariants_across_all_5_real_runtimes() {
    let dir = temp_dir("5lang_invs");

    // -----------------------------------------------------------------------
    // 1. RUST (`rustc`): Result<Self> ctor + zero-derive Enum + `@ilvm-invariant`
    // -----------------------------------------------------------------------
    let rs_bug = dir.join("rust_inv_bug.rs");
    fs::write(
        &rs_bug,
        r#"
pub enum Phase { Idle, Active, Closed }
pub struct TimerToken(u32);

// @ilvm-invariant INV_CLOSED_NO_TIMER: phase == Closed => !has_timer
pub struct RustTimerGuard {
    phase: Phase,
    timer: Option<TimerToken>,
}

impl RustTimerGuard {
    pub fn new() -> Result<Self, &'static str> {
        Ok(Self { phase: Phase::Idle, timer: None })
    }
    pub fn arm(&mut self) {
        self.phase = Phase::Active;
        self.timer = Some(TimerToken(1));
    }
    pub fn finish(&mut self) {
        self.phase = Phase::Closed;
        // BUG: forgot to clear `self.timer`!
    }
}
"#,
    )
    .unwrap();

    let rs_on = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            rs_bug.to_str().unwrap(),
            "--type",
            "RustTimerGuard",
            "--verify-repro",
        ])
        .output()
        .expect("run rust invariant bug");
    let rs_on_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&rs_on.stdout),
        String::from_utf8_lossy(&rs_on.stderr)
    );
    assert!(
        !rs_on.status.success()
            && rs_on_out.contains("CEGAR-CONFIRMED ON REAL CODE")
            && rs_on_out.contains("INV_CLOSED_NO_TIMER"),
        "Rust live rustc must confirm `@ilvm-invariant` INV_CLOSED_NO_TIMER:\n{rs_on_out}"
    );

    let rs_spur = dir.join("rust_inv_spurious.rs");
    fs::write(
        &rs_spur,
        r#"
pub struct TimerToken(u32);
// @ilvm-invariant INV_DEADLINE_TIMER: has_deadline => has_timer
pub struct RustSpuriousInv {
    timer: Option<TimerToken>,
    deadline: Option<u64>,
    quota: u64,
}
impl RustSpuriousInv {
    pub fn new() -> Self { Self { timer: None, deadline: None, quota: 5 } }
    pub fn schedule(&mut self) {
        if self.quota > 10 && self.quota < 5 {
            self.deadline = Some(42);
            return;
        }
        self.timer = Some(TimerToken(1));
        self.deadline = Some(42);
    }
    pub fn cancel(&mut self) {
        self.timer = None;
        self.deadline = None;
    }
}
"#,
    )
    .unwrap();
    let rs_spur_out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            rs_spur.to_str().unwrap(),
            "--type",
            "RustSpuriousInv",
            "--verify-repro",
        ])
        .output()
        .expect("run rust spurious invariant");
    let rs_spur_txt = format!(
        "{}\n{}",
        String::from_utf8_lossy(&rs_spur_out.stdout),
        String::from_utf8_lossy(&rs_spur_out.stderr)
    );
    assert!(
        rs_spur_out.status.success() && rs_spur_txt.contains("[CEGAR-REFUTED]"),
        "Rust live rustc must refute spurious SYMBOLIC `@ilvm-invariant`:\n{rs_spur_txt}"
    );

    // -----------------------------------------------------------------------
    // 2. TYPESCRIPT / JS (`node`): abstract class + returned closure + `@ilvm-invariant`
    // -----------------------------------------------------------------------
    let ts_bug = dir.join("ts_inv_bug.ts");
    fs::write(
        &ts_bug,
        r#"
// @ilvm-invariant INV_READY_WATCHER: has_ready => has_watcher
export abstract class AbstractWatcherRegistry {
  watcher: { id: number } | undefined = undefined;
  ready: { ok: boolean } | undefined = undefined;

  protected abstract auditHook(): void;

  watch(): () => void {
    this.auditHook();
    this.watcher = { id: 1 };
    this.ready = { ok: true };
    return () => {
      this.watcher = undefined;
      // BUG: forgot to clear `this.ready` inside returned disposal closure!
    };
  }
}
"#,
    )
    .unwrap();
    let ts_on = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            ts_bug.to_str().unwrap(),
            "--type",
            "AbstractWatcherRegistry",
            "--verify-repro",
        ])
        .output()
        .expect("run ts invariant bug");
    let ts_on_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&ts_on.stdout),
        String::from_utf8_lossy(&ts_on.stderr)
    );
    assert!(
        !ts_on.status.success()
            && ts_on_out.contains("CEGAR-CONFIRMED ON REAL CODE")
            && ts_on_out.contains("INV_READY_WATCHER"),
        "TypeScript live node must subclass abstract class, invoke returned closure, and confirm INV_READY_WATCHER:\n{ts_on_out}"
    );

    let ts_spur = dir.join("ts_inv_spurious.ts");
    fs::write(
        &ts_spur,
        r#"
// @ilvm-invariant INV_OPEN_READY: ready => open
export class SafeTsConn {
  open: boolean = false;
  ready: boolean = false;
  private limit: number = 5;

  markReady(): void {
    if (this.limit > 10 && this.limit < 5) {
      this.ready = true;
      return;
    }
    this.open = true;
    this.ready = true;
  }

  shutdown(): void {
    this.open = false;
    this.ready = false;
  }
}
"#,
    )
    .unwrap();
    let ts_spur_out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            ts_spur.to_str().unwrap(),
            "--type",
            "SafeTsConn",
            "--verify-repro",
        ])
        .output()
        .expect("run ts spurious invariant");
    let ts_spur_txt = format!(
        "{}\n{}",
        String::from_utf8_lossy(&ts_spur_out.stdout),
        String::from_utf8_lossy(&ts_spur_out.stderr)
    );
    assert!(
        ts_spur_out.status.success() && ts_spur_txt.contains("[CEGAR-REFUTED]"),
        "TypeScript live node must refute spurious SYMBOLIC `@ilvm-invariant`:\n{ts_spur_txt}"
    );

    // -----------------------------------------------------------------------
    // 3. PYTHON (`python3`): DI collaborator constructor + `@ilvm-invariant`
    // -----------------------------------------------------------------------
    let py_bug = dir.join("py_inv_bug.py");
    fs::write(
        &py_bug,
        r#"
# @ilvm-invariant INV_WRITTEN_NO_BUF: headers_written => !has_headers_buf
class PyStreamWriter:
    def __init__(self, transport):
        # Real DI call requiring non-None collaborator
        self._peer = transport.get_peer()
        self.headers_written = False
        self.headers_buf = None

    def buffer_headers(self):
        self.headers_buf = b"HTTP/1.1 200 OK"

    def flush_headers(self):
        self.headers_written = True
        # BUG: forgot to clear `self.headers_buf`!
"#,
    )
    .unwrap();
    let py_on = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            py_bug.to_str().unwrap(),
            "--type",
            "PyStreamWriter",
            "--verify-repro",
        ])
        .output()
        .expect("run py invariant bug");
    let py_on_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&py_on.stdout),
        String::from_utf8_lossy(&py_on.stderr)
    );
    assert!(
        !py_on.status.success()
            && py_on_out.contains("CEGAR-CONFIRMED ON REAL CODE")
            && py_on_out.contains("INV_WRITTEN_NO_BUF"),
        "Python live python3 must instantiate DI constructor and confirm INV_WRITTEN_NO_BUF:\n{py_on_out}"
    );

    let py_spur = dir.join("py_inv_spurious.py");
    fs::write(
        &py_spur,
        r#"
# @ilvm-invariant INV_ENTERED_STACK: entered => has_stack
class PySafeCtx:
    def __init__(self):
        self.closed = False
        self.entered = False
        self.stack = None
        self._limit = 5

    def enter(self):
        if self.closed:
            return
        if self._limit > 10 and self._limit < 5:
            self.entered = True
            return
        self.stack = [1]
        self.entered = True

    def close(self):
        self.closed = True
        self.entered = False
        self.stack = None
"#,
    )
    .unwrap();
    let py_spur_out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            py_spur.to_str().unwrap(),
            "--type",
            "PySafeCtx",
            "--verify-repro",
        ])
        .output()
        .expect("run py spurious invariant");
    let py_spur_txt = format!(
        "{}\n{}",
        String::from_utf8_lossy(&py_spur_out.stdout),
        String::from_utf8_lossy(&py_spur_out.stderr)
    );
    assert!(
        py_spur_out.status.success() && py_spur_txt.contains("[CEGAR-REFUTED]"),
        "Python live python3 must refute spurious SYMBOLIC `@ilvm-invariant`:\n{py_spur_txt}"
    );

    // -----------------------------------------------------------------------
    // 4. GO (`go test`): standalone `.go` WITHOUT `go.mod` + multi-return ctor & method + `@ilvm-invariant`
    // -----------------------------------------------------------------------
    let go_dir = dir.join("go_bug");
    fs::create_dir_all(&go_dir).unwrap();
    let go_bug = go_dir.join("pool.go");
    fs::write(
        &go_bug,
        r#"package pool

import "errors"

// @ilvm-invariant INV_CLOSED_NO_LEASES: closed => !leases_nonempty
type LeasePool struct {
	closed bool
	leases map[string]bool
}

func NewLeasePool() (*LeasePool, error) {
	return &LeasePool{leases: map[string]bool{}}, nil
}

func (p *LeasePool) Acquire(id string) (int, error) {
	if p.closed {
		return 0, errors.New("closed")
	}
	if p.leases == nil {
		p.leases = map[string]bool{}
	}
	p.leases[id] = true
	return len(p.leases), nil
}

func (p *LeasePool) Shutdown() error {
	p.closed = true
	// BUG: forgot to clear `p.leases`!
	return nil
}
"#,
    )
    .unwrap();
    let go_on = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            go_bug.to_str().unwrap(),
            "--type",
            "LeasePool",
            "--verify-repro",
        ])
        .output()
        .expect("run go invariant bug");
    let go_on_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&go_on.stdout),
        String::from_utf8_lossy(&go_on.stderr)
    );
    assert!(
        !go_on.status.success()
            && go_on_out.contains("CEGAR-CONFIRMED ON REAL CODE")
            && go_on_out.contains("INV_CLOSED_NO_LEASES"),
        "Go live `go test` (standalone without go.mod, multi-return ctor/method) must confirm INV_CLOSED_NO_LEASES:\n{go_on_out}"
    );
    assert!(
        !go_dir.join("go.mod").exists(),
        "Temporary standalone go.mod must be cleaned up unconditionally"
    );

    let go_spur_dir = dir.join("go_spur");
    fs::create_dir_all(&go_spur_dir).unwrap();
    let go_spur = go_spur_dir.join("safe_pool.go");
    fs::write(
        &go_spur,
        r#"package safepool

// @ilvm-invariant INV_ARMED_READY: armed => ready
type SafeGoPool struct {
	closed bool
	ready  bool
	armed  bool
	limit  int
}

func NewSafeGoPool() *SafeGoPool {
	return &SafeGoPool{limit: 5}
}

func (p *SafeGoPool) Arm() {
	if p.closed {
		return
	}
	if p.limit > 10 && p.limit < 5 {
		p.armed = true
		return
	}
	p.ready = true
	p.armed = true
}

func (p *SafeGoPool) Close() {
	p.closed = true
	p.ready = false
	p.armed = false
}
"#,
    )
    .unwrap();
    let go_spur_out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            go_spur.to_str().unwrap(),
            "--type",
            "SafeGoPool",
            "--verify-repro",
        ])
        .output()
        .expect("run go spurious invariant");
    let go_spur_txt = format!(
        "{}\n{}",
        String::from_utf8_lossy(&go_spur_out.stdout),
        String::from_utf8_lossy(&go_spur_out.stderr)
    );
    assert!(
        go_spur_out.status.success() && go_spur_txt.contains("[CEGAR-REFUTED]"),
        "Go live `go test` must refute spurious SYMBOLIC `@ilvm-invariant`:\n{go_spur_txt}"
    );

    // -----------------------------------------------------------------------
    // 5. JAVA (`javac+java`): private fields + Objects.requireNonNull DI interface ctor + `@ilvm-invariant`
    // -----------------------------------------------------------------------
    let java_dir = dir.join("java_bug");
    fs::create_dir_all(&java_dir).unwrap();
    let java_bug = java_dir.join("LeaseManager.java");
    fs::write(
        &java_bug,
        r#"import java.util.*;

// @ilvm-invariant INV_CLOSED_EMPTY: closed => !pending_nonempty
public class LeaseManager {
    public interface Clock {
        long nowMillis();
    }

    private final Clock clock;
    private boolean closed = false;
    private final List<String> pending = new ArrayList<>();

    public LeaseManager(Clock clock) {
        this.clock = Objects.requireNonNull(clock, "clock required");
    }

    public void enqueue(String id) {
        if (this.closed) return;
        this.clock.nowMillis();
        this.pending.add(id);
    }

    public void shutdown() {
        this.closed = true;
        // BUG: forgot to clear `this.pending`!
    }
}
"#,
    )
    .unwrap();
    let java_on = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            java_bug.to_str().unwrap(),
            "--type",
            "LeaseManager",
            "--verify-repro",
        ])
        .output()
        .expect("run java invariant bug");
    let java_on_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&java_on.stdout),
        String::from_utf8_lossy(&java_on.stderr)
    );
    assert!(
        !java_on.status.success()
            && java_on_out.contains("CEGAR-CONFIRMED ON REAL CODE")
            && java_on_out.contains("INV_CLOSED_EMPTY"),
        "Java live javac+java (private fields + DI interface Proxy ctor) must confirm INV_CLOSED_EMPTY:\n{java_on_out}"
    );

    let java_spur_dir = dir.join("java_spur");
    fs::create_dir_all(&java_spur_dir).unwrap();
    let java_spur = java_spur_dir.join("SafeJavaPool.java");
    fs::write(
        &java_spur,
        r#"
// @ilvm-invariant INV_ACTIVE_OPEN: active => open
public class SafeJavaPool {
    private boolean closed = false;
    private boolean open = false;
    private boolean active = false;
    private int quota = 5;

    public SafeJavaPool() {}

    public void activate() {
        if (this.closed) return;
        if (this.quota > 10 && this.quota < 5) {
            this.active = true;
            return;
        }
        this.open = true;
        this.active = true;
    }

    public void close() {
        this.closed = true;
        this.open = false;
        this.active = false;
    }
}
"#,
    )
    .unwrap();
    let java_spur_out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            java_spur.to_str().unwrap(),
            "--type",
            "SafeJavaPool",
            "--verify-repro",
        ])
        .output()
        .expect("run java spurious invariant");
    let java_spur_txt = format!(
        "{}\n{}",
        String::from_utf8_lossy(&java_spur_out.stdout),
        String::from_utf8_lossy(&java_spur_out.stderr)
    );
    assert!(
        java_spur_out.status.success() && java_spur_txt.contains("[CEGAR-REFUTED]"),
        "Java live javac+java must refute spurious SYMBOLIC `@ilvm-invariant`:\n{java_spur_txt}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_v06_off_vs_on_concrete_invariant_non_vacuity() {
    let dir = temp_dir("off_vs_on_inv");
    let py_bug = dir.join("py_inv_nonvac.py");
    fs::write(
        &py_bug,
        r#"
# @ilvm-invariant INV_CLOSED_CLEAN_FLAG: closed => !active
class FlagLifecycle:
    def __init__(self):
        self.closed = False
        self.active = False

    def activate(self):
        if self.closed:
            return
        self.active = True

    def close(self):
        self.closed = True
        # BUG: forgot `self.active = False` (bool flag, not a resource handle!)
"#,
    )
    .unwrap();

    // OFF (`--no-cegar-v06`): cannot concretely evaluate `@ilvm-invariant` on non-resource bool flags.
    let off = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            py_bug.to_str().unwrap(),
            "--type",
            "FlagLifecycle",
            "--verify-repro",
            "--no-cegar-v06",
        ])
        .output()
        .expect("run OFF");
    let off_txt = format!(
        "{}\n{}",
        String::from_utf8_lossy(&off.stdout),
        String::from_utf8_lossy(&off.stderr)
    );
    assert!(
        !off_txt.contains("CEGAR-CONFIRMED ON REAL CODE"),
        "OFF must not confirm non-resource @ilvm-invariant:\n{off_txt}"
    );

    // ON (default v0.6): concretely evaluates `closed => !active` and confirms LIVE on python3!
    let on = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            py_bug.to_str().unwrap(),
            "--type",
            "FlagLifecycle",
            "--verify-repro",
        ])
        .output()
        .expect("run ON");
    let on_txt = format!(
        "{}\n{}",
        String::from_utf8_lossy(&on.stdout),
        String::from_utf8_lossy(&on.stderr)
    );
    assert!(
        !on.status.success()
            && on_txt.contains("CEGAR-CONFIRMED ON REAL CODE")
            && on_txt.contains("INV_CLOSED_CLEAN_FLAG"),
        "ON must confirm non-resource @ilvm-invariant LIVE:\n{on_txt}"
    );

    let _ = fs::remove_dir_all(&dir);
}

