//! End-to-End CLI Tests for Issue #21: First-Class Sync Primitive FSM Projection
//! (`Mutex` / `RwLock` / Go `chan` -> `FlowIR`) across `fsm-scan`, `fsm-check`, and `diff`,
//! including `--concurrency 2` AB-BA deadlock verification and `--no-sync-fsm` / `ILVM_SYNC_FSM=0`
//! single-variable ablation toggles.

use std::fs;
use std::path::Path;
use std::process::Command;

fn ilvm_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ilvm")
}

fn run_diff(head: &Path, base: &Path, ty: &str, extra_args: &[&str], env_off: bool) -> (bool, String) {
    let mut cmd = Command::new(ilvm_bin());
    cmd.arg("diff")
        .arg(head)
        .arg("--base")
        .arg(base)
        .arg("--type")
        .arg(ty)
        .arg("--concurrency")
        .arg("2")
        .arg("--format")
        .arg("json");
    for a in extra_args {
        cmd.arg(a);
    }
    if env_off {
        cmd.env("ILVM_SYNC_FSM", "0");
    } else {
        cmd.env_remove("ILVM_SYNC_FSM");
    }
    let out = cmd.output().expect("spawn ilvm diff");
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.success(), combined)
}

#[test]
fn test_cli_sync_fsm_diff_go_and_rust_paired_and_ablation_toggle() {
    let tmp = std::env::temp_dir().join(format!("ilvm_sync_fsm_cli_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    // 1. Go AB-BA Lock-Order Deadlock (Buggy -> Fixed vs Fixed -> Buggy)
    let go_abba_buggy = tmp.join("abba_buggy.go");
    let go_abba_fixed = tmp.join("abba_fixed.go");
    fs::write(
        &go_abba_buggy,
        r#"
package abba
import "sync"
type Pair struct {
    muA sync.Mutex
    muB sync.Mutex
    val int
}
func (p *Pair) Left() {
    p.muA.Lock()
    defer p.muA.Unlock()
    p.muB.Lock()
    defer p.muB.Unlock()
    p.val = 1
}
func (p *Pair) Right() {
    p.muB.Lock()
    defer p.muB.Unlock()
    p.muA.Lock()
    defer p.muA.Unlock()
    p.val = 2
}
"#,
    )
    .unwrap();
    fs::write(
        &go_abba_fixed,
        r#"
package abba
import "sync"
type Pair struct {
    muA sync.Mutex
    muB sync.Mutex
    val int
}
func (p *Pair) Left() {
    p.muA.Lock()
    defer p.muA.Unlock()
    p.muB.Lock()
    defer p.muB.Unlock()
    p.val = 1
}
func (p *Pair) Right() {
    p.muA.Lock()
    defer p.muA.Unlock()
    p.muB.Lock()
    defer p.muB.Unlock()
    p.val = 2
}
"#,
    )
    .unwrap();

    // ON: buggy vs fixed MUST fail (exit != 0) with INV_SYNC_NO_ABBA_*
    let (ok_reg, out_reg) = run_diff(&go_abba_buggy, &go_abba_fixed, "Pair", &[], false);
    assert!(
        !ok_reg && out_reg.contains("INV_SYNC_NO_ABBA_"),
        "ON: Go AB-BA regression must fail diff with INV_SYNC_NO_ABBA_, got ok={ok_reg}\n{out_reg}"
    );
    // ON: fixed vs buggy MUST pass (0 FP — no bogus CONTRACT_WEAKENED / TRACKED_FIELD_DROPPED)
    let (ok_fix, out_fix) = run_diff(&go_abba_fixed, &go_abba_buggy, "Pair", &[], false);
    assert!(
        ok_fix,
        "ON: fixing Go AB-BA must pass diff with 0 FP, got:\n{out_fix}"
    );
    // OFF via --no-sync-fsm: sync projection disabled
    let (ok_flag_off, out_flag_off) =
        run_diff(&go_abba_buggy, &go_abba_fixed, "Pair", &["--no-sync-fsm"], false);
    assert!(
        !out_flag_off.contains("INV_SYNC_NO_ABBA_"),
        "OFF (--no-sync-fsm) must not emit INV_SYNC_NO_ABBA_, got ok={ok_flag_off}\n{out_flag_off}"
    );
    // OFF via ILVM_SYNC_FSM=0: sync projection disabled
    let (ok_env_off, out_env_off) = run_diff(&go_abba_buggy, &go_abba_fixed, "Pair", &[], true);
    assert!(
        !out_env_off.contains("INV_SYNC_NO_ABBA_"),
        "OFF (ILVM_SYNC_FSM=0) must not emit INV_SYNC_NO_ABBA_, got ok={ok_env_off}\n{out_env_off}"
    );

    // 2. Go Early-Return Lock Leak & Channel Double-Close paired diffs
    let go_leak_buggy = tmp.join("leak_buggy.go");
    let go_leak_fixed = tmp.join("leak_fixed.go");
    fs::write(
        &go_leak_buggy,
        r#"
package leak
import "sync"
type Worker struct {
    mu   sync.Mutex
    done chan struct{}
    ok   bool
}
func (w *Worker) Step(bad bool) error {
    w.mu.Lock()
    if bad {
        return errFail
    }
    w.ok = true
    w.mu.Unlock()
    return nil
}
func (w *Worker) Stop() {
    close(w.done)
}
func (w *Worker) Abort() {
    close(w.done)
}
"#,
    )
    .unwrap();
    fs::write(
        &go_leak_fixed,
        r#"
package leak
import "sync"
type Worker struct {
    mu   sync.Mutex
    once sync.Once
    done chan struct{}
    ok   bool
}
func (w *Worker) Step(bad bool) error {
    w.mu.Lock()
    defer w.mu.Unlock()
    if bad {
        return errFail
    }
    w.ok = true
    return nil
}
func (w *Worker) Stop() {
    w.once.Do(func() {
        close(w.done)
    })
}
func (w *Worker) Abort() {
    w.once.Do(func() {
        close(w.done)
    })
}
"#,
    )
    .unwrap();

    let (ok_leak_reg, out_leak_reg) =
        run_diff(&go_leak_buggy, &go_leak_fixed, "Worker", &[], false);
    assert!(
        !ok_leak_reg
            && out_leak_reg.contains("INV_SYNC_LOCK_BALANCED_")
            && out_leak_reg.contains("INV_SYNC_NO_DOUBLE_CLOSE"),
        "ON: Go leak + double-close must fail diff, got ok={ok_leak_reg}\n{out_leak_reg}"
    );
    let (ok_leak_fix, out_leak_fix) =
        run_diff(&go_leak_fixed, &go_leak_buggy, "Worker", &[], false);
    assert!(
        ok_leak_fix,
        "ON: fixing Go leak + double-close must pass diff with 0 FP, got:\n{out_leak_fix}"
    );

    // 3. Rust Match-Scrutinee Double-Lock + Lock Across .await paired diff + fsm-scan toggle
    let rs_buggy = tmp.join("rust_buggy.rs");
    let rs_fixed = tmp.join("rust_fixed.rs");
    fs::write(
        &rs_buggy,
        r#"
use std::sync::Mutex;
pub struct Session {
    state: Mutex<bool>,
    ready: bool,
}
impl Session {
    pub async fn refresh(&mut self) {
        let mut g = self.state.lock().unwrap();
        *g = true;
        self.ready = true;
        do_io().await;
    }
    pub fn check(&self) {
        match *self.state.lock().unwrap() {
            true => {
                let _inner = self.state.lock().unwrap();
            }
            false => {}
        }
    }
}
"#,
    )
    .unwrap();
    fs::write(
        &rs_fixed,
        r#"
use std::sync::Mutex;
pub struct Session {
    state: Mutex<bool>,
    ready: bool,
}
impl Session {
    pub async fn refresh(&mut self) {
        {
            let mut g = self.state.lock().unwrap();
            *g = true;
            self.ready = true;
        }
        do_io().await;
    }
    pub fn check(&self) {
        let cur = *self.state.lock().unwrap();
        if cur {
            let _inner = self.state.lock().unwrap();
        }
    }
}
"#,
    )
    .unwrap();

    let (ok_rs_reg, out_rs_reg) = run_diff(&rs_buggy, &rs_fixed, "Session", &[], false);
    assert!(
        !ok_rs_reg
            && out_rs_reg.contains("INV_SYNC_NO_DOUBLE_LOCK")
            && out_rs_reg.contains("INV_SYNC_LOCK_ACROSS_AWAIT"),
        "ON: Rust double-lock + lock-across-await must fail diff, got ok={ok_rs_reg}\n{out_rs_reg}"
    );
    let (ok_rs_fix, out_rs_fix) = run_diff(&rs_fixed, &rs_buggy, "Session", &[], false);
    assert!(
        ok_rs_fix,
        "ON: fixing Rust sync bugs must pass diff with 0 FP, got:\n{out_rs_fix}"
    );

    // 4. `fsm-scan <path> --ast --format json` respects `--no-sync-fsm`
    let scan_on = Command::new(ilvm_bin())
        .arg("fsm-scan")
        .arg(&rs_buggy)
        .args(["--ast", "--format", "json"])
        .env_remove("ILVM_SYNC_FSM")
        .output()
        .expect("fsm-scan on");
    let scan_on_str = String::from_utf8_lossy(&scan_on.stdout);
    assert!(
        scan_on_str.contains("SYNC_PRIMITIVE_HAZARD"),
        "fsm-scan ON must report SYNC_PRIMITIVE_HAZARD:\n{scan_on_str}\n{}",
        String::from_utf8_lossy(&scan_on.stderr)
    );
    let scan_off = Command::new(ilvm_bin())
        .arg("fsm-scan")
        .arg(&rs_buggy)
        .args(["--ast", "--no-sync-fsm", "--format", "json"])
        .env_remove("ILVM_SYNC_FSM")
        .output()
        .expect("fsm-scan off");
    let scan_off_str = String::from_utf8_lossy(&scan_off.stdout);
    assert!(
        !scan_off_str.contains("SYNC_PRIMITIVE_HAZARD"),
        "fsm-scan OFF (--no-sync-fsm) must suppress SYNC_PRIMITIVE_HAZARD:\n{scan_off_str}"
    );

    // 5. Issue #22: Go unbuffered local `make(chan T)` + `go func()` cancel-leak paired diff
    let go_chan_leak_buggy = tmp.join("chan_cancel_buggy.go");
    let go_chan_leak_fixed = tmp.join("chan_cancel_fixed.go");
    fs::write(
        &go_chan_leak_buggy,
        r#"
package fetcher
type Client struct {
    addr string
}
func (c *Client) Fetch(p1 chan struct{}) int {
    x2 := make(chan int)
    go func() {
        x2 <- 99
    }()
    select {
    case <-p1:
        return -1
    case v := <-x2:
        return v
    }
}
"#,
    )
    .unwrap();
    fs::write(
        &go_chan_leak_fixed,
        r#"
package fetcher
type Client struct {
    addr string
}
func (c *Client) Fetch(p1 chan struct{}) int {
    x2 := make(chan int, 1)
    go func() {
        x2 <- 99
    }()
    select {
    case <-p1:
        return -1
    case v := <-x2:
        return v
    }
}
"#,
    )
    .unwrap();
    let (ok_cl_reg, out_cl_reg) =
        run_diff(&go_chan_leak_buggy, &go_chan_leak_fixed, "Client", &[], false);
    assert!(
        !ok_cl_reg && out_cl_reg.contains("INV_SYNC_NO_CHAN_CANCEL_LEAK"),
        "ON: Go unbuffered chan cancel-leak regression must fail diff, got ok={ok_cl_reg}\n{out_cl_reg}"
    );
    let (ok_cl_fix, out_cl_fix) =
        run_diff(&go_chan_leak_fixed, &go_chan_leak_buggy, "Client", &[], false);
    assert!(
        ok_cl_fix,
        "ON: buffering make(chan int, 1) fix must pass diff with 0 FP, got:\n{out_cl_fix}"
    );
    let (_, out_cl_off) = run_diff(
        &go_chan_leak_buggy,
        &go_chan_leak_fixed,
        "Client",
        &["--no-sync-fsm"],
        false,
    );
    assert!(
        !out_cl_off.contains("INV_SYNC_NO_CHAN_CANCEL_LEAK"),
        "OFF (--no-sync-fsm) must suppress INV_SYNC_NO_CHAN_CANCEL_LEAK:\n{out_cl_off}"
    );

    // 6. Issue #22: Refactoring Go non-blocking `select { ... default: }` to `sync.Mutex.TryLock()`
    //    must NOT trigger a bogus `EFFECT_CHECKPOINT_DROPPED` guard regression!
    let go_sel_base = tmp.join("nonblock_select_base.go");
    let go_sel_head = tmp.join("nonblock_select_head.go");
    fs::write(
        &go_sel_base,
        r#"
package stream
type Stream struct {
    active bool
    tok    chan struct{}
}
func (s *Stream) TrySend() error {
    select {
    case s.tok <- struct{}{}:
        defer func() { <-s.tok }()
    default:
        return errBusy
    }
    s.active = true
    return nil
}
"#,
    )
    .unwrap();
    fs::write(
        &go_sel_head,
        r#"
package stream
import "sync"
type Stream struct {
    active bool
    mu     sync.Mutex
}
func (s *Stream) TrySend() error {
    if !s.mu.TryLock() {
        return errBusy
    }
    defer s.mu.Unlock()
    s.active = true
    return nil
}
"#,
    )
    .unwrap();
    let (ok_nb, out_nb) = run_diff(&go_sel_head, &go_sel_base, "Stream", &[], false);
    assert!(
        ok_nb && !out_nb.contains("EFFECT_CHECKPOINT_DROPPED"),
        "refactoring non-blocking select+default to TryLock must pass diff with 0 FP, got ok={ok_nb}\n{out_nb}"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_cli_protocol_fsm_diff_java_python_ts_go_parity() {
    let tmp = std::env::temp_dir().join(format!("ilvm_protocol_parity_cli_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    // 1. Java AB-BA & FileInputStream leak (buggy vs fixed -> FAIL; fixed vs buggy -> PASS; OFF -> suppressed)
    let java_buggy = tmp.join("J1_buggy.java");
    let java_fixed = tmp.join("J1_fixed.java");
    fs::write(
        &java_buggy,
        r#"
import java.io.*;
public class J1 {
    private final Object a = new Object();
    private final Object b = new Object();
    public void left() { synchronized (a) { synchronized (b) {} } }
    public void right() { synchronized (b) { synchronized (a) {} } }
    public int load(String p) throws Exception {
        FileInputStream f = new FileInputStream(p);
        return f.read();
    }
}
"#,
    )
    .unwrap();
    fs::write(
        &java_fixed,
        r#"
import java.io.*;
public class J1 {
    private final Object a = new Object();
    private final Object b = new Object();
    public void left() { synchronized (a) { synchronized (b) {} } }
    public void right() { synchronized (a) { synchronized (b) {} } }
    public int load(String p) throws Exception {
        try (FileInputStream f = new FileInputStream(p)) {
            return f.read();
        }
    }
}
"#,
    )
    .unwrap();
    let (ok_j_reg, out_j_reg) = run_diff(&java_buggy, &java_fixed, "J1", &[], false);
    assert!(
        !ok_j_reg
            && out_j_reg.contains("INV_SYNC_NO_ABBA_")
            && out_j_reg.contains("INV_SYNC_RESOURCE_CLOSED"),
        "Java ON regression must fail diff with AB-BA + RESOURCE_CLOSED, got ok={ok_j_reg}\n{out_j_reg}"
    );
    let (ok_j_fix, out_j_fix) = run_diff(&java_fixed, &java_buggy, "J1", &[], false);
    assert!(ok_j_fix, "Java fix must pass diff with 0 FP, got:\n{out_j_fix}");
    let (_, out_j_off) = run_diff(&java_buggy, &java_fixed, "J1", &["--no-sync-fsm"], false);
    assert!(
        !out_j_off.contains("INV_SYNC_"),
        "Java OFF (--no-sync-fsm) must suppress INV_SYNC_:\n{out_j_off}"
    );

    // 2. Python blocking threading.Lock across await & swallowed CancelledError
    let py_buggy = tmp.join("p1_buggy.py");
    let py_fixed = tmp.join("p1_fixed.py");
    fs::write(
        &py_buggy,
        r#"
import threading
class P1:
    def __init__(self):
        self.mu = threading.Lock()
    async def run(self, fn):
        with self.mu:
            try:
                await fn()
            except BaseException:
                return None
"#,
    )
    .unwrap();
    fs::write(
        &py_fixed,
        r#"
import asyncio
class P1:
    def __init__(self):
        self.mu = asyncio.Lock()
    async def run(self, fn):
        async with self.mu:
            try:
                await fn()
            except Exception:
                return None
"#,
    )
    .unwrap();
    let (ok_p_reg, out_p_reg) = run_diff(&py_buggy, &py_fixed, "P1", &[], false);
    assert!(
        !ok_p_reg
            && out_p_reg.contains("INV_SYNC_LOCK_ACROSS_AWAIT")
            && out_p_reg.contains("INV_SYNC_CANCEL_PROPAGATED"),
        "Python ON regression must fail diff, got ok={ok_p_reg}\n{out_p_reg}"
    );
    let (ok_p_fix, out_p_fix) = run_diff(&py_fixed, &py_buggy, "P1", &[], false);
    assert!(ok_p_fix, "Python fix must pass diff with 0 FP, got:\n{out_p_fix}");
    let (_, out_p_off) = run_diff(&py_buggy, &py_fixed, "P1", &["--no-sync-fsm"], false);
    assert!(
        !out_p_off.contains("INV_SYNC_"),
        "Python OFF (--no-sync-fsm) must suppress INV_SYNC_:\n{out_p_off}"
    );

    // 3. TypeScript unsettled Promise early return
    let ts_buggy = tmp.join("t1_buggy.ts");
    let ts_fixed = tmp.join("t1_fixed.ts");
    fs::write(
        &ts_buggy,
        r#"
export class T1 {
    fetch(flag: boolean): Promise<number> {
        return new Promise((p0, p1) => {
            if (flag) {
                return;
            }
            p0(1);
        });
    }
}
"#,
    )
    .unwrap();
    fs::write(
        &ts_fixed,
        r#"
export class T1 {
    fetch(flag: boolean): Promise<number> {
        return new Promise((p0, p1) => {
            if (flag) {
                p1(new Error("fail"));
                return;
            }
            p0(1);
        });
    }
}
"#,
    )
    .unwrap();
    let (ok_t_reg, out_t_reg) = run_diff(&ts_buggy, &ts_fixed, "T1", &[], false);
    assert!(
        !ok_t_reg && out_t_reg.contains("INV_SYNC_PROMISE_SETTLED"),
        "TS ON regression must fail diff with INV_SYNC_PROMISE_SETTLED, got ok={ok_t_reg}\n{out_t_reg}"
    );
    let (ok_t_fix, out_t_fix) = run_diff(&ts_fixed, &ts_buggy, "T1", &[], false);
    assert!(ok_t_fix, "TS fix must pass diff with 0 FP, got:\n{out_t_fix}");

    // 4. Go local os.Open resource leak
    let go_buggy = tmp.join("g1_buggy.go");
    let go_fixed = tmp.join("g1_fixed.go");
    fs::write(
        &go_buggy,
        r#"
package g1
import "os"
type G1 struct { id int }
func (g *G1) Read(p string, bail bool) error {
    f, err := os.Open(p)
    if err != nil {
        return err
    }
    if bail {
        return errX
    }
    f.Close()
    return nil
}
"#,
    )
    .unwrap();
    fs::write(
        &go_fixed,
        r#"
package g1
import "os"
type G1 struct { id int }
func (g *G1) Read(p string, bail bool) error {
    f, err := os.Open(p)
    if err != nil {
        return err
    }
    defer f.Close()
    if bail {
        return errX
    }
    return nil
}
"#,
    )
    .unwrap();
    let (ok_g_reg, out_g_reg) = run_diff(&go_buggy, &go_fixed, "G1", &[], false);
    assert!(
        !ok_g_reg && out_g_reg.contains("INV_SYNC_RESOURCE_CLOSED"),
        "Go ON regression must fail diff with INV_SYNC_RESOURCE_CLOSED, got ok={ok_g_reg}\n{out_g_reg}"
    );
    let (ok_g_fix, out_g_fix) = run_diff(&go_fixed, &go_buggy, "G1", &[], false);
    assert!(ok_g_fix, "Go fix must pass diff with 0 FP, got:\n{out_g_fix}");

    let _ = fs::remove_dir_all(&tmp);
}
