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
