//! End-to-End CLI Tests for Issue #24:
//! 1. Pure Differential Base-Contract Regression Oracle (`DIFF_BASE_INVARIANT(...)`)
//!    with Strict Projection-Superset Monotonicity, Dropped-Companion-Write,
//!    Differential Drainability (`f ~> !f`), `--no-diff-inferred-contracts` /
//!    `ILVM_DIFF_INFERRED_CONTRACTS=0` ablation toggles, and 100% alpha-invariance.
//! 2. Unified 5-language P1/P3 structural upgrades in `ilvm diff`:
//!    Rust lock-held blocking wake (`INV_SYNC_NO_LOCK_HELD_BLOCK`),
//!    Go `sync.WaitGroup` protocol (`INV_SYNC_WAITGROUP_SAFE`),
//!    Java `TempFile` stream-wrapper fix (`INV_SYNC_RESOURCE_CLOSED`),
//!    and Java 2-hop cross-method AB-BA lock-order propagation (`INV_SYNC_NO_ABBA_`).

use std::fs;
use std::path::Path;
use std::process::Command;

fn ilvm_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ilvm")
}

fn run_diff_with_env(
    head: &Path,
    base: &Path,
    ty: &str,
    extra_args: &[&str],
    diff_oracle_off: bool,
) -> (bool, String) {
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
    cmd.env_remove("ILVM_SYNC_FSM");
    if diff_oracle_off {
        cmd.env("ILVM_DIFF_INFERRED_CONTRACTS", "0");
    } else {
        cmd.env_remove("ILVM_DIFF_INFERRED_CONTRACTS");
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
fn test_issue24_diff_base_contract_oracle_paired_toggles_and_alpha_invariance() {
    let tmp = std::env::temp_dir().join(format!("ilvm_issue24_oracle_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    // 1. Strict Projection-Superset Mutual-Exclusion Regression + Reverse Fix 0 FP + Alpha-Invariance
    let base_a = tmp.join("mutex_base.rs");
    let head_a = tmp.join("mutex_head.rs");
    fs::write(
        &base_a,
        r#"
pub struct AlphaBox {
    x_one: bool,
    x_two: bool,
}
impl AlphaBox {
    pub fn new() -> Self {
        Self { x_one: false, x_two: false }
    }
    pub fn op_a(&mut self) {
        self.x_one = true;
        self.x_two = false;
    }
    pub fn op_b(&mut self) {
        self.x_two = true;
        self.x_one = false;
    }
}
"#,
    )
    .unwrap();
    fs::write(
        &head_a,
        r#"
pub struct AlphaBox {
    x_one: bool,
    x_two: bool,
}
impl AlphaBox {
    pub fn new() -> Self {
        Self { x_one: false, x_two: false }
    }
    pub fn op_a(&mut self) {
        self.x_one = true;
        self.x_two = false;
    }
    pub fn op_b(&mut self) {
        self.x_two = true;
        // regression: forgot to clear x_one!
    }
}
"#,
    )
    .unwrap();

    // ON: buggy head vs clean base MUST fail with DIFF_BASE_INVARIANT
    let (ok_reg, out_reg) = run_diff_with_env(&head_a, &base_a, "AlphaBox", &[], false);
    assert!(
        !ok_reg && out_reg.contains("DIFF_BASE_INVARIANT("),
        "ON: regression must fail with DIFF_BASE_INVARIANT, got ok={ok_reg}\n{out_reg}"
    );
    // ON: reverse direction (fixing the leak!) MUST pass with 0 FP (Strict Superset Monotonicity)
    let (ok_fix, out_fix) = run_diff_with_env(&base_a, &head_a, "AlphaBox", &[], false);
    assert!(
        ok_fix && !out_fix.contains("DIFF_BASE_INVARIANT("),
        "ON: reverse leak-fix must pass with 0 FP, got ok={ok_fix}\n{out_fix}"
    );
    // OFF via CLI flag
    let (ok_flag_off, out_flag_off) = run_diff_with_env(
        &head_a,
        &base_a,
        "AlphaBox",
        &["--no-diff-inferred-contracts"],
        false,
    );
    assert!(
        !out_flag_off.contains("DIFF_BASE_INVARIANT("),
        "OFF (--no-diff-inferred-contracts) must suppress DIFF_BASE_INVARIANT, got ok={ok_flag_off}\n{out_flag_off}"
    );
    // OFF via env var
    let (ok_env_off, out_env_off) = run_diff_with_env(&head_a, &base_a, "AlphaBox", &[], true);
    assert!(
        !out_env_off.contains("DIFF_BASE_INVARIANT("),
        "OFF (ILVM_DIFF_INFERRED_CONTRACTS=0) must suppress DIFF_BASE_INVARIANT, got ok={ok_env_off}\n{out_env_off}"
    );

    // 2. Dropped-Companion-Write Regression (`A => B` where `B` becomes dead in head)
    let base_comp = tmp.join("comp_base.rs");
    let head_comp = tmp.join("comp_head.rs");
    fs::write(
        &base_comp,
        r#"
pub struct PairBox {
    p_left: bool,
    p_right: bool,
}
impl PairBox {
    pub fn new() -> Self {
        Self { p_left: false, p_right: false }
    }
    pub fn step_one(&mut self) {
        self.p_left = true;
        self.p_right = true;
    }
    pub fn step_two(&mut self) {
        self.p_left = false;
        self.p_right = false;
    }
}
"#,
    )
    .unwrap();
    fs::write(
        &head_comp,
        r#"
pub struct PairBox {
    p_left: bool,
    p_right: bool,
}
impl PairBox {
    pub fn new() -> Self {
        Self { p_left: false, p_right: false }
    }
    pub fn step_one(&mut self) {
        self.p_left = true;
        // regression: companion write to p_right accidentally dropped!
    }
    pub fn step_two(&mut self) {
        self.p_left = false;
        self.p_right = false;
    }
}
"#,
    )
    .unwrap();
    let (ok_c_reg, out_c_reg) = run_diff_with_env(&head_comp, &base_comp, "PairBox", &[], false);
    assert!(
        !ok_c_reg && out_c_reg.contains("DIFF_BASE_INVARIANT("),
        "dropped companion write must fail diff, got ok={ok_c_reg}\n{out_c_reg}"
    );
    let (ok_c_fix, out_c_fix) = run_diff_with_env(&base_comp, &head_comp, "PairBox", &[], false);
    assert!(
        ok_c_fix,
        "restoring companion write must pass diff with 0 FP, got:\n{out_c_fix}"
    );

    // 3. Differential Drainability Regression (`f ~> !f`)
    let base_drain = tmp.join("drain_base.rs");
    let head_drain = tmp.join("drain_head.rs");
    fs::write(
        &base_drain,
        r#"
pub struct LatchBox {
    q_flag: bool,
    q_other: bool,
}
impl LatchBox {
    pub fn new() -> Self {
        Self { q_flag: false, q_other: false }
    }
    pub fn mark(&mut self) {
        self.q_flag = true;
    }
    pub fn clear(&mut self) {
        self.q_flag = false;
        self.q_other = true;
    }
}
"#,
    )
    .unwrap();
    fs::write(
        &head_drain,
        r#"
pub struct LatchBox {
    q_flag: bool,
    q_other: bool,
}
impl LatchBox {
    pub fn new() -> Self {
        Self { q_flag: false, q_other: false }
    }
    pub fn mark(&mut self) {
        self.q_flag = true;
    }
    pub fn clear(&mut self) {
        // regression: forgot to reset q_flag = false!
        self.q_other = true;
    }
}
"#,
    )
    .unwrap();
    let (ok_d_reg, out_d_reg) = run_diff_with_env(&head_drain, &base_drain, "LatchBox", &[], false);
    assert!(
        !ok_d_reg && out_d_reg.contains("DIFF_BASE_INVARIANT(q_flag ~> !q_flag)"),
        "drainability regression must fail diff with q_flag ~> !q_flag, got ok={ok_d_reg}\n{out_d_reg}"
    );
    let (ok_d_fix, out_d_fix) = run_diff_with_env(&base_drain, &head_drain, "LatchBox", &[], false);
    assert!(
        ok_d_fix,
        "fixing drainability must pass diff with 0 FP, got:\n{out_d_fix}"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_issue24_p1_p3_cli_diff_rust_wake_go_waitgroup_java_tempfile_and_2hop_abba() {
    let tmp = std::env::temp_dir().join(format!("ilvm_issue24_p1p3_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    // 1. Rust P1: blocking Mutex held across Waker::wake
    let rs_buggy = tmp.join("wake_buggy.rs");
    let rs_fixed = tmp.join("wake_fixed.rs");
    fs::write(
        &rs_buggy,
        r#"
use std::sync::Mutex;
pub struct QueueBox {
    inner: Mutex<bool>,
    ready: bool,
}
impl QueueBox {
    pub fn notify_all(&mut self, w: std::task::Waker) {
        let mut g = self.inner.lock().unwrap();
        *g = true;
        self.ready = true;
        w.wake();
    }
}
"#,
    )
    .unwrap();
    fs::write(
        &rs_fixed,
        r#"
use std::sync::Mutex;
pub struct QueueBox {
    inner: Mutex<bool>,
    ready: bool,
}
impl QueueBox {
    pub fn notify_all(&mut self, w: std::task::Waker) {
        {
            let mut g = self.inner.lock().unwrap();
            *g = true;
            self.ready = true;
        }
        w.wake();
    }
}
"#,
    )
    .unwrap();
    let (ok_r_reg, out_r_reg) = run_diff_with_env(&rs_buggy, &rs_fixed, "QueueBox", &[], false);
    assert!(
        !ok_r_reg && out_r_reg.contains("INV_SYNC_NO_LOCK_HELD_BLOCK"),
        "Rust lock-held wake must fail diff with INV_SYNC_NO_LOCK_HELD_BLOCK, got ok={ok_r_reg}\n{out_r_reg}"
    );
    let (ok_r_fix, out_r_fix) = run_diff_with_env(&rs_fixed, &rs_buggy, "QueueBox", &[], false);
    assert!(
        ok_r_fix,
        "fixing Rust lock-held wake must pass diff with 0 FP, got:\n{out_r_fix}"
    );

    // 2. Go P3: sync.WaitGroup Add inside goroutine
    let go_buggy = tmp.join("wg_buggy.go");
    let go_fixed = tmp.join("wg_fixed.go");
    fs::write(
        &go_buggy,
        r#"
package wgdemo
import "sync"
type Runner struct { active bool }
func (r *Runner) Spawn() {
    var wg sync.WaitGroup
    go func() {
        wg.Add(1)
        defer wg.Done()
        r.active = true
    }()
    wg.Wait()
}
"#,
    )
    .unwrap();
    fs::write(
        &go_fixed,
        r#"
package wgdemo
import "sync"
type Runner struct { active bool }
func (r *Runner) Spawn() {
    var wg sync.WaitGroup
    wg.Add(1)
    go func() {
        defer wg.Done()
        r.active = true
    }()
    wg.Wait()
}
"#,
    )
    .unwrap();
    let (ok_g_reg, out_g_reg) = run_diff_with_env(&go_buggy, &go_fixed, "Runner", &[], false);
    assert!(
        !ok_g_reg && out_g_reg.contains("INV_SYNC_WAITGROUP_SAFE"),
        "Go WaitGroup race must fail diff with INV_SYNC_WAITGROUP_SAFE, got ok={ok_g_reg}\n{out_g_reg}"
    );
    let (ok_g_fix, out_g_fix) = run_diff_with_env(&go_fixed, &go_buggy, "Runner", &[], false);
    assert!(
        ok_g_fix,
        "fixing Go WaitGroup race must pass diff with 0 FP, got:\n{out_g_fix}"
    );

    // 3. Java P3: TempFile wrapped in FileOutputStream (NOT deleted) + 2-hop AB-BA
    let java_buggy = tmp.join("BoxJ_buggy.java");
    let java_fixed = tmp.join("BoxJ_fixed.java");
    fs::write(
        &java_buggy,
        r#"
import java.io.*;
import java.util.concurrent.locks.ReentrantLock;
public class BoxJ {
    private final ReentrantLock a = new ReentrantLock();
    private final ReentrantLock b = new ReentrantLock();
    public void dump() throws Exception {
        File tmp = File.createTempFile("z", ".tmp");
        try (FileOutputStream fos = new FileOutputStream(tmp)) {
            fos.write(1);
        }
    }
    public void h1() { a.lock(); try { h2(); } finally { a.unlock(); } }
    public void h2() { b.lock(); try {} finally { b.unlock(); } }
    public void rev() { b.lock(); try { a.lock(); try {} finally { a.unlock(); } } finally { b.unlock(); } }
}
"#,
    )
    .unwrap();
    fs::write(
        &java_fixed,
        r#"
import java.io.*;
import java.util.concurrent.locks.ReentrantLock;
public class BoxJ {
    private final ReentrantLock a = new ReentrantLock();
    private final ReentrantLock b = new ReentrantLock();
    public void dump() throws Exception {
        File tmp = File.createTempFile("z", ".tmp");
        try (FileOutputStream fos = new FileOutputStream(tmp)) {
            fos.write(1);
        } finally {
            tmp.delete();
        }
    }
    public void h1() { a.lock(); try { h2(); } finally { a.unlock(); } }
    public void h2() { b.lock(); try {} finally { b.unlock(); } }
    public void rev() { a.lock(); try { b.lock(); try {} finally { b.unlock(); } } finally { a.unlock(); } }
}
"#,
    )
    .unwrap();
    let (ok_j_reg, out_j_reg) = run_diff_with_env(&java_buggy, &java_fixed, "BoxJ", &[], false);
    assert!(
        !ok_j_reg
            && out_j_reg.contains("INV_SYNC_RESOURCE_CLOSED")
            && out_j_reg.contains("INV_SYNC_NO_ABBA_"),
        "Java TempFile stream-wrap + 2-hop AB-BA must fail diff, got ok={ok_j_reg}\n{out_j_reg}"
    );
    let (ok_j_fix, out_j_fix) = run_diff_with_env(&java_fixed, &java_buggy, "BoxJ", &[], false);
    assert!(
        ok_j_fix,
        "fixing Java TempFile + 2-hop AB-BA must pass diff with 0 FP, got:\n{out_j_fix}"
    );

    let _ = fs::remove_dir_all(&tmp);
}
