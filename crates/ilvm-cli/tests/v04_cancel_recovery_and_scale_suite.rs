//! End-to-End regression tests for:
//! 1. Strong formal Cancel-Recovery (`SF` Streett liveness, zero skipping) on `Mutex<Inner>`
//!    single-flight adoption (`get_or_insert_with`) + `@ilvm-eventually` + regression detection
//!    + `[PERMANENT BRICK]` classification on non-recoverable cancel bugs.
//! 2. Rust affine ownership (`mut self` / `self` consuming methods not returning `Self`) preventing
//!    false `TERMINAL_RESURRECTION` reports.
//! 3. `fsm-scan --ast` text-mode ordering prioritizing bug-class alerts over `IMPLICIT_FSM`.
//! 4. Single-pass cross-file Rust workspace indexing & isolated `proc-macro2` batches.

use std::fs;
use std::process::Command;

fn ilvm_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ilvm")
}

#[test]
fn test_single_flight_adoption_proven_sf_cancel_recovery_and_catches_regression() {
    let tmp = std::env::temp_dir().join(format!("ilvm_v04_cancel_rec_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    // 1. Legitimate single-flight adoption via `Mutex<Cache>` + `get_or_insert_with`
    let safe_rs = tmp.join("safe_grant.rs");
    fs::write(
        &safe_rs,
        r#"
use tokio::sync::Mutex;
use tokio::task::JoinHandle;

// @ilvm-invariant INV_PENDING_EXCLUDES_TOKEN: !(has_pending && has_token)
// @ilvm-eventually LIVE_USER_DRAIN: has_pending ~> !has_pending
struct Cache {
    token: Option<String>,
    pending: Option<JoinHandle<Option<String>>>,
}

pub struct JwtGrant {
    cache: Mutex<Cache>,
}

impl JwtGrant {
    pub async fn resolve_generation(&self, valid: bool) -> Option<String> {
        let mut cache = self.cache.lock().await;
        loop {
            if !valid {
                return None;
            }
            if let Some(tok) = &cache.token && !tok.is_empty() {
                return Some(tok.clone());
            }
            cache.token = None;
            let handle = cache.pending.get_or_insert_with(|| {
                tokio::spawn(async move { Some("tok".to_string()) })
            });
            let finished = handle.await;
            cache.pending = None;
            let Ok(Some(resolved)) = finished else {
                return None;
            };
            cache.token = Some(resolved.clone());
            return Some(resolved);
        }
    }
}
"#,
    )
    .expect("write safe_grant.rs");

    let safe_out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            safe_rs.to_str().unwrap(),
            "--type",
            "Cache",
            "--audit",
        ])
        .output()
        .expect("run fsm-check safe_grant");
    let safe_stdout = String::from_utf8_lossy(&safe_out.stdout);
    let safe_stderr = String::from_utf8_lossy(&safe_out.stderr);
    assert!(
        safe_out.status.success(),
        "single-flight adoption with SF recovery should pass!\nstdout:\n{safe_stdout}\nstderr:\n{safe_stderr}"
    );
    assert!(
        safe_stdout.contains("PROVEN: CANCEL_RECOVERABLE (strong)"),
        "expected explicit SF cancel-recovery proof!\nstdout:\n{safe_stdout}"
    );
    assert!(
        safe_stdout.contains("LIVE_USER_DRAIN"),
        "expected user @ilvm-eventually LIVE_USER_DRAIN proof!\nstdout:\n{safe_stdout}"
    );

    // 2. Regression: if someone breaks adoption by rejecting when `cache.pending.is_some()`,
    //    `LIVE_CANCEL_RECOVERY_HAS_PENDING` MUST FAIL with a formal Streett SF counterexample!
    let broken_rs = tmp.join("broken_grant.rs");
    fs::write(
        &broken_rs,
        r#"
use tokio::sync::Mutex;
use tokio::task::JoinHandle;

// @ilvm-invariant INV_PENDING_EXCLUDES_TOKEN: !(has_pending && has_token)
struct Cache {
    token: Option<String>,
    pending: Option<JoinHandle<Option<String>>>,
}

pub struct JwtGrant {
    cache: Mutex<Cache>,
}

impl JwtGrant {
    pub async fn resolve_generation(&self) -> Option<String> {
        let mut cache = self.cache.lock().await;
        if cache.pending.is_some() {
            return None;
        }
        cache.token = None;
        let handle = cache.pending.get_or_insert_with(|| {
            tokio::spawn(async move { Some("tok".to_string()) })
        });
        let finished = handle.await;
        cache.pending = None;
        let Ok(Some(resolved)) = finished else {
            return None;
        };
        cache.token = Some(resolved.clone());
        Some(resolved)
    }
}
"#,
    )
    .expect("write broken_grant.rs");

    let broken_out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            broken_rs.to_str().unwrap(),
            "--type",
            "Cache",
            "--audit",
        ])
        .output()
        .expect("run fsm-check broken_grant");
    let broken_stdout = String::from_utf8_lossy(&broken_out.stdout);
    assert!(
        !broken_out.status.success(),
        "broken adoption MUST fail formal SF cancel-recovery!\nstdout:\n{broken_stdout}"
    );
    assert!(
        broken_stdout.contains("LIVENESS_VIOLATION")
            && broken_stdout.contains("LIVE_CANCEL_RECOVERY_HAS_PENDING"),
        "expected LIVENESS_VIOLATION on LIVE_CANCEL_RECOVERY_HAS_PENDING!\nstdout:\n{broken_stdout}"
    );

    // 3. Permanent brick cancel bug (like ExecServerHandler / RealtimeConversationManager)
    //    must report `INV_CANCEL_SAFE_*` AND classify `[PERMANENT BRICK: ...]`.
    let brick_rs = tmp.join("brick_handler.rs");
    fs::write(
        &brick_rs,
        r#"
pub struct SessionHandler {
    closing: bool,
    connected: bool,
}

impl SessionHandler {
    pub fn new() -> Self {
        Self { closing: false, connected: false }
    }

    pub async fn reconnect(&mut self) -> Result<(), ()> {
        if self.closing {
            return Err(());
        }
        self.closing = true;
        self.connected = false;
        do_remote_reset().await;
        self.closing = false;
        self.connected = true;
        Ok(())
    }
}
"#,
    )
    .expect("write brick_handler.rs");

    let brick_out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            brick_rs.to_str().unwrap(),
            "--type",
            "SessionHandler",
            "--audit",
        ])
        .output()
        .expect("run fsm-check brick_handler");
    let brick_stdout = String::from_utf8_lossy(&brick_out.stdout);
    assert!(
        !brick_out.status.success(),
        "permanent brick must fail!\nstdout:\n{brick_stdout}"
    );
    assert!(
        brick_stdout.contains("INV_CANCEL_SAFE_CLOSING")
            && brick_stdout.contains("PERMANENT BRICK"),
        "expected INV_CANCEL_SAFE_CLOSING classified as PERMANENT BRICK!\nstdout:\n{brick_stdout}"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_rust_consuming_mut_self_prevents_false_terminal_resurrection() {
    let tmp = std::env::temp_dir().join(format!("ilvm_v04_consume_self_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    let proc_rs = tmp.join("attached.rs");
    fs::write(
        &proc_rs,
        r#"
pub struct AttachedHandle {
    stdin: Option<u32>,
    task: Option<u32>,
}

impl AttachedHandle {
    pub fn new() -> Self {
        Self { stdin: Some(1), task: Some(2) }
    }

    pub fn take_stdin(&mut self) -> Option<u32> {
        self.stdin.take()
    }

    pub async fn close(mut self) -> Result<(), ()> {
        self.stdin = None;
        wait_task().await;
        self.task = None;
        Ok(())
    }
}
"#,
    )
    .expect("write attached.rs");

    let out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            proc_rs.to_str().unwrap(),
            "--type",
            "AttachedHandle",
            "--audit",
        ])
        .output()
        .expect("run fsm-check attached");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        !stdout.contains("TERMINAL_RESURRECTION"),
        "consuming `mut self` must NOT falsely trigger TERMINAL_RESURRECTION!\nstdout:\n{stdout}"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_fsm_scan_prioritizes_bug_class_alerts_over_implicit_fsm() {
    let tmp = std::env::temp_dir().join(format!("ilvm_v04_scan_prio_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    // 30 benign IMPLICIT_FSM files starting with `aaa_`
    for i in 0..30 {
        let p = tmp.join(format!("aaa_state_{i:02}.rs"));
        fs::write(
            &p,
            format!(
                r#"
pub struct State{i} {{
    open: bool,
    ready: bool,
    closed: bool,
}}
impl State{i} {{
    pub fn start(&mut self) {{
        if !self.closed {{
            self.open = true;
            self.ready = true;
        }}
    }}
    pub fn stop(&mut self) {{
        if self.open {{
            self.open = false;
            self.ready = false;
            self.closed = true;
        }}
    }}
}}
"#
            ),
        )
        .expect("write benign state file");
    }

    // 1 real async cancel bug in `zzz_bug.rs` (alphabetically LAST!)
    fs::write(
        tmp.join("zzz_bug.rs"),
        r#"
pub struct ZzzBug {
    busy: bool,
    ready: bool,
}
impl ZzzBug {
    pub async fn run(&mut self) -> Result<(), ()> {
        if self.busy { return Err(()); }
        self.busy = true;
        work().await?;
        self.busy = false;
        self.ready = true;
        Ok(())
    }
}
"#,
    )
    .expect("write zzz_bug.rs");

    let out = Command::new(ilvm_bin())
        .args([
            "fsm-scan",
            tmp.to_str().unwrap(),
            "--ast",
            "--max-suspects",
            "5",
        ])
        .output()
        .expect("run fsm-scan");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("ASYNC_AWAIT_CANCEL_UNSAFE") && stdout.contains("zzz_bug.rs"),
        "bug-class alert must appear in top 5 ahead of IMPLICIT_FSM!\nstdout:\n{stdout}"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_large_workspace_cross_crate_enum_single_pass_no_span_overflow() {
    let tmp = std::env::temp_dir().join(format!("ilvm_v04_scale_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("crate_a")).expect("mkdir crate_a");
    fs::create_dir_all(tmp.join("crate_b")).expect("mkdir crate_b");

    fs::write(
        tmp.join("crate_a/types.rs"),
        r#"
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SharedPhase {
    Idle,
    Running,
    Stopped,
}
"#,
    )
    .expect("write crate_a/types.rs");

    for i in 0..50 {
        fs::write(
            tmp.join(format!("crate_b/worker_{i:02}.rs")),
            format!(
                r#"
use crate_a::types::SharedPhase;
pub struct Worker{i} {{
    phase: SharedPhase,
    has_job: bool,
}}
impl Worker{i} {{
    pub fn start(&mut self) {{
        if self.phase == SharedPhase::Idle {{
            self.phase = SharedPhase::Running;
            self.has_job = true;
        }}
    }}
    pub fn stop(&mut self) {{
        if self.phase == SharedPhase::Running {{
            self.phase = SharedPhase::Stopped;
            self.has_job = false;
        }}
    }}
}}
"#
            ),
        )
        .expect("write worker");
    }

    let out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            tmp.to_str().unwrap(),
            "--type",
            "Worker0",
            "--audit",
        ])
        .output()
        .expect("run fsm-check on multi-crate workspace");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "multi-crate enum resolution failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("SharedPhase") || stdout.contains("phase=Running"),
        "expected cross-crate enum SharedPhase to be resolved!\nstdout:\n{stdout}"
    );

    let _ = fs::remove_dir_all(&tmp);
}
