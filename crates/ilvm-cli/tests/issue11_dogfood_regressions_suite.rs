//! Regression tests for Issue #11 production downstream dogfooding fixes:
//! 1. Rust `InMemoryPort::execute` recursive `Stmt::If` inside `effect ... apply { ... }`
//! 2. Local variable bound to enum-returning `if` expression passed as effect argument
//! 3. Composite `--emit rust,harness` CLI target dispatch
//! 4. Changed-file-scoped workspace extraction (`extract_stateful_fsms_for_files_with_options`)
//!    preserving cross-file enum resolution
//! 5. Structural split-half (duplex) latch demotion eliminating false positives on independent
//!    read/write half-close latches while preserving single-latch and full-close teardown recall
//! 6. `--format seam` rendering actionable `### New Violations` even when `contract_diffs` is empty

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use ilvm_scan::extract::{
    extract_all_stateful_fsms_with_options, extract_stateful_fsms_for_files_with_options,
};
use ilvm_scan::model::ScanOptions;

fn ilvm_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ilvm")
}

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ilvm_issue11_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn test_issue11_in_memory_port_apply_if_enum_local_and_composite_emit_harness() {
    let dir = fresh_temp_dir("codegen_harness");
    let spec_path = dir.join("window_wal.ilvm");
    let out_dir = dir.join("out");

    let spec = r#"
module window_wal version 1

type WindowMode = enum { Small, Large }

state WindowWal {
  epoch: u64 = 1,
  committed: u64 = 0,
  mode: WindowMode = Small,
  gap_detected: bool = false,
}

effects {
  mutating apply_write(req_epoch: u64, next_mode: WindowMode) -> ()
    apply {
      if req_epoch == epoch {
        committed = committed + 1;
        mode = next_mode;
      } else {
        gap_detected = true;
      }
    };
}

invariant INV_NO_GAP "Writes never advance with a stale epoch" {
  !gap_detected
}

flow write_step(use_large: bool)
  requires committed < 2
{
  let chosen = if use_large { Large } else { Small };
  @commit
  perform apply_write(epoch, chosen) on {
    Rejected | Ambiguous => {
      return Err("retry");
    }
  };
  return Ok();
}
"#;
    fs::write(&spec_path, spec).expect("write spec");

    let output = Command::new(ilvm_bin())
        .args([
            "build",
            spec_path.to_str().unwrap(),
            "--layout",
            "fvdd",
            "--emit",
            "rust,harness",
            "--run",
            "--out",
            out_dir.to_str().unwrap(),
        ])
        .output()
        .expect("run ilvm build --emit rust,harness --run");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "expected composite --emit rust,harness --run to pass.\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("ILVM_TEST_HARNESS_OK"),
        "expected compiled harness output ILVM_TEST_HARNESS_OK.\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_issue11_scoped_diff_extraction_preserves_cross_file_enum_resolution() {
    let types_rs = r#"
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    Idle,
    Running,
    Done,
}
"#;
    let changed_rs = r#"
use crate::types::Phase;

pub struct Worker {
    phase: Phase,
    active: bool,
    handle: Option<u64>,
    timer: Option<u64>,
    closed: bool,
}

impl Worker {
    pub fn start(&mut self) {
        if self.closed {
            return;
        }
        self.phase = Phase::Running;
        self.active = true;
        self.handle = Some(1);
        self.timer = Some(2);
    }

    pub fn close(&mut self) {
        self.closed = true;
        self.active = false;
        self.phase = Phase::Done;
        self.handle = None;
        self.timer = None;
    }
}
"#;
    let untouched_rs = r#"
pub struct OtherMachine {
    active: bool,
    closed: bool,
    slot: Option<u64>,
    timer: Option<u64>,
}

impl OtherMachine {
    pub fn arm(&mut self) {
        if self.closed {
            return;
        }
        self.active = true;
        self.slot = Some(42);
        self.timer = Some(7);
    }
    pub fn close(&mut self) {
        self.closed = true;
        self.active = false;
        self.slot = None;
        self.timer = None;
    }
}
"#;
    let workspace = [
        ("src/types.rs", types_rs),
        ("src/changed.rs", changed_rs),
        ("src/untouched.rs", untouched_rs),
    ];

    let full = extract_all_stateful_fsms_with_options(workspace, ScanOptions::default());
    let mut targets = BTreeSet::new();
    targets.insert("src/changed.rs".to_string());
    let scoped = extract_stateful_fsms_for_files_with_options(
        workspace,
        Some(&targets),
        ScanOptions::default(),
    );

    assert_eq!(
        scoped.len(),
        1,
        "scoped extraction should only return changed file FSM"
    );
    assert_eq!(scoped[0].type_name, "Worker");

    let full_worker = full
        .iter()
        .find(|f| f.type_name == "Worker")
        .expect("Worker in full extraction");
    assert!(
        full.len() >= 2,
        "full extraction should discover both Worker and OtherMachine (got {})",
        full.len()
    );
    assert!(
        scoped[0].ilvm_source.contains("Running") && scoped[0].ilvm_source.contains("Done"),
        "scoped extraction must resolve cross-file enum Phase variants from src/types.rs:\n{}",
        scoped[0].ilvm_source
    );
    assert_eq!(
        scoped[0].ilvm_source, full_worker.ilvm_source,
        "scoped extraction must resolve cross-file enum Phase identically to full workspace extraction"
    );
}

#[test]
fn test_issue11_half_duplex_disjoint_latch_zero_fp_and_full_teardown_recall() {
    let dir = fresh_temp_dir("duplex_latch");
    let duplex_ok = dir.join("duplex_ok.rs");
    let single_bug = dir.join("single_bug.rs");

    // Full-duplex stream with independent read_closed and write_closed latches:
    // closing only the read half leaves the write half legitimately live.
    let duplex_src = r#"
pub struct DuplexStream {
    read_closed: bool,
    write_closed: bool,
    read_wait: Option<u64>,
    write_wait: Option<u64>,
}

impl DuplexStream {
    pub fn finish_read_half(&mut self) {
        if !self.read_closed {
            self.read_closed = true;
            self.read_wait = None;
        }
    }

    pub fn finish_write_half(&mut self) {
        if !self.write_closed {
            self.write_closed = true;
            self.write_wait = None;
        }
    }

    pub fn poll_read(&mut self, ready: bool) {
        if self.read_closed {
            return;
        }
        if ready {
            self.read_wait = Some(1);
        }
    }

    pub fn poll_write(&mut self, ready: bool, err: bool) {
        if self.write_closed || err {
            return;
        }
        if ready {
            self.write_wait = Some(2);
        }
    }
}
"#;

    // Single-latch struct whose teardown omits releasing its resource MUST still be caught.
    let single_bug_src = r#"
pub struct LeakyClient {
    closed: bool,
    conn: Option<u64>,
}

impl LeakyClient {
    pub fn open(&mut self) {
        if self.closed {
            return;
        }
        self.conn = Some(7);
    }

    pub fn close(&mut self) {
        self.closed = true;
        // BUG: forgets `self.conn = None;`
    }
}
"#;
    fs::write(&duplex_ok, duplex_src).expect("write duplex_ok.rs");
    fs::write(&single_bug, single_bug_src).expect("write single_bug.rs");

    let out_duplex = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            duplex_ok.to_str().unwrap(),
            "--type",
            "DuplexStream",
        ])
        .output()
        .expect("run fsm-check on DuplexStream");
    let dup_stdout = String::from_utf8_lossy(&out_duplex.stdout);
    assert!(
        out_duplex.status.success(),
        "half-duplex stream should have 0 false-positive teardown violations.\nstdout:\n{dup_stdout}"
    );
    assert!(
        !dup_stdout.contains("INV_TEARDOWN_CLEAN") && !dup_stdout.contains("TERMINAL_RESURRECTION"),
        "half-duplex stream must not emit INV_TEARDOWN_CLEAN or TERMINAL_RESURRECTION.\nstdout:\n{dup_stdout}"
    );

    let out_bug = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            single_bug.to_str().unwrap(),
            "--type",
            "LeakyClient",
        ])
        .output()
        .expect("run fsm-check on LeakyClient");
    let bug_stdout = String::from_utf8_lossy(&out_bug.stdout);
    assert!(
        !out_bug.status.success() && bug_stdout.contains("INV_TEARDOWN_CLEAN"),
        "single-latch leaky teardown must still be caught (zero recall regression).\nstdout:\n{bug_stdout}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_issue11_seam_review_card_lists_new_violations_for_newly_added_type() {
    let dir = fresh_temp_dir("seam_new_viols");
    let src_dir = dir.join("src");
    fs::create_dir_all(&src_dir).expect("mkdir src");

    let run_git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(&dir)
            .args(args)
            .env("GIT_AUTHOR_NAME", "ILVM Test")
            .env("GIT_AUTHOR_EMAIL", "test@ilvm.local")
            .env("GIT_COMMITTER_NAME", "ILVM Test")
            .env("GIT_COMMITTER_EMAIL", "test@ilvm.local")
            .output()
            .expect("git command");
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
    };

    run_git(&["init", "-q"]);
    fs::write(src_dir.join("lib.rs"), "pub fn base() -> u32 { 1 }\n").expect("write base lib.rs");
    run_git(&["add", "."]);
    run_git(&["commit", "-q", "-m", "base"]);

    let leaky_rs = r#"
pub struct NewlyAddedLeaky {
    active: bool,
    closed: bool,
    lease: Option<u64>,
    timer: Option<u64>,
}

impl NewlyAddedLeaky {
    pub fn acquire(&mut self) {
        if self.closed {
            return;
        }
        self.active = true;
        self.lease = Some(1);
        self.timer = Some(2);
    }

    pub fn close(&mut self) {
        self.closed = true;
        self.active = false;
        self.timer = None;
        // BUG: omits releasing `self.lease`
    }
}
"#;
    fs::write(src_dir.join("leaky.rs"), leaky_rs).expect("write leaky.rs");
    run_git(&["add", "."]);
    run_git(&["commit", "-q", "-m", "add leaky struct"]);

    let out = Command::new(ilvm_bin())
        .current_dir(&dir)
        .args(["diff", "src", "--base", "HEAD~1", "--format", "seam"])
        .output()
        .expect("run ilvm diff --format seam");

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success(),
        "newly added leaky struct should block seam PR gate.\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("BLOCKED")
            && stdout.contains("### New Violations")
            && stdout.contains("NewlyAddedLeaky")
            && stdout.contains("INV_TEARDOWN_CLEAN"),
        "seam review card must list newly added violations explicitly.\nstdout:\n{stdout}"
    );

    let _ = fs::remove_dir_all(&dir);
}
