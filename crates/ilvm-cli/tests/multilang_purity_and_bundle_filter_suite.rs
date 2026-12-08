//! End-to-End CLI Tests for Multi-Language `--purity-check` (including Fail-Closed 0-File Gate)
//! and Build-Artifact / Minified Bundle Exclusion (`build-*`, `*.min.js`, `*.bundle.mjs`).

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(prefix: &str) -> PathBuf {
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "ilvm_ml_purity_{prefix}_{}_{}",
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
fn test_cli_multilang_purity_check_ts_pass_fail_and_fail_closed_empty() {
    // 1. Clean TS pure core -> exit 0
    let clean_dir = fresh_temp_dir("ts_clean");
    fs::write(
        clean_dir.join("state.ts"),
        r#"
import type { EventEmitter } from "node:events";

export type Phase = "idle" | "running" | "done";
export function nextPhase(p: Phase, tsMs: number): Phase {
  const _d = new Date(tsMs);
  if (p === "idle") return "running";
  return "done";
}
"#,
    )
    .unwrap();

    let out_ok = Command::new(ilvm_bin())
        .args(["check", clean_dir.to_str().unwrap(), "--purity-check"])
        .output()
        .expect("run ilvm check --purity-check");
    let stdout_ok = String::from_utf8_lossy(&out_ok.stdout);
    let stderr_ok = String::from_utf8_lossy(&out_ok.stderr);
    assert!(
        out_ok.status.success(),
        "clean TS core should pass --purity-check.\nstdout:\n{stdout_ok}\nstderr:\n{stderr_ok}"
    );
    assert!(
        stdout_ok.contains("OK purity-check: 0 forbidden impure constructs across 1 pure-core file(s)"),
        "expected OK summary, got:\n{stdout_ok}"
    );

    // 2. Impure TS file -> exit non-zero (both text and json)
    let dirty_dir = fresh_temp_dir("ts_dirty");
    fs::write(
        dirty_dir.join("impure.ts"),
        r#"
export async function tick() {
  const t = Date.now();
  await fetch("https://example.com/?t=" + t);
}
"#,
    )
    .unwrap();

    let out_bad = Command::new(ilvm_bin())
        .args([
            "check",
            dirty_dir.to_str().unwrap(),
            "--purity-check",
            "--format",
            "json",
        ])
        .output()
        .expect("run ilvm check --purity-check json");
    assert!(
        !out_bad.status.success(),
        "impure TS core MUST fail --purity-check"
    );
    let stdout_bad = String::from_utf8_lossy(&out_bad.stdout);
    assert!(
        stdout_bad.contains("\"core_files_scanned\":1")
            && stdout_bad.contains("wall_clock")
            && stdout_bad.contains("network_io"),
        "expected JSON purity violations, got:\n{stdout_bad}"
    );

    // 3. Empty directory -> MUST fail closed (exit non-zero, never silent PASS on 0 files!)
    let empty_dir = fresh_temp_dir("empty");
    let out_empty = Command::new(ilvm_bin())
        .args(["check", empty_dir.to_str().unwrap(), "--purity-check"])
        .output()
        .expect("run ilvm check --purity-check on empty dir");
    assert!(
        !out_empty.status.success(),
        "empty dir MUST fail closed on --purity-check"
    );
    let stderr_empty = String::from_utf8_lossy(&out_empty.stderr);
    assert!(
        stderr_empty.contains("fail-closed"),
        "expected fail-closed diagnostic, got:\n{stderr_empty}"
    );

    let _ = fs::remove_dir_all(&clean_dir);
    let _ = fs::remove_dir_all(&dirty_dir);
    let _ = fs::remove_dir_all(&empty_dir);
}

#[test]
fn test_cli_skips_build_prefix_dirs_and_minified_bundles() {
    let root = fresh_temp_dir("bundle_filter");
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("build-work-runner")).unwrap();
    fs::create_dir_all(root.join(".next")).unwrap();

    fs::write(
        root.join("src/machine.ts"),
        r#"
export class Machine {
  private open = false;
  private closed = false;
  start() { this.open = true; }
  stop() { this.open = false; this.closed = true; }
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("build-work-runner/index.mjs"),
        r#"
export class BundledNoise {
  a = false;
  b = false;
  run() { this.a = true; this.b = true; }
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/vendor.min.js"),
        r#"export class MinNoise { x = false; y = false; f() { this.x = true; this.y = true; } }"#,
    )
    .unwrap();
    fs::write(
        root.join(".next/chunk.js"),
        r#"export class NextNoise { x = false; y = false; f() { this.x = true; this.y = true; } }"#,
    )
    .unwrap();

    let out = Command::new(ilvm_bin())
        .args([
            "fsm-scan",
            root.to_str().unwrap(),
            "--ast",
            "--format",
            "json",
        ])
        .output()
        .expect("run fsm-scan --ast");
    assert!(out.status.success(), "fsm-scan --ast should succeed");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("\"files_scanned\": 1") || stdout.contains("\"files_scanned\":1"),
        "only src/machine.ts should be scanned; build-work-runner/, .next/, *.min.js must be skipped:\n{stdout}"
    );
    assert!(
        !stdout.contains("BundledNoise") && !stdout.contains("MinNoise") && !stdout.contains("NextNoise"),
        "bundled artifacts must not appear in scan output:\n{stdout}"
    );

    let _ = fs::remove_dir_all(&root);
}
