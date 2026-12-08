//! End-to-End CLI Tests for High-SNR `--top`/`--min-score` Filtering & Repo-Native `--runner` Integration.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(prefix: &str) -> PathBuf {
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "ilvm_v05x_{prefix}_{}_{}",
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
fn test_cli_fsm_scan_top_min_score_and_json_signal_score() {
    let dir = fresh_temp_dir("snr_cli");
    // 1. High-SNR Python `catch_granularity_mismatch` (score 96)
    fs::write(
        dir.join("session.py"),
        r#"
class Session:
    def __init__(self, ws):
        self._ws = ws
        self._active: bool = False
        self.errs = (ConnectionError,)

    async def request(self):
        self._active = True
        try:
            await self._ws.send("req")
        except self.errs:
            self._active = False
            raise

    async def commit(self):
        try:
            await self._ws.send("commit")
        except BaseException:
            self._active = False
            raise
"#,
    )
    .unwrap();

    // 2. Low-SNR React `useState`-only loading flag (score 52)
    fs::write(
        dir.join("spinner.tsx"),
        r#"
import { useState } from 'react';
export function Spinner(api: { run: () => Promise<void> }) {
  const [loading, setLoading] = useState(false);
  const go = async () => {
    setLoading(true);
    await api.run();
    setLoading(false);
  };
  return { go };
}
"#,
    )
    .unwrap();

    // `--min-score 80 --top 1` must surface the score-96 Python bug and exclude the score-52 spinner
    let out = Command::new(ilvm_bin())
        .args([
            "fsm-scan",
            dir.to_str().unwrap(),
            "--ast",
            "--min-score",
            "80",
            "--top",
            "1",
        ])
        .output()
        .expect("run ilvm fsm-scan");
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("catch_granularity_mismatch") && stdout.contains("[score=96]"),
        "expected score-96 catch_granularity_mismatch in output:\n{stdout}"
    );
    assert!(
        !stdout.contains("Spinner"),
        "expected score-52 Spinner to be filtered out by --min-score 80:\n{stdout}"
    );

    // JSON output includes `signal_score`
    let json_out = Command::new(ilvm_bin())
        .args([
            "fsm-scan",
            dir.to_str().unwrap(),
            "--ast",
            "--min-score",
            "80",
            "--format",
            "json",
        ])
        .output()
        .expect("run ilvm fsm-scan json");
    assert!(json_out.status.success());
    let json_str = String::from_utf8_lossy(&json_out.stdout);
    assert!(
        json_str.contains("\"signal_score\": 96"),
        "JSON must contain signal_score:\n{json_str}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_cli_verify_repro_auto_detects_real_cargo_crate_and_cleans_staged_test() {
    // Build a genuine multi-module Cargo crate where `worker.rs` imports `crate::helper::Token`
    // so standalone `rustc` CANNOT compile `worker.rs` alone — `--runner auto` MUST detect
    // `Cargo.toml`, run `cargo test --test ...`, confirm CONFIRMED_REAL_BUG, and remove the staged file!
    let root = fresh_temp_dir("cargo_crate");
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        r#"[package]
name = "ilvm-demo-crate"
version = "0.1.0"
edition = "2021"
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/lib.rs"),
        "pub mod helper;\npub mod worker;\npub use worker::CrateWorker;\n",
    )
    .unwrap();
    fs::write(
        root.join("src/helper.rs"),
        "pub struct Token(pub u32);\npub fn mint() -> Token { Token(42) }\n",
    )
    .unwrap();
    let worker_rs = root.join("src/worker.rs");
    fs::write(
        &worker_rs,
        r#"
use crate::helper::{Token, mint};

pub struct CrateWorker {
    pub closed: bool,
    pub lease: Option<Token>,
}

impl CrateWorker {
    pub fn new() -> Self {
        Self { closed: false, lease: None }
    }

    pub fn open(&mut self) {
        if self.closed {
            return;
        }
        self.lease = Some(mint());
    }

    pub fn close(&mut self) {
        // Real bug: marks closed without clearing `lease`!
        self.closed = true;
    }
}
"#,
    )
    .unwrap();

    let out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            worker_rs.to_str().unwrap(),
            "--type",
            "CrateWorker",
            "--verify-repro",
            "--runner",
            "auto",
        ])
        .output()
        .expect("run ilvm fsm-check --verify-repro on multi-module Cargo crate");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success(),
        "expected FAIL on buggy CrateWorker.\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("CEGAR-CONFIRMED ON REAL CODE"),
        "Cargo auto-runner must compile & confirm real bug across crate modules!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        !root.join("tests").exists(),
        "temporary staged Cargo integration test & empty tests/ dir must be cleaned up!"
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn test_cli_emit_repro_explicit_runners_vitest_pytest_junit_and_standalone() {
    let root = fresh_temp_dir("explicit_runners");
    let out_dir = root.join("emitted");

    // TS file with explicit `--runner vitest`
    let ts_file = root.join("demo.ts");
    fs::write(
        &ts_file,
        r#"
export class MiniPool {
  private closed = false;
  private items = new Map<string, number>();
  add(): void { if (!this.closed) this.items.set('k', 1); }
  close(): void { this.closed = true; }
}
"#,
    )
    .unwrap();

    let ts_out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            ts_file.to_str().unwrap(),
            "--type",
            "MiniPool",
            "--emit-repro",
            out_dir.to_str().unwrap(),
            "--runner",
            "vitest",
        ])
        .output()
        .expect("emit vitest repro");
    let ts_stdout = String::from_utf8_lossy(&ts_out.stdout);
    assert!(
        ts_stdout.contains("(runner=vitest)"),
        "expected runner=vitest in stdout:\n{ts_stdout}"
    );
    assert!(
        out_dir.join("mini_pool.ilvm_repro.test.ts").is_file(),
        "expected mini_pool.ilvm_repro.test.ts"
    );

    // Explicit `--runner standalone` emits `.mjs` even when Vitest files exist
    let ts_standalone_out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            ts_file.to_str().unwrap(),
            "--type",
            "MiniPool",
            "--emit-repro",
            out_dir.to_str().unwrap(),
            "--runner",
            "standalone",
        ])
        .output()
        .expect("emit standalone ts repro");
    assert!(
        String::from_utf8_lossy(&ts_standalone_out.stdout).contains("(runner=node/tsx)")
    );
    assert!(out_dir.join("repro_mini_pool.mjs").is_file());

    // Java file with explicit `--runner junit`
    let java_file = root.join("MiniJava.java");
    fs::write(
        &java_file,
        r#"
import java.util.*;
public class MiniJava {
    private boolean closed = false;
    private final Map<String, Integer> items = new HashMap<>();
    public MiniJava() {}
    public void add() { if (!closed) items.put("k", 1); }
    public void close() { closed = true; }
}
"#,
    )
    .unwrap();
    let java_out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            java_file.to_str().unwrap(),
            "--type",
            "MiniJava",
            "--emit-repro",
            out_dir.to_str().unwrap(),
            "--runner",
            "junit",
        ])
        .output()
        .expect("emit junit repro");
    assert!(String::from_utf8_lossy(&java_out.stdout).contains("junit5"));
    assert!(out_dir.join("IlvmReproMiniJavaTest.java").is_file());

    let _ = fs::remove_dir_all(&root);
}
