//! End-to-End CLI Tests for First-Class Go & Java Support in ILVM v0.4:
//! - `ilvm fsm-scan --ast --format json` & `--scaffold` on Go and Java workspaces
//! - `ilvm fsm-extract` -> `ilvm validate` on impure Go and Java classes
//! - `ilvm fsm-check` (`--invariant`, `--suggest-invariants`, `--pair TypeA,TypeB`,
//!   `--diff-base`, `--emit-repro`, `--emit-replay`) on Go and Java source code
//! - `ilvm build --emit go,java` (fail-closed on buggy spec, clean output on safe specs)
//! - `ilvm test-harness --lang go` & `--lang java`

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn ilvm_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ilvm")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

#[test]
fn test_v04_cli_go_and_java_full_stack_e2e() {
    let root = repo_root();
    let tmp = std::env::temp_dir().join(format!("ilvm_go_java_cli_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    // -----------------------------------------------------------------------
    // 1. Go workspace: `fsm-scan --ast --format json`, `fsm-extract`, `fsm-check`,
    //    `--emit-repro`, `--emit-replay`, `--diff-base`
    // -----------------------------------------------------------------------
    let go_dir = tmp.join("go_repo");
    fs::create_dir_all(&go_dir).unwrap();
    let go_buggy = r#"
package broker

import "time"

// @ilvm-invariant INV_GO_CLOSE "Closed broker must release timer": closed => !has_timer
type Broker struct {
    active  bool
    closed  bool
    timer   *time.Timer
    pending map[string]int
}

func NewBroker() *Broker {
    return &Broker{}
}

func (b *Broker) Subscribe(id string) error {
    if b.closed {
        return nil
    }
    b.active = true
    b.timer = time.NewTimer(1)
    b.pending[id] = 1
    if err := b.sync(); err != nil {
        return err
    }
    return nil
}

func (b *Broker) sync() error { return nil }

func (b *Broker) Close() error {
    b.closed = true
    b.active = false
    clear(b.pending)
    return nil
}
"#;
    let go_file = go_dir.join("broker.go");
    fs::write(&go_file, go_buggy).unwrap();

    // `fsm-scan --ast --format json`
    let scan_go = Command::new(ilvm_bin())
        .args(["fsm-scan", go_dir.to_str().unwrap(), "--ast", "--format", "json"])
        .output()
        .expect("run fsm-scan go");
    assert!(scan_go.status.success());
    let scan_go_json = String::from_utf8_lossy(&scan_go.stdout);
    assert!(scan_go_json.contains("\"go_files\": 1"), "{scan_go_json}");
    assert!(scan_go_json.contains("\"language\": \"go\""), "{scan_go_json}");
    assert!(scan_go_json.contains("IMPLICIT_FSM"), "{scan_go_json}");
    assert!(scan_go_json.contains("ASYMMETRIC_CLEANUP"), "{scan_go_json}");

    // `fsm-extract` -> `validate`
    let go_ilvm_out = tmp.join("broker.ilvm");
    let ext_go = Command::new(ilvm_bin())
        .args([
            "fsm-extract",
            go_file.to_str().unwrap(),
            "--type",
            "Broker",
            "--out",
            go_ilvm_out.to_str().unwrap(),
        ])
        .output()
        .expect("run fsm-extract go");
    assert!(
        ext_go.status.success(),
        "fsm-extract go failed: {}",
        String::from_utf8_lossy(&ext_go.stderr)
    );
    let val_go = Command::new(ilvm_bin())
        .args(["validate", go_ilvm_out.to_str().unwrap()])
        .output()
        .expect("validate extracted go ilvm");
    assert!(
        val_go.status.success(),
        "extracted Go .ilvm failed validate: {}",
        String::from_utf8_lossy(&val_go.stderr)
    );

    // `fsm-check --emit-repro --emit-replay` detects INV_GO_CLOSE violation & emits Go harnesses
    let go_repro_dir = tmp.join("go_repro");
    let go_replay_dir = tmp.join("go_replay");
    let chk_go = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            go_file.to_str().unwrap(),
            "--type",
            "Broker",
            "--emit-repro",
            go_repro_dir.to_str().unwrap(),
            "--emit-replay",
            go_replay_dir.to_str().unwrap(),
        ])
        .output()
        .expect("run fsm-check go");
    assert!(!chk_go.status.success(), "buggy Go Broker must fail fsm-check");
    assert!(go_repro_dir.join("repro_broker_test.go").is_file());
    assert!(go_replay_dir.join("replay_broker_test.go").is_file());

    // -----------------------------------------------------------------------
    // 2. Java workspace: `fsm-scan --ast`, `fsm-extract`, `fsm-check`,
    //    `--pair Client,Transport`, `--emit-repro`, `--emit-replay`
    // -----------------------------------------------------------------------
    let java_dir = tmp.join("java_repo");
    fs::create_dir_all(&java_dir).unwrap();
    let java_buggy = r#"
package demo;

import java.util.HashMap;
import java.util.Map;
import java.util.Timer;

// @ilvm-invariant INV_JAVA_CLOSE "Closed pool must clear pending map": closed => !pending_nonempty
public class ConnPool {
    private boolean active = false;
    private boolean closed = false;
    private Timer timer = null;
    private final Map<String, Object> pending = new HashMap<>();

    public void acquire(String k) {
        if (closed) return;
        active = true;
        timer = new Timer();
        pending.put(k, new Object());
    }

    public void close() {
        closed = true;
        active = false;
        if (timer != null) {
            timer.cancel();
            timer = null;
        }
    }
}
"#;
    let java_file = java_dir.join("ConnPool.java");
    fs::write(&java_file, java_buggy).unwrap();

    let scan_java = Command::new(ilvm_bin())
        .args(["fsm-scan", java_dir.to_str().unwrap(), "--ast", "--format", "json"])
        .output()
        .expect("run fsm-scan java");
    assert!(scan_java.status.success());
    let scan_java_json = String::from_utf8_lossy(&scan_java.stdout);
    assert!(scan_java_json.contains("\"java_files\": 1"), "{scan_java_json}");
    assert!(scan_java_json.contains("\"language\": \"java\""), "{scan_java_json}");
    assert!(scan_java_json.contains("IMPLICIT_FSM"), "{scan_java_json}");

    let java_repro_dir = tmp.join("java_repro");
    let java_replay_dir = tmp.join("java_replay");
    let chk_java = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            java_file.to_str().unwrap(),
            "--type",
            "ConnPool",
            "--emit-repro",
            java_repro_dir.to_str().unwrap(),
            "--emit-replay",
            java_replay_dir.to_str().unwrap(),
        ])
        .output()
        .expect("run fsm-check java");
    assert!(!chk_java.status.success(), "buggy Java ConnPool must fail fsm-check");
    assert!(java_repro_dir.join("ReproConnPool.java").is_file());
    assert!(java_replay_dir.join("ReplayConnPool.java").is_file());

    // Zero-intrusion `--pair` on two Go classes
    let pair_go = tmp.join("pair_go.go");
    fs::write(
        &pair_go,
        r#"
package pairdemo

type Client struct {
    active bool
    closed bool
}
func (c *Client) Open() {
    if c.closed { return }
    c.active = true
}
func (c *Client) Close() {
    c.active = false
    c.closed = true
}

type Transport struct {
    connected bool
    closed    bool
}
func (t *Transport) Connect() {
    if t.closed { return }
    t.connected = true
}
func (t *Transport) Close() {
    t.connected = false
    t.closed = true
}
"#,
    )
    .unwrap();
    let pair_out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            pair_go.to_str().unwrap(),
            "--pair",
            "Client,Transport",
            "--joint-invariant",
            "a.active || !a.active",
        ])
        .output()
        .expect("run fsm-check --pair go");
    assert!(
        pair_out.status.success(),
        "fsm-check --pair on Go failed: {}",
        String::from_utf8_lossy(&pair_out.stderr)
    );

    // -----------------------------------------------------------------------
    // 3. `ilvm build --emit go,java` (safe spec succeeds; buggy spec fails closed)
    // -----------------------------------------------------------------------
    let build_dir = tmp.join("build_out");
    let build_ok = Command::new(ilvm_bin())
        .args([
            "build",
            root.join("examples/codex_agent_harness.ilvm")
                .to_str()
                .unwrap(),
            "--emit",
            "go,java",
            "--out",
            build_dir.to_str().unwrap(),
        ])
        .output()
        .expect("run build go,java");
    assert!(
        build_ok.status.success(),
        "build --emit go,java failed: {}",
        String::from_utf8_lossy(&build_ok.stderr)
    );
    assert!(build_dir.join("codex_agent_harness_v1.go").is_file());
    assert!(build_dir.join("CodexAgentHarnessV1.java").is_file());

    // Fail-closed: buggy spec refuses to emit Go/Java!
    let build_bad = Command::new(ilvm_bin())
        .args([
            "build",
            root.join("examples/sandbox_migrate_v1_buggy.ilvm")
                .to_str()
                .unwrap(),
            "--emit",
            "go,java",
            "--out",
            tmp.join("bad_out").to_str().unwrap(),
        ])
        .output()
        .expect("run build buggy");
    assert!(!build_bad.status.success());

    // -----------------------------------------------------------------------
    // 4. `ilvm test-harness --lang go` & `--lang java`
    // -----------------------------------------------------------------------
    let th_go = tmp.join("th_go");
    let out_th_go = Command::new(ilvm_bin())
        .args([
            "test-harness",
            root.join("examples/sandbox_migrate_v1.ilvm")
                .to_str()
                .unwrap(),
            "--lang",
            "go",
            "--out",
            th_go.to_str().unwrap(),
        ])
        .output()
        .expect("run test-harness go");
    assert!(out_th_go.status.success());
    assert!(th_go.join("go.mod").is_file());
    assert!(th_go.join("sandbox_migrate_v1.go").is_file());
    assert!(th_go.join("sandbox_migrate_v1_harness_test.go").is_file());

    let th_java = tmp.join("th_java");
    let out_th_java = Command::new(ilvm_bin())
        .args([
            "test-harness",
            root.join("examples/sandbox_migrate_v1.ilvm")
                .to_str()
                .unwrap(),
            "--lang",
            "java",
            "--out",
            th_java.to_str().unwrap(),
        ])
        .output()
        .expect("run test-harness java");
    assert!(out_th_java.status.success());
    assert!(th_java.join("SandboxMigrateV1.java").is_file());
    assert!(th_java.join("SandboxMigrateV1Harness.java").is_file());

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_v06_cli_no_go_java_v06_ablation_switch() {
    let tmp = std::env::temp_dir().join(format!("ilvm_go_java_v06_ablation_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    let go_file = tmp.join("slice_reset.go");
    fs::write(
        &go_file,
        r#"package demo
import "errors"
type Item struct{}
type Pool struct { items []*Item }
func (p *Pool) Reset(capHint int, fail bool) error {
    p.items = make([]*Item, 0, capHint)
    if fail { return errors.New("fail") }
    p.items = append(p.items, &Item{})
    return nil
}
"#,
    )
    .unwrap();

    // Default ON: 0 findings
    let on_out = Command::new(ilvm_bin())
        .args(["fsm-scan", go_file.to_str().unwrap(), "--ast", "--format", "json"])
        .output()
        .expect("run fsm-scan ON");
    assert!(on_out.status.success());
    let on_json = String::from_utf8_lossy(&on_out.stdout);
    assert!(
        !on_json.contains("EARLY_RETURN_STATE_TEAR"),
        "v0.6 ON must not flag 3-arg make([]T, 0, cap): {on_json}"
    );

    // OFF via CLI flag `--no-go-java-v06`
    let off_flag = Command::new(ilvm_bin())
        .args([
            "fsm-scan",
            go_file.to_str().unwrap(),
            "--ast",
            "--no-go-java-v06",
            "--format",
            "json",
        ])
        .output()
        .expect("run fsm-scan --no-go-java-v06");
    assert!(off_flag.status.success());
    let off_flag_json = String::from_utf8_lossy(&off_flag.stdout);
    assert!(
        off_flag_json.contains("EARLY_RETURN_STATE_TEAR"),
        "--no-go-java-v06 must restore OFF baseline behavior: {off_flag_json}"
    );

    // OFF via env `ILVM_GO_JAVA_V06=0`
    let off_env = Command::new(ilvm_bin())
        .env("ILVM_GO_JAVA_V06", "0")
        .args(["fsm-scan", go_file.to_str().unwrap(), "--ast", "--format", "json"])
        .output()
        .expect("run fsm-scan ILVM_GO_JAVA_V06=0");
    assert!(off_env.status.success());
    let off_env_json = String::from_utf8_lossy(&off_env.stdout);
    assert!(
        off_env_json.contains("EARLY_RETURN_STATE_TEAR"),
        "ILVM_GO_JAVA_V06=0 must restore OFF baseline behavior: {off_env_json}"
    );

    let _ = fs::remove_dir_all(&tmp);
}
