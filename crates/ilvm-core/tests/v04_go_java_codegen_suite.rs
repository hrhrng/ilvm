//! Comprehensive Go & Java Codegen + Test-Harness Suite (`INV-ILVM-33`).
//!
//! Verifies `emit::go`, `emit::java`, and `emit::test_harness` (`HarnessLang::Go`,
//! `HarnessLang::Java`) across all authoritative v0.1–v0.4 `.ilvm` specifications:
//! - `sandbox_migrate_v1.ilvm` (fencing, sets, monotonic, checkpoints)
//! - `quorum_ec_write.ilvm` (`quorum(2 of 3)` bitmask + `ResumeBranch`)
//! - `codex_agent_harness.ilvm` (`struct`, `map`, `secret<T>` `<REDACTED>`, pure `fn`,
//!   `forall`, typed `Rejected(code)`, `on user_stop while @run_tools` interrupts)
//! - `minio_ec_quorum_heal.ilvm` & `ray_plasma_lifecycle.ilvm`
//! - `sandbox_migrate_v1_buggy.ilvm` (exported BFS counterexample regression test)
//!
//! When `go` or `javac`+`java` are available on PATH, also compiles & executes the emitted
//! harnesses live!

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use ilvm_core::checker::CheckConfig;
use ilvm_core::emit::Target;
use ilvm_core::emit::java::java_class_name;
use ilvm_core::emit::test_harness::HarnessLang;
use ilvm_core::{emit_from_source, test_harness_from_source};

static TMP_ID: AtomicU64 = AtomicU64::new(0);

fn fresh_tmp(tag: &str) -> PathBuf {
    let n = TMP_ID.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "ilvm_v04_go_java_{tag}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

const SANDBOX_V1: &str = include_str!("../../../examples/sandbox_migrate_v1.ilvm");
const SANDBOX_BUGGY: &str = include_str!("../../../examples/sandbox_migrate_v1_buggy.ilvm");
const QUORUM_EC: &str = include_str!("../../../examples/quorum_ec_write.ilvm");
const CODEX_AGENT: &str = include_str!("../../../examples/codex_agent_harness.ilvm");
const MINIO_EC: &str = include_str!("../../../examples/minio_ec_quorum_heal.ilvm");
const RAY_PLASMA: &str = include_str!("../../../examples/ray_plasma_lifecycle.ilvm");

fn assert_balanced_delimiters(src: &str, label: &str) {
    let mut braces = 0i64;
    let mut parens = 0i64;
    let mut in_str = false;
    let mut in_line_comment = false;
    let bytes = src.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if in_line_comment {
            if b == b'\n' {
                in_line_comment = false;
            }
            i += 1;
            continue;
        }
        if in_str {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            in_line_comment = true;
            i += 2;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        match b {
            b'{' => braces += 1,
            b'}' => braces -= 1,
            b'(' => parens += 1,
            b')' => parens -= 1,
            _ => {}
        }
        assert!(braces >= 0, "{label}: negative brace balance at byte {i}");
        assert!(parens >= 0, "{label}: negative paren balance at byte {i}");
        i += 1;
    }
    assert_eq!(braces, 0, "{label}: unbalanced braces");
    assert_eq!(parens, 0, "{label}: unbalanced parens");
}

#[test]
fn test_v04_go_and_java_codegen_all_core_primitives_and_determinism() {
    assert_eq!(Target::parse("go"), Some(Target::Go));
    assert_eq!(Target::parse("golang"), Some(Target::Go));
    assert_eq!(Target::parse("java"), Some(Target::Java));
    assert_eq!(Target::Go.extension(), "go");
    assert_eq!(Target::Java.extension(), "java");

    for (name, spec) in [
        ("sandbox_migrate_v1", SANDBOX_V1),
        ("quorum_ec_write", QUORUM_EC),
        ("codex_agent_harness", CODEX_AGENT),
        ("minio_ec_quorum_heal", MINIO_EC),
        ("ray_plasma_lifecycle", RAY_PLASMA),
    ] {
        // Determinism check: emitting twice produces byte-for-byte identical Go & Java
        let (ir_go, go1) = emit_from_source(spec, Target::Go).expect("emit go");
        let (_, go2) = emit_from_source(spec, Target::Go).expect("emit go 2");
        assert_eq!(go1, go2, "{name}: Go codegen must be 100% deterministic");
        assert_balanced_delimiters(&go1, &format!("{name}.go"));
        assert!(go1.contains(&format!("package {}_v{}", ir_go.name, ir_go.version)));
        assert!(go1.contains("func (m *Machine) Step(input Input)"));
        assert!(go1.contains("func (m *Machine) Observe(input Input, policy OnViolation"));
        assert!(go1.contains("func DriveWithPort("));

        let (ir_java, java1) = emit_from_source(spec, Target::Java).expect("emit java");
        let (_, java2) = emit_from_source(spec, Target::Java).expect("emit java 2");
        assert_eq!(java1, java2, "{name}: Java codegen must be 100% deterministic");
        assert_balanced_delimiters(&java1, &format!("{name}.java"));
        let cls = java_class_name(&ir_java);
        assert_eq!(Target::Java.output_file_name(&ir_java), format!("{cls}.java"));
        assert!(java1.contains(&format!("public final class {cls} {{")));
        assert!(java1.contains("public StepResult step(Input input)"));
        assert!(java1.contains("public StepResult observe(Input input, OnViolation policy"));
        assert!(java1.contains("public static Optional<FinishedResult> driveWithPort("));
    }

    // Deep feature verification on `codex_agent_harness.ilvm`:
    // Secret<T> redaction, structs, maps, pure fn, forall, typed Rejected(code), quorum, interrupts
    let (_, codex_go) = emit_from_source(CODEX_AGENT, Target::Go).expect("codex go");
    assert!(codex_go.contains("type Secret[T any] struct"));
    assert!(codex_go.contains("return \"<REDACTED>\""));
    assert!(codex_go.contains("type TurnReceipt struct"));
    assert!(codex_go.contains("func IsToolAllowed("));
    assert!(codex_go.contains("OutcomeAuthSessionRejected"));
    assert!(codex_go.contains("InputResumeBranch"));
    assert!(codex_go.contains("InputInterruptUserStop"));
    assert!(codex_go.contains("bits.OnesCount64"));

    let (_, codex_java) = emit_from_source(CODEX_AGENT, Target::Java).expect("codex java");
    assert!(codex_java.contains("public static final class Secret<T>"));
    assert!(codex_java.contains("return \"<REDACTED>\""));
    assert!(codex_java.contains("public static final class TurnReceipt"));
    assert!(codex_java.contains("public static boolean isToolAllowed("));
    assert!(codex_java.contains("AuthSessionRejected"));
    assert!(codex_java.contains("case ResumeBranch:"));
    assert!(codex_java.contains("case InterruptUserStop:"));
    assert!(codex_java.contains("Long.bitCount("));
    assert!(codex_java.contains(".allMatch("));
}

#[test]
fn test_v04_go_and_java_test_harness_tck_crash_points_and_counterexample_export() {
    assert_eq!(HarnessLang::parse("go"), Some(HarnessLang::Go));
    assert_eq!(HarnessLang::parse("golang"), Some(HarnessLang::Go));
    assert_eq!(HarnessLang::parse("java"), Some(HarnessLang::Java));

    // 1. Safe spec (`sandbox_migrate_v1`) -> Go & Java harnesses with Outbox Crash-Point Simulator
    let (_, go_files, go_cex) =
        test_harness_from_source(SANDBOX_V1, HarnessLang::Go, &CheckConfig::default())
            .expect("go harness");
    assert!(go_cex.is_none());
    assert_eq!(go_files.len(), 3);
    assert_eq!(go_files[0].0, "go.mod");
    assert_eq!(go_files[1].0, "sandbox_migrate_v1.go");
    assert_eq!(go_files[2].0, "sandbox_migrate_v1_harness_test.go");
    assert!(go_files[2].1.contains("verifyOutboxCrashPoint"));
    assert!(go_files[2].1.contains("TestIlvmTckAndOutboxCrashSimulator"));
    assert!(go_files[2].1.contains("json.Marshal(parked)"));
    assert_balanced_delimiters(&go_files[2].1, "sandbox_migrate_v1_harness_test.go");

    let (_, java_files, java_cex) =
        test_harness_from_source(SANDBOX_V1, HarnessLang::Java, &CheckConfig::default())
            .expect("java harness");
    assert!(java_cex.is_none());
    assert_eq!(java_files.len(), 2);
    assert_eq!(java_files[0].0, "SandboxMigrateV1.java");
    assert_eq!(java_files[1].0, "SandboxMigrateV1Harness.java");
    assert!(java_files[1].1.contains("verifyOutboxCrashPoint"));
    assert!(java_files[1].1.contains("ILVM_TEST_HARNESS_JAVA_OK"));
    assert_balanced_delimiters(&java_files[1].1, "SandboxMigrateV1Harness.java");

    // 2. Quorum spec (`quorum_ec_write`) -> Go & Java quorum harnesses
    let (_, q_go_files, _) =
        test_harness_from_source(QUORUM_EC, HarnessLang::Go, &CheckConfig::default())
            .expect("quorum go harness");
    assert!(q_go_files[2].1.contains("IsQuorumFrame"));
    assert!(q_go_files[2].1.contains("InputResumeBranch"));
    assert_balanced_delimiters(&q_go_files[2].1, "quorum_go_harness");

    let (_, q_java_files, _) =
        test_harness_from_source(QUORUM_EC, HarnessLang::Java, &CheckConfig::default())
            .expect("quorum java harness");
    assert!(q_java_files[1].1.contains("isQuorumFrame"));
    assert!(q_java_files[1].1.contains("resumeBranch"));
    assert_balanced_delimiters(&q_java_files[1].1, "quorum_java_harness");

    // 3. Buggy spec (`sandbox_migrate_v1_buggy`) -> Counterexample regression exported in Go & Java
    let (_, bad_go, bad_go_cex) =
        test_harness_from_source(SANDBOX_BUGGY, HarnessLang::Go, &CheckConfig::default())
            .expect("buggy go harness");
    assert!(bad_go_cex.is_some());
    assert!(bad_go[2].1.contains("TestRegressionBfsCounterexample"));

    let (_, bad_java, bad_java_cex) =
        test_harness_from_source(SANDBOX_BUGGY, HarnessLang::Java, &CheckConfig::default())
            .expect("buggy java harness");
    assert!(bad_java_cex.is_some());
    assert!(bad_java[1].1.contains("runExportedCounterexampleRegression"));

    // 4. Opportunistic live compile & run if `go` or `javac`+`java` exist on the host
    if Command::new("go").arg("version").output().is_ok_and(|o| o.status.success()) {
        let dir = fresh_tmp("live_go");
        for (fname, content) in &go_files {
            fs::write(dir.join(fname), content).unwrap();
        }
        let out = Command::new("go")
            .args(["test", "-v", "./..."])
            .current_dir(&dir)
            .output()
            .expect("run go test");
        assert!(
            out.status.success(),
            "live `go test` failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let _ = fs::remove_dir_all(&dir);
    }
    if Command::new("javac").arg("-version").output().is_ok_and(|o| o.status.success()) {
        let dir = fresh_tmp("live_java");
        for (fname, content) in &java_files {
            fs::write(dir.join(fname), content).unwrap();
        }
        let comp = Command::new("javac")
            .args([
                dir.join("SandboxMigrateV1.java").to_str().unwrap(),
                dir.join("SandboxMigrateV1Harness.java").to_str().unwrap(),
            ])
            .output()
            .expect("run javac");
        assert!(
            comp.status.success(),
            "live `javac` failed:\n{}",
            String::from_utf8_lossy(&comp.stderr)
        );
        let run = Command::new("java")
            .args(["-cp", dir.to_str().unwrap(), "SandboxMigrateV1Harness"])
            .output()
            .expect("run java");
        assert!(
            run.status.success()
                && String::from_utf8_lossy(&run.stdout).contains("ILVM_TEST_HARNESS_JAVA_OK"),
            "live `java` failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        let _ = fs::remove_dir_all(&dir);
    }
}
