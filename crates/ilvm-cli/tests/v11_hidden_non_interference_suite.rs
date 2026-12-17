//! End-to-end CLI integration tests for v1.1.0 first-class `hidden` state fields,
//! `reveals(...)` declassification clauses, and `ilvm check --check-hidden` /
//! `--hyper hidden-non-interference` 2-Safety Non-Interference verification.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn ilvm_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_ilvm"))
}

#[test]
fn cli_check_hidden_clean_spec_passes_text_and_json() {
    let ilvm = ilvm_bin();
    let tmp = std::env::temp_dir().join(format!("ilvm_v11_hidden_clean_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let clean_spec = tmp.join("clean_vault.ilvm");
    fs::write(
        &clean_spec,
        r#"module clean_vault version 1

state Vault {
  hidden secret_quota: u64 = 5,
  visible_status: u64 = 0,
  probed: bool = false,
}

effects {
  readonly inspect_quota() -> u64 reveals(secret_quota);
}

flow probe_quota() reveals(secret_quota) {
  probed = true;
  visible_status = secret_quota;
  return Ok(());
}

flow rotate_secret() {
  secret_quota = 3;
  return Ok(());
}

flow bump_visible() requires visible_status < 2 {
  visible_status = visible_status + 1;
  return Ok(());
}
"#,
    )
    .unwrap();

    // 1. Human text mode via `ilvm check --check-hidden`
    let out_text = Command::new(&ilvm)
        .args(["check", clean_spec.to_str().unwrap(), "--check-hidden", "--max-u64", "8"])
        .output()
        .unwrap();
    let stdout_t = String::from_utf8_lossy(&out_text.stdout);
    let stderr_t = String::from_utf8_lossy(&out_text.stderr);
    assert!(
        out_text.status.success(),
        "clean hidden spec should pass --check-hidden:\nstdout:\n{stdout_t}\nstderr:\n{stderr_t}"
    );
    assert!(
        stdout_t.contains("OK hyper-check (hidden-non-interference)"),
        "expected OK hidden-non-interference summary, got:\n{stdout_t}"
    );

    // 2. JSON mode via `--json` shorthand
    let out_json = Command::new(&ilvm)
        .args([
            "check",
            clean_spec.to_str().unwrap(),
            "--check-hidden",
            "--max-u64",
            "8",
            "--json",
        ])
        .output()
        .unwrap();
    let stdout_j = String::from_utf8_lossy(&out_json.stdout);
    assert!(
        out_json.status.success(),
        "clean hidden spec should pass --check-hidden --json:\n{stdout_j}"
    );
    assert!(stdout_j.contains("\"status\": \"OK\""), "got:\n{stdout_j}");
    assert!(
        stdout_j.contains("\"mode\": \"hidden-non-interference\""),
        "got:\n{stdout_j}"
    );
    assert!(stdout_j.contains("\"violation\": null"), "got:\n{stdout_j}");

    // 3. Equivalent invocation via `ilvm check --hyper hidden-non-interference --format json`
    let out_hyper = Command::new(&ilvm)
        .args([
            "check",
            clean_spec.to_str().unwrap(),
            "--hyper",
            "hidden-non-interference",
            "--max-u64",
            "8",
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    let stdout_h = String::from_utf8_lossy(&out_hyper.stdout);
    assert!(
        out_hyper.status.success(),
        "--hyper hidden-non-interference should pass:\n{stdout_h}"
    );
    assert!(stdout_h.contains("\"status\": \"OK\""), "got:\n{stdout_h}");

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn cli_check_hidden_leaking_specs_fail_with_counterexamples_text_and_json() {
    let ilvm = ilvm_bin();
    let tmp = std::env::temp_dir().join(format!("ilvm_v11_hidden_leak_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // 1. Observable-output leak: unrevealed `secret_quota` copied into `visible_status`
    let leaky_out_spec = tmp.join("leaky_out.ilvm");
    fs::write(
        &leaky_out_spec,
        r#"module leaky_out version 1

state Vault {
  hidden secret_quota: u64 = 3,
  visible_status: u64 = 0,
}

flow rotate_secret() {
  secret_quota = 2;
  return Ok(());
}

flow leak_to_visible() {
  visible_status = secret_quota;
  return Ok(());
}
"#,
    )
    .unwrap();

    let out_text = Command::new(&ilvm)
        .args(["check", leaky_out_spec.to_str().unwrap(), "--check-hidden"])
        .output()
        .unwrap();
    let stderr_t = String::from_utf8_lossy(&out_text.stderr);
    assert!(
        !out_text.status.success(),
        "leaky hidden spec must exit non-zero"
    );
    assert!(
        stderr_t.contains("FAIL HYPER [NON_INTERFERENCE_VIOLATION]"),
        "expected FAIL HYPER counterexample on stderr, got:\n{stderr_t}"
    );
    assert!(
        stderr_t.contains("Left trace") && stderr_t.contains("Right trace"),
        "expected dual counterexample traces on stderr, got:\n{stderr_t}"
    );

    let out_json = Command::new(&ilvm)
        .args([
            "check",
            leaky_out_spec.to_str().unwrap(),
            "--check-hidden",
            "--json",
        ])
        .output()
        .unwrap();
    let stdout_j = String::from_utf8_lossy(&out_json.stdout);
    assert!(
        !out_json.status.success(),
        "leaky hidden spec with --json must exit non-zero"
    );
    assert!(stdout_j.contains("\"status\": \"FAIL\""), "got:\n{stdout_j}");
    assert!(
        stdout_j.contains("\"mode\": \"hidden-non-interference\""),
        "got:\n{stdout_j}"
    );
    assert!(
        stdout_j.contains("\"kind\": \"NON_INTERFERENCE_VIOLATION\""),
        "got:\n{stdout_j}"
    );

    // 2. Enabledness/control-flow leak WITHOUT any hidden-mutating flow (caught via initial perturbation)
    let leaky_guard_spec = tmp.join("leaky_guard.ilvm");
    fs::write(
        &leaky_guard_spec,
        r#"module leaky_guard version 1

state Vault {
  hidden secret_flag: bool = true,
  visible_count: u64 = 0,
}

flow gated_on_secret() requires secret_flag {
  visible_count = 1;
  return Ok(());
}
"#,
    )
    .unwrap();

    let out_guard = Command::new(&ilvm)
        .args([
            "check",
            leaky_guard_spec.to_str().unwrap(),
            "--check-hidden",
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    let stdout_g = String::from_utf8_lossy(&out_guard.stdout);
    assert!(
        !out_guard.status.success(),
        "hidden-guard enabledness leak must exit non-zero"
    );
    assert!(
        stdout_g.contains("\"kind\": \"NON_INTERFERENCE_ENABLEDNESS_LEAK\""),
        "expected enabledness leak violation, got:\n{stdout_g}"
    );

    // 3. Static validation rejects `reveals(...)` on non-hidden field (`E_REVEALS_NOT_HIDDEN`)
    let bad_rev_spec = tmp.join("bad_reveals.ilvm");
    fs::write(
        &bad_rev_spec,
        r#"module bad_reveals version 1

state Vault {
  public_x: u64 = 0,
}

flow bad_probe() reveals(public_x) {
  return Ok(());
}
"#,
    )
    .unwrap();

    let out_bad = Command::new(&ilvm)
        .args(["check", bad_rev_spec.to_str().unwrap(), "--static"])
        .output()
        .unwrap();
    let stderr_b = String::from_utf8_lossy(&out_bad.stderr);
    assert!(
        !out_bad.status.success(),
        "reveals on non-hidden field must fail static validation"
    );
    assert!(
        stderr_b.contains("E_REVEALS_NOT_HIDDEN"),
        "expected E_REVEALS_NOT_HIDDEN, got:\n{stderr_b}"
    );

    let _ = fs::remove_dir_all(&tmp);
}
