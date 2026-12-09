//! Issue #10 End-to-End Integration Suite:
//! 1. Composable User-App × Middleware Environment (`ilvm check <app.ilvm> --env ...`):
//!    - 6 distinct user-authored `.ilvm` apps (Write Skew, Lost Update, Look-Aside Stale Cache,
//!      At-Least-Once MQ Double-Apply, Eventual Stale Read, Combined Multi-Layer Stack)
//!    - Verifies: baseline passes (misses middleware bugs) -> `--env` catches 6/6 injected bugs ->
//!      upgraded middleware / user-app fixes pass with 0 false positives!
//! 2. Complete 4-Language Consistency-Typed Middleware Ports, `GuardedPort`, Adversarial Stubs,
//!    Conformance TCKs & Opt-In Thin Adapters (`--emit middleware-port --lang rust,ts,go,java
//!    --adapter postgres,redis,kafka,etcd`) — compiled & executed LIVE with `rustc`, `node`,
//!    `go test`, and `javac`/`java`!
//! 3. Jepsen / Elle JSONL History Auditing (`ilvm trace consistency`) across `G0`, `G1a`, `G1b`,
//!    `G1c`, `G-SI`, `G2-item`, forked `list-append` orders, indeterminate `info` events,
//!    out-of-arrival-order Serializable traces, and Jepsen KV `Linearizable`/`RYW`/`MR`.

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

fn run_ilvm(args: &[&str]) -> std::process::Output {
    Command::new(ilvm_bin())
        .args(args)
        .output()
        .expect("spawn ilvm")
}

fn find_java_tool(tool: &str) -> String {
    let ext = if cfg!(windows) { ".exe" } else { "" };
    let bin = format!("{tool}{ext}");
    if let Ok(jh) = std::env::var("JAVA_HOME") {
        let p = PathBuf::from(jh).join("bin").join(&bin);
        if p.exists() {
            return p.to_string_lossy().to_string();
        }
    }
    if Command::new(&bin)
        .arg("-version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        return bin;
    }
    for prefix in [
        "/opt/homebrew/opt/openjdk/bin",
        "/opt/homebrew/opt/openjdk@21/bin",
        "/usr/local/opt/openjdk/bin",
    ] {
        let p = PathBuf::from(prefix).join(&bin);
        if p.exists() {
            return p.to_string_lossy().to_string();
        }
    }
    bin
}

// ---------------------------------------------------------------------------
// 1. Composable User-App × Middleware (`--env`) Buggy vs Fixed Suite
// ---------------------------------------------------------------------------

#[test]
fn test_issue10_composable_user_app_middleware_env_buggy_vs_fixed() {
    let tmp = std::env::temp_dir().join(format!("ilvm_issue10_env_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    // App 1: Doctor On-Call (Write Skew under SI; fixed by SER or SI conflict materialization)
    let on_call_buggy = tmp.join("on_call.ilvm");
    fs::write(
        &on_call_buggy,
        r#"module on_call version 1

state OnCallRoster {
  alice_on_call: bool = true,
  bob_on_call: bool = true,
}

invariant INV_AT_LEAST_ONE_ON_CALL "At least one doctor must stay on call" {
  alice_on_call || bob_on_call
}

flow alice_leave() requires alice_on_call && bob_on_call {
  if bob_on_call {
    alice_on_call = false;
  }
}

flow bob_leave() requires alice_on_call && bob_on_call {
  if alice_on_call {
    bob_on_call = false;
  }
}
"#,
    )
    .unwrap();

    // Baseline (no --env): atomic single-step passes, missing SI Write Skew!
    let r = run_ilvm(&["check", on_call_buggy.to_str().unwrap()]);
    assert!(r.status.success(), "baseline on_call should pass: {:?}", r);

    // Under `--env storage:si`: MUST CATCH Write Skew!
    let r = run_ilvm(&[
        "check",
        on_call_buggy.to_str().unwrap(),
        "--env",
        "storage:si",
    ]);
    assert!(
        !r.status.success(),
        "on_call under storage:si MUST fail on Write Skew!"
    );
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );
    assert!(
        combined.contains("INV_AT_LEAST_ONE_ON_CALL"),
        "expected INV_AT_LEAST_ONE_ON_CALL violation, got:\n{combined}"
    );

    // Under `--env storage:ser`: MUST PASS!
    let r = run_ilvm(&[
        "check",
        on_call_buggy.to_str().unwrap(),
        "--env",
        "storage:ser",
    ]);
    assert!(
        r.status.success(),
        "on_call under storage:ser MUST pass:\n{}{}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );

    // Fix 1b: Conflict materialization (both flows write shared `roster_ver`) passes even under SI!
    let on_call_fenced = tmp.join("on_call_fenced.ilvm");
    fs::write(
        &on_call_fenced,
        r#"module on_call_fenced version 1

state OnCallRoster {
  alice_on_call: bool = true,
  bob_on_call: bool = true,
  roster_ver: u64 = 0,
}

invariant INV_AT_LEAST_ONE_ON_CALL "At least one doctor must stay on call" {
  alice_on_call || bob_on_call
}

flow alice_leave() requires alice_on_call && bob_on_call {
  if bob_on_call {
    alice_on_call = false;
    roster_ver = roster_ver + 1;
  }
}

flow bob_leave() requires alice_on_call && bob_on_call {
  if alice_on_call {
    bob_on_call = false;
    roster_ver = roster_ver + 1;
  }
}
"#,
    )
    .unwrap();
    let r = run_ilvm(&[
        "check",
        on_call_fenced.to_str().unwrap(),
        "--env",
        "storage:si",
    ]);
    assert!(
        r.status.success(),
        "conflict-materialized on_call_fenced MUST pass under storage:si:\n{}{}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );

    // App 2: Bank Account Deposit (Lost Update under RC; fixed by SI or explicit CAS)
    let bank_buggy = tmp.join("bank_account.ilvm");
    fs::write(
        &bank_buggy,
        r#"module bank_account version 1

state Account {
  balance: u64 = 0,
  monotonic committed_deposits: u64 = 0,
}

invariant INV_NO_LOST_UPDATE "Committed deposits must equal final balance" {
  balance == committed_deposits
}

flow deposit() requires balance < 2 && committed_deposits < 2 {
  balance = balance + 1;
  committed_deposits = committed_deposits + 1;
}
"#,
    )
    .unwrap();

    assert!(run_ilvm(&["check", bank_buggy.to_str().unwrap()]).status.success());

    let r = run_ilvm(&["check", bank_buggy.to_str().unwrap(), "--env", "storage:rc"]);
    assert!(
        !r.status.success(),
        "bank_account under storage:rc MUST fail on Lost Update!"
    );
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );
    assert!(
        combined.contains("INV_NO_LOST_UPDATE"),
        "expected INV_NO_LOST_UPDATE violation, got:\n{combined}"
    );

    let r = run_ilvm(&["check", bank_buggy.to_str().unwrap(), "--env", "storage:si"]);
    assert!(
        r.status.success(),
        "bank_account under storage:si MUST pass (FCW blocks Lost Update):\n{}{}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );

    // Fix 2b: Explicit application-level CAS passes even under `storage:rc`!
    let bank_cas = tmp.join("bank_account_cas.ilvm");
    fs::write(
        &bank_cas,
        r#"module bank_account_cas version 1

state Account {
  balance: u64 = 0,
  monotonic ver: u64 = 0,
  monotonic committed_deposits: u64 = 0,
}

effects {
  readonly prepare_cas() -> ();
}

invariant INV_NO_LOST_UPDATE "Committed deposits must equal final balance" {
  balance == committed_deposits
}

flow deposit_cas() requires balance < 2 && committed_deposits < 2 {
  let snap_bal = balance;
  let snap_ver = ver;
  @cas_step
  perform prepare_cas() on {
    Rejected | Ambiguous => { return Err("retry"); }
  };
  if ver == snap_ver {
    balance = snap_bal + 1;
    ver = ver + 1;
    committed_deposits = committed_deposits + 1;
  }
}
"#,
    )
    .unwrap();
    let r = run_ilvm(&["check", bank_cas.to_str().unwrap(), "--env", "storage:rc"]);
    assert!(
        r.status.success(),
        "bank_account_cas MUST pass even under storage:rc:\n{}{}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );

    // App 3: Catalog Service under Look-Aside Cache (unfenced fails; fenced passes)
    let catalog = tmp.join("catalog.ilvm");
    fs::write(
        &catalog,
        r#"module catalog version 1

state Catalog {
  price: u64 = 1,
}

invariant INV_PRICE_NONZERO "Price stays positive" {
  price >= 1
}

flow update_price() requires price < 3 {
  price = price + 1;
}
"#,
    )
    .unwrap();
    assert!(run_ilvm(&["check", catalog.to_str().unwrap()]).status.success());

    let r = run_ilvm(&[
        "check",
        catalog.to_str().unwrap(),
        "--env",
        "cache:lookaside",
    ]);
    assert!(
        !r.status.success(),
        "catalog under unfenced cache:lookaside MUST fail on stale fill resurrection!"
    );
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );
    assert!(
        combined.contains("INV_MW_CACHE_COHERENT"),
        "expected INV_MW_CACHE_COHERENT violation, got:\n{combined}"
    );

    let r = run_ilvm(&[
        "check",
        catalog.to_str().unwrap(),
        "--env",
        "cache:lookaside-fenced",
    ]);
    assert!(
        r.status.success(),
        "catalog under cache:lookaside-fenced MUST pass:\n{}{}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );

    // App 4: Payment Consumer under At-Least-Once MQ (non-idempotent fails; idempotent passes)
    let payment_buggy = tmp.join("payment_buggy.ilvm");
    fs::write(
        &payment_buggy,
        r#"module payment_buggy version 1

state Ledger {
  charged: bool = false,
  needs_reconcile: bool = false,
}

effects {
  mutating charge_card() -> ();
}

invariant INV_SAFE "Charged or reconciled" {
  !charged || !needs_reconcile
}

flow process_order() requires !charged && !needs_reconcile {
  @charge
  perform charge_card() on {
    Rejected => { return Err("declined"); }
    Ambiguous => { needs_reconcile = true; return Err("ambiguous"); }
  };
  charged = true;
}
"#,
    )
    .unwrap();
    assert!(run_ilvm(&["check", payment_buggy.to_str().unwrap()]).status.success());

    let r = run_ilvm(&[
        "check",
        payment_buggy.to_str().unwrap(),
        "--env",
        "queue:at_least_once",
    ]);
    assert!(
        !r.status.success(),
        "payment_buggy under queue:at_least_once MUST fail on double-apply!"
    );
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );
    assert!(
        combined.contains("INV_MW_MQ_IDEMPOTENT_charge_card"),
        "expected INV_MW_MQ_IDEMPOTENT_charge_card violation, got:\n{combined}"
    );

    // Passing under `queue:at_least_once_idempotent`
    let r = run_ilvm(&[
        "check",
        payment_buggy.to_str().unwrap(),
        "--env",
        "queue:at_least_once_idempotent",
    ]);
    assert!(
        r.status.success(),
        "payment_buggy under queue:at_least_once_idempotent MUST pass:\n{}{}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );

    // Fix 4b: User adds `idempotent(op_id)` to effect -> passes raw `queue:at_least_once`!
    let payment_idemp = tmp.join("payment_idemp.ilvm");
    fs::write(
        &payment_idemp,
        r#"module payment_idemp version 1

state Ledger {
  charged: bool = false,
  needs_reconcile: bool = false,
}

effects {
  mutating idempotent(op_id) charge_card(op_id: u64) -> ();
}

invariant INV_SAFE "Charged or reconciled" {
  !charged || !needs_reconcile
}

flow process_order(op_id: u64) requires !charged && !needs_reconcile {
  @charge
  perform charge_card(op_id) on {
    Rejected => { return Err("declined"); }
    Ambiguous => { needs_reconcile = true; return Err("ambiguous"); }
  };
  charged = true;
}
"#,
    )
    .unwrap();
    let r = run_ilvm(&[
        "check",
        payment_idemp.to_str().unwrap(),
        "--env",
        "queue:at_least_once",
    ]);
    assert!(
        r.status.success(),
        "payment_idemp with idempotent(op_id) MUST pass under queue:at_least_once:\n{}{}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );

    // App 5: Eventual Stale Read (`readonly` without `stale_allowed` weakened by `storage:eventual`)
    let profile_reader = tmp.join("profile_reader.ilvm");
    fs::write(
        &profile_reader,
        r#"module profile_reader version 1

type Status = enum { Active, Revoked }

state Session {
  status: Status = Active,
  bad_access: bool = false,
}

effects {
  readonly read_status(cur: Status) -> Status;
  mutating revoke() -> () apply { status = Revoked; };
  mutating grant() -> () apply {
    if status == Revoked {
      bad_access = true;
    }
  };
}

invariant INV_NO_REVOKED_ACCESS "Must never grant access after revocation" {
  !bad_access
}

flow do_revoke() requires status == Active {
  @rev
  perform revoke() on {
    Rejected | Ambiguous => { return Err("err"); }
  };
}

flow check_and_grant() {
  @rd
  let st = perform read_status(status) on {
    Rejected | Ambiguous => { return Err("err"); }
  };
  if st == Active {
    @gr
    perform grant() on {
      Rejected | Ambiguous => { return Err("err"); }
    };
  }
}
"#,
    )
    .unwrap();
    assert!(run_ilvm(&["check", profile_reader.to_str().unwrap()]).status.success());

    let r = run_ilvm(&[
        "check",
        profile_reader.to_str().unwrap(),
        "--env",
        "storage:eventual",
    ]);
    assert!(
        !r.status.success(),
        "profile_reader under storage:eventual MUST fail on stale read!"
    );
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );
    assert!(
        combined.contains("INV_NO_REVOKED_ACCESS"),
        "expected INV_NO_REVOKED_ACCESS violation, got:\n{combined}"
    );

    let r = run_ilvm(&[
        "check",
        profile_reader.to_str().unwrap(),
        "--env",
        "storage:linearizable",
    ]);
    assert!(
        r.status.success(),
        "profile_reader under storage:linearizable MUST pass:\n{}{}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );

    // App 6: Combined Multi-Layer Stack (`storage:si,cache:lookaside,queue:at_least_once`)
    let stack_buggy = tmp.join("checkout_stack_buggy.ilvm");
    fs::write(
        &stack_buggy,
        r#"module checkout_stack_buggy version 1

state Checkout {
  slot_a: bool = true,
  slot_b: bool = true,
  notified: bool = false,
}

effects {
  mutating send_receipt() -> ();
}

invariant INV_ONE_SLOT "At least one checkout slot remains active" {
  slot_a || slot_b
}

flow disable_a() requires slot_a && slot_b {
  if slot_b {
    slot_a = false;
  }
}

flow disable_b() requires slot_a && slot_b {
  if slot_a {
    slot_b = false;
  }
}

flow emit_receipt() requires !notified {
  @send
  perform send_receipt() on {
    Rejected | Ambiguous => { return Err("retry"); }
  };
  notified = true;
}
"#,
    )
    .unwrap();
    assert!(run_ilvm(&["check", stack_buggy.to_str().unwrap()]).status.success());

    let r = run_ilvm(&[
        "check",
        stack_buggy.to_str().unwrap(),
        "--env",
        "storage:si,cache:lookaside,queue:at_least_once",
    ]);
    assert!(
        !r.status.success(),
        "combined stack_buggy under storage:si,cache:lookaside,queue:at_least_once MUST fail!"
    );

    let stack_safe = tmp.join("checkout_stack_safe.ilvm");
    fs::write(
        &stack_safe,
        r#"module checkout_stack_safe version 1

state Checkout {
  slot_a: bool = true,
  slot_b: bool = true,
  notified: bool = false,
}

effects {
  mutating idempotent(op_id) send_receipt(op_id: u64) -> ();
}

invariant INV_ONE_SLOT "At least one checkout slot remains active" {
  slot_a || slot_b
}

flow disable_a() requires slot_a && slot_b {
  if slot_b {
    slot_a = false;
  }
}

flow disable_b() requires slot_a && slot_b {
  if slot_a {
    slot_b = false;
  }
}

flow emit_receipt(op_id: u64) requires !notified {
  @send
  perform send_receipt(op_id) on {
    Rejected | Ambiguous => { return Err("retry"); }
  };
  notified = true;
}
"#,
    )
    .unwrap();
    let r = run_ilvm(&[
        "check",
        stack_safe.to_str().unwrap(),
        "--env",
        "storage:ser,cache:lookaside-fenced,queue:at_least_once",
    ]);
    assert!(
        r.status.success(),
        "combined stack_safe under storage:ser,cache:lookaside-fenced,queue:at_least_once MUST pass:\n{}{}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}

// ---------------------------------------------------------------------------
// 2. Live 4-Language Consistency-Typed Middleware Ports, TCKs & Thin Adapters
// ---------------------------------------------------------------------------

#[test]
fn test_issue10_live_4lang_middleware_ports_tck_and_adapters() {
    let tmp = std::env::temp_dir().join(format!("ilvm_issue10_4lang_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    let out_dir = tmp.join("emitted");
    let build_out = run_ilvm(&[
        "build",
        "--emit",
        "middleware-port",
        "--lang",
        "rust,ts,go,java",
        "--adapter",
        "postgres,redis,kafka,etcd",
        "--out",
        out_dir.to_str().unwrap(),
    ]);
    assert!(
        build_out.status.success(),
        "ilvm build --emit middleware-port failed:\n{}{}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );

    // Verify all 4 port modules + 16 thin adapter skeletons exist
    for f in [
        "ilvm_middleware_ports.rs",
        "ilvm_middleware_ports.ts",
        "ilvm_middleware_ports.go",
        "IlvmMiddlewarePorts.java",
        "adapter_postgres.rs",
        "adapter_redis.rs",
        "adapter_kafka.rs",
        "adapter_etcd.rs",
        "adapter_postgres.ts",
        "adapter_redis.ts",
        "adapter_kafka.ts",
        "adapter_etcd.ts",
        "adapter_postgres.go",
        "adapter_redis.go",
        "adapter_kafka.go",
        "adapter_etcd.go",
        "PostgresPortAdapter.java",
        "RedisPortAdapter.java",
        "KafkaPortAdapter.java",
        "EtcdPortAdapter.java",
    ] {
        assert!(out_dir.join(f).exists(), "missing emitted artifact: {f}");
    }

    // Enforce AGENTS.md guardrail: emitted TS module must have ZERO external imports!
    let ts_src = fs::read_to_string(out_dir.join("ilvm_middleware_ports.ts")).unwrap();
    assert!(
        !ts_src.contains("import ") && !ts_src.contains("require("),
        "emitted TypeScript middleware port must have zero external imports"
    );

    // --- Live Execution 1: Rust (`rustc`) ---
    let rs_driver = tmp.join("rs_tck_driver.rs");
    let rs_port = fs::read_to_string(out_dir.join("ilvm_middleware_ports.rs")).unwrap();
    fs::write(
        &rs_driver,
        format!(
            "{rs_port}\nfn main() {{ verify_all_middleware_ports_conformance().expect(\"Rust 4-family TCK must pass\"); println!(\"RUST_4FAMILY_TCK_OK\"); }}\n"
        ),
    )
    .unwrap();
    let rs_bin = tmp.join(if cfg!(windows) {
        "rs_tck_driver.exe"
    } else {
        "rs_tck_driver"
    });
    let rc_compile = Command::new("rustc")
        .args([
            "--edition",
            "2021",
            rs_driver.to_str().unwrap(),
            "-o",
            rs_bin.to_str().unwrap(),
        ])
        .output()
        .expect("run rustc");
    assert!(
        rc_compile.status.success(),
        "rustc compile failed:\n{}",
        String::from_utf8_lossy(&rc_compile.stderr)
    );
    let rc_run = Command::new(&rs_bin).output().expect("run rust TCK binary");
    assert!(
        rc_run.status.success()
            && String::from_utf8_lossy(&rc_run.stdout).contains("RUST_4FAMILY_TCK_OK"),
        "Rust 4-family TCK failed:\n{}{}",
        String::from_utf8_lossy(&rc_run.stdout),
        String::from_utf8_lossy(&rc_run.stderr)
    );

    // --- Live Execution 2: TypeScript (`node --experimental-strip-types`) ---
    let ts_driver = tmp.join("ts_tck_driver.mts");
    fs::write(
        &ts_driver,
        format!(
            "{ts_src}\nverifyAllMiddlewarePortsConformance();\nconsole.log(\"TS_4FAMILY_TCK_OK\");\n"
        ),
    )
    .unwrap();
    let ts_run = Command::new("node")
        .args(["--experimental-strip-types", ts_driver.to_str().unwrap()])
        .output()
        .expect("run node");
    assert!(
        ts_run.status.success()
            && String::from_utf8_lossy(&ts_run.stdout).contains("TS_4FAMILY_TCK_OK"),
        "TypeScript 4-family TCK failed:\n{}{}",
        String::from_utf8_lossy(&ts_run.stdout),
        String::from_utf8_lossy(&ts_run.stderr)
    );

    // --- Live Execution 3: Go (`go test`) ---
    let go_dir = tmp.join("go_tck");
    fs::create_dir_all(&go_dir).unwrap();
    fs::write(go_dir.join("go.mod"), "module example.com/ilvmmw\n\ngo 1.21\n").unwrap();
    fs::copy(
        out_dir.join("ilvm_middleware_ports.go"),
        go_dir.join("ilvm_middleware_ports.go"),
    )
    .unwrap();
    fs::write(
        go_dir.join("tck_test.go"),
        r#"package ilvmmw

import "testing"

func TestAllMiddlewarePortsConformance(t *testing.T) {
	if err := VerifyAllMiddlewarePortsConformance(); err != nil {
		t.Fatalf("Go 4-family TCK failed: %v", err)
	}
}
"#,
    )
    .unwrap();
    let go_run = Command::new("go")
        .args(["test", "-v", "."])
        .current_dir(&go_dir)
        .output()
        .expect("run go test");
    assert!(
        go_run.status.success() && String::from_utf8_lossy(&go_run.stdout).contains("PASS"),
        "Go 4-family TCK failed:\n{}{}",
        String::from_utf8_lossy(&go_run.stdout),
        String::from_utf8_lossy(&go_run.stderr)
    );

    // --- Live Execution 4: Java (`javac` + `java`) ---
    let java_dir = tmp.join("java_tck");
    fs::create_dir_all(&java_dir).unwrap();
    fs::copy(
        out_dir.join("IlvmMiddlewarePorts.java"),
        java_dir.join("IlvmMiddlewarePorts.java"),
    )
    .unwrap();
    let javac_bin = find_java_tool("javac");
    let java_bin = find_java_tool("java");
    let javac_out = Command::new(&javac_bin)
        .arg("IlvmMiddlewarePorts.java")
        .current_dir(&java_dir)
        .output()
        .expect("run javac");
    assert!(
        javac_out.status.success(),
        "javac ({javac_bin}) failed:\n{}",
        String::from_utf8_lossy(&javac_out.stderr)
    );
    let java_run = Command::new(&java_bin)
        .arg("IlvmMiddlewarePorts")
        .current_dir(&java_dir)
        .output()
        .expect("run java");
    assert!(
        java_run.status.success()
            && String::from_utf8_lossy(&java_run.stdout).contains("JAVA_4FAMILY_TCK_OK"),
        "Java 4-family TCK failed:\n{}{}",
        String::from_utf8_lossy(&java_run.stdout),
        String::from_utf8_lossy(&java_run.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}

// ---------------------------------------------------------------------------
// 3. Jepsen / Elle JSONL History Auditing (`ilvm trace consistency`)
// ---------------------------------------------------------------------------

#[test]
fn test_issue10_jepsen_elle_jsonl_trace_consistency_audit() {
    let hist_dir = repo_root().join("examples").join("histories");

    // 1. Elle `list-append` G0 Dirty Write: fails RU, RC, SI, SER
    let g0 = hist_dir.join("elle_dirty_write_g0.jsonl");
    for model in ["ru", "rc", "si", "ser"] {
        let out = run_ilvm(&[
            "trace",
            "consistency",
            g0.to_str().unwrap(),
            "--model",
            model,
            "--format",
            "json",
        ]);
        assert!(!out.status.success(), "G0 must fail under {model}");
        let json = String::from_utf8_lossy(&out.stdout);
        assert!(json.contains("\"anomaly\": \"G0\""), "{model}: {json}");
    }

    // 2. Elle `list-append` Lost Update (G-SI): passes RC, fails SI & SER
    let lu = hist_dir.join("elle_lost_update.jsonl");
    let rc_ok = run_ilvm(&[
        "trace",
        "consistency",
        lu.to_str().unwrap(),
        "--model",
        "rc",
        "--format",
        "json",
    ]);
    assert!(
        rc_ok.status.success(),
        "Lost Update must pass RC:\n{}",
        String::from_utf8_lossy(&rc_ok.stdout)
    );
    for model in ["si", "ser"] {
        let out = run_ilvm(&[
            "trace",
            "consistency",
            lu.to_str().unwrap(),
            "--model",
            model,
            "--format",
            "json",
        ]);
        assert!(!out.status.success(), "Lost Update must fail under {model}");
        let json = String::from_utf8_lossy(&out.stdout);
        assert!(json.contains("\"anomaly\": \"G-SI\""), "{model}: {json}");
    }

    // 3. Elle `list-append` Write Skew (G2-item): passes RC & SI, fails SER
    let ws = hist_dir.join("elle_write_skew.jsonl");
    for model in ["rc", "si"] {
        let out = run_ilvm(&[
            "trace",
            "consistency",
            ws.to_str().unwrap(),
            "--model",
            model,
            "--format",
            "json",
        ]);
        assert!(
            out.status.success(),
            "Write Skew must pass {model}:\n{}",
            String::from_utf8_lossy(&out.stdout)
        );
    }
    let ser_fail = run_ilvm(&[
        "trace",
        "consistency",
        ws.to_str().unwrap(),
        "--model",
        "ser",
        "--format",
        "json",
    ]);
    assert!(!ser_fail.status.success(), "Write Skew must fail SER");
    let ser_json = String::from_utf8_lossy(&ser_fail.stdout);
    assert!(
        ser_json.contains("\"anomaly\": \"G2-item\""),
        "expected G2-item:\n{ser_json}"
    );

    // 4. Valid out-of-arrival-order Serializable Elle history with `info` indeterminate tx: PASSES SER!
    let valid_ser = hist_dir.join("elle_serializable_ok.jsonl");
    let ok = run_ilvm(&[
        "trace",
        "consistency",
        valid_ser.to_str().unwrap(),
        "--model",
        "ser",
        "--format",
        "json",
    ]);
    assert!(
        ok.status.success(),
        "Valid Serializable Elle history must pass SER (no false positive on out-of-order arrival or info tx):\n{}",
        String::from_utf8_lossy(&ok.stdout)
    );

    // 5. Jepsen KV `invoke`/`ok` Linearizability & Monotonic-Reads violation
    let kv_bad = hist_dir.join("jepsen_kv_non_linearizable.jsonl");
    let lin_fail = run_ilvm(&[
        "trace",
        "consistency",
        kv_bad.to_str().unwrap(),
        "--model",
        "linearizable",
        "--format",
        "json",
    ]);
    assert!(!lin_fail.status.success());
    assert!(String::from_utf8_lossy(&lin_fail.stdout).contains("NON_LINEARIZABLE"));

    let mr_fail = run_ilvm(&[
        "trace",
        "consistency",
        kv_bad.to_str().unwrap(),
        "--model",
        "mr",
        "--format",
        "json",
    ]);
    assert!(!mr_fail.status.success());
    assert!(String::from_utf8_lossy(&mr_fail.stdout).contains("\"anomaly\": \"MR\""));

    // 6. Inline edge cases: forked list-append prefixes, embedded aborted element (G1a),
    //    and valid linearizable Jepsen KV history with witness_order
    let tmp = std::env::temp_dir().join(format!("ilvm_issue10_elle_edge_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let forked = tmp.join("forked.jsonl");
    fs::write(
        &forked,
        r#"{"index":1,"process":0,"type":"ok","f":"txn","value":[["append","k",1]]}
{"index":2,"process":1,"type":"ok","f":"txn","value":[["append","k",2]]}
{"index":3,"process":2,"type":"ok","f":"txn","value":[["append","k",3]]}
{"index":4,"process":3,"type":"ok","f":"txn","value":[["r","k",[1,2]]]}
{"index":5,"process":4,"type":"ok","f":"txn","value":[["r","k",[1,3]]]}
"#,
    )
    .unwrap();
    let f_out = run_ilvm(&[
        "trace",
        "consistency",
        forked.to_str().unwrap(),
        "--model",
        "si",
        "--format",
        "json",
    ]);
    assert!(!f_out.status.success(), "forked list prefixes must fail!");
    assert!(String::from_utf8_lossy(&f_out.stdout).contains("Incompatible list-append order"));

    let embedded_g1a = tmp.join("embedded_g1a.jsonl");
    fs::write(
        &embedded_g1a,
        r#"{"index":1,"process":0,"type":"fail","f":"txn","value":[["append","k",1]]}
{"index":2,"process":1,"type":"ok","f":"txn","value":[["append","k",2]]}
{"index":3,"process":2,"type":"ok","f":"txn","value":[["r","k",[1,2]]]}
"#,
    )
    .unwrap();
    let g1a_out = run_ilvm(&[
        "trace",
        "consistency",
        embedded_g1a.to_str().unwrap(),
        "--model",
        "rc",
        "--format",
        "json",
    ]);
    assert!(!g1a_out.status.success(), "embedded aborted element must trigger G1a!");
    assert!(String::from_utf8_lossy(&g1a_out.stdout).contains("\"anomaly\": \"G1a\""));

    let kv_ok = tmp.join("jepsen_kv_ok.jsonl");
    fs::write(
        &kv_ok,
        r#"{"index":0,"time":1,"process":0,"type":"invoke","f":"write","key":"x","value":1}
{"index":1,"time":4,"process":1,"type":"invoke","f":"read","key":"x","value":null}
{"index":2,"time":5,"process":0,"type":"ok","f":"write","key":"x","value":1}
{"index":3,"time":6,"process":1,"type":"ok","f":"read","key":"x","value":0}
"#,
    )
    .unwrap();
    let kv_ok_out = run_ilvm(&[
        "trace",
        "consistency",
        kv_ok.to_str().unwrap(),
        "--model",
        "linearizable",
        "--format",
        "json",
    ]);
    assert!(
        kv_ok_out.status.success(),
        "concurrent read overlapping write MUST be linearizable:\n{}",
        String::from_utf8_lossy(&kv_ok_out.stdout)
    );
    assert!(String::from_utf8_lossy(&kv_ok_out.stdout).contains("\"witness_order\": [\"op3\", \"op2\"]"));

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_issue10_third_party_hardening_elle_tail_gnonadj_nemesis_and_cas_linearizability() {
    let tmp = std::env::temp_dir().join(format!("ilvm_issue10_tp_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // 1. Elle VLDB 2020 paper example (omitted `f` field + Unobserved-Write tail inference)
    //    AND `:process "nemesis"` fault-injection event skipped cleanly!
    let paper = tmp.join("elle_paper_nemesis.jsonl");
    fs::write(
        &paper,
        r#"{"index":0,"type":"info","f":"leave","process":"nemesis","value":"n1"}
{"index":1,"type":"ok","value":[["append",253,1],["append",253,3],["append",253,4],["append",255,2],["append",255,3],["append",255,4],["append",255,5],["append",256,1],["append",256,2]]}
{"index":3,"type":"ok","value":[["append",255,8],["r",253,[1,3,4]]]}
{"index":5,"type":"ok","value":[["append",256,4],["r",255,[2,3,4,5,8]],["r",256,[1,2,4]],["r",253,[1,3,4]]]}
{"index":7,"type":"ok","value":[["append",250,10],["r",253,[1,3,4]],["r",255,[2,3,4,5]],["append",256,3]]}
"#,
    )
    .unwrap();
    let paper_out = run_ilvm(&[
        "trace",
        "consistency",
        paper.to_str().unwrap(),
        "--model",
        "si",
        "--format",
        "json",
    ]);
    assert!(
        !paper_out.status.success(),
        "Elle paper-example MUST fail SI via unobserved-write tail inference:\n{}{}",
        String::from_utf8_lossy(&paper_out.stdout),
        String::from_utf8_lossy(&paper_out.stderr)
    );
    assert!(String::from_utf8_lossy(&paper_out.stdout).contains("\"anomaly\": \"G-SI\""));

    // 2. Strict `G-nonadjacent` SI cycle (2 non-adjacent `rw` edges separated by `wr`/`ww` edges):
    //    T1 -wr(a)-> T2 -rw(b)-> T3 -wr(c)-> T4 -rw(d)-> T1  => FORBIDDEN under SI!
    let g_nonadj = tmp.join("g_nonadjacent.jsonl");
    fs::write(
        &g_nonadj,
        r#"{"index":1,"process":0,"type":"ok","f":"txn","value":[["append","a",1],["append","d",1]]}
{"index":2,"process":1,"type":"ok","f":"txn","value":[["r","a",[1]],["r","b",[]]]}
{"index":3,"process":2,"type":"ok","f":"txn","value":[["append","b",1],["append","c",1]]}
{"index":4,"process":3,"type":"ok","f":"txn","value":[["r","c",[1]],["r","d",[]]]}
"#,
    )
    .unwrap();
    let gna_rc = run_ilvm(&[
        "trace",
        "consistency",
        g_nonadj.to_str().unwrap(),
        "--model",
        "rc",
        "--format",
        "json",
    ]);
    assert!(gna_rc.status.success(), "G-nonadjacent must pass RC");
    let gna_si = run_ilvm(&[
        "trace",
        "consistency",
        g_nonadj.to_str().unwrap(),
        "--model",
        "si",
        "--format",
        "json",
    ]);
    assert!(
        !gna_si.status.success(),
        "G-nonadjacent (2 non-adjacent rw edges) MUST fail SI:\n{}",
        String::from_utf8_lossy(&gna_si.stdout)
    );
    assert!(String::from_utf8_lossy(&gna_si.stdout).contains("\"anomaly\": \"G-SI\""));

    // 3. `rw-register` internal non-repeatable read (`INTERNAL`) + intra-tx WFR version order
    let rw_internal = tmp.join("rw_internal.jsonl");
    fs::write(
        &rw_internal,
        r#"{"index":1,"process":0,"type":"ok","f":"txn","value":[["r","x",1],["r","x",2]]}
"#,
    )
    .unwrap();
    let rwi_out = run_ilvm(&[
        "trace",
        "consistency",
        rw_internal.to_str().unwrap(),
        "--model",
        "si",
        "--format",
        "json",
    ]);
    assert!(!rwi_out.status.success());
    assert!(String::from_utf8_lossy(&rwi_out.stdout).contains("\"anomaly\": \"INTERNAL\""));

    let rw_wfr = tmp.join("rw_wfr.jsonl");
    fs::write(
        &rw_wfr,
        r#"{"index":1,"process":0,"type":"ok","f":"txn","value":[["r","y",1],["w","x",1],["w","y",2]]}
{"index":2,"process":1,"type":"ok","f":"txn","value":[["r","x",1],["r","y",1]]}
"#,
    )
    .unwrap();
    let wfr_out = run_ilvm(&[
        "trace",
        "consistency",
        rw_wfr.to_str().unwrap(),
        "--model",
        "si",
        "--format",
        "json",
    ]);
    assert!(!wfr_out.status.success(), "rw WFR G-single must fail SI");
    assert!(String::from_utf8_lossy(&wfr_out.stdout).contains("\"anomaly\": \"G-SI\""));

    // 4. Jepsen KV `:cas [from, to]` + `:fail` + unreturned `:info` Linearizability
    let cas_ok = tmp.join("jepsen_cas_ok.jsonl");
    fs::write(
        &cas_ok,
        r#"{"init":{"_reg":"null"}}
{"index":0,"time":0,"process":0,"type":"invoke","f":"write","value":1}
{"index":1,"time":1,"process":1,"type":"invoke","f":"cas","value":[1,2]}
{"index":2,"time":2,"process":2,"type":"invoke","f":"cas","value":[1,3]}
{"index":3,"time":3,"process":0,"type":"ok","f":"write","value":1}
{"index":4,"time":4,"process":1,"type":"ok","f":"cas","value":[1,2]}
{"index":5,"time":5,"process":2,"type":"fail","f":"cas","value":[1,3]}
{"index":6,"time":6,"process":3,"type":"invoke","f":"write","value":9}
{"index":7,"time":7,"process":4,"type":"invoke","f":"read","value":null}
{"index":8,"time":8,"process":4,"type":"ok","f":"read","value":9}
"#,
    )
    .unwrap();
    let cas_ok_out = run_ilvm(&[
        "trace",
        "consistency",
        cas_ok.to_str().unwrap(),
        "--model",
        "linearizable",
        "--format",
        "json",
    ]);
    assert!(
        cas_ok_out.status.success(),
        "valid CAS + unreturned write observed by read MUST linearize:\n{}",
        String::from_utf8_lossy(&cas_ok_out.stdout)
    );

    let cas_bad = tmp.join("jepsen_cas_bad.jsonl");
    fs::write(
        &cas_bad,
        r#"{"init":{"_reg":"null"}}
{"index":0,"time":0,"process":0,"type":"invoke","f":"write","value":1}
{"index":1,"time":1,"process":0,"type":"ok","f":"write","value":1}
{"index":2,"time":2,"process":1,"type":"invoke","f":"cas","value":[1,2]}
{"index":3,"time":3,"process":2,"type":"invoke","f":"cas","value":[1,3]}
{"index":4,"time":4,"process":1,"type":"ok","f":"cas","value":[1,2]}
{"index":5,"time":5,"process":2,"type":"ok","f":"cas","value":[1,3]}
"#,
    )
    .unwrap();
    let cas_bad_out = run_ilvm(&[
        "trace",
        "consistency",
        cas_bad.to_str().unwrap(),
        "--model",
        "linearizable",
        "--format",
        "json",
    ]);
    assert!(
        !cas_bad_out.status.success(),
        "double-succeeding CAS from same value MUST fail linearizability!"
    );
    assert!(String::from_utf8_lossy(&cas_bad_out.stdout).contains("NON_LINEARIZABLE"));

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_issue10_assume_guarantee_runtime_grounding_impacted_immune_and_safe() {
    let tmp = std::env::temp_dir().join(format!("ilvm_issue10_ground_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();
    let hist_dir = repo_root().join("examples").join("histories");

    // App A: Doctor On-Call (safe under SER, breaks under SI Write Skew!)
    let on_call = tmp.join("on_call.ilvm");
    fs::write(
        &on_call,
        r#"module on_call version 1
state OnCallRoster { alice_on_call: bool = true, bob_on_call: bool = true, }
invariant INV_AT_LEAST_ONE_ON_CALL "At least one doctor must stay on call" { alice_on_call || bob_on_call }
flow alice_leave() requires alice_on_call && bob_on_call { if bob_on_call { alice_on_call = false; } }
flow bob_leave() requires alice_on_call && bob_on_call { if alice_on_call { bob_on_call = false; } }
"#,
    )
    .unwrap();

    // App B: Conflict-materialized Doctor On-Call (IMMUNE even when SER degrades to SI!)
    let on_call_fenced = tmp.join("on_call_fenced.ilvm");
    fs::write(
        &on_call_fenced,
        r#"module on_call_fenced version 1
state OnCallRoster { alice_on_call: bool = true, bob_on_call: bool = true, roster_ver: u64 = 0, }
invariant INV_AT_LEAST_ONE_ON_CALL "At least one doctor must stay on call" { alice_on_call || bob_on_call }
flow alice_leave() requires alice_on_call && bob_on_call { if bob_on_call { alice_on_call = false; roster_ver = roster_ver + 1; } }
flow bob_leave() requires alice_on_call && bob_on_call { if alice_on_call { bob_on_call = false; roster_ver = roster_ver + 1; } }
"#,
    )
    .unwrap();

    // App C: Bank Account CAS (IMMUNE even when SI degrades to RC Lost Update!)
    let bank_cas = tmp.join("bank_cas.ilvm");
    fs::write(
        &bank_cas,
        r#"module bank_account_cas version 1
state Account { balance: u64 = 0, monotonic ver: u64 = 0, monotonic committed_deposits: u64 = 0, }
effects { readonly prepare_cas() -> (); }
invariant INV_NO_LOST_UPDATE "Committed deposits must equal final balance" { balance == committed_deposits }
flow deposit_cas() requires balance < 2 && committed_deposits < 2 {
  let snap_bal = balance; let snap_ver = ver;
  @cas_step perform prepare_cas() on { Rejected | Ambiguous => { return Err("retry"); } };
  if ver == snap_ver { balance = snap_bal + 1; ver = ver + 1; committed_deposits = committed_deposits + 1; }
}
"#,
    )
    .unwrap();

    // App D: Profile Reader (safe under Linearizable, breaks under Eventual stale read!)
    let profile_reader = tmp.join("profile_reader.ilvm");
    fs::write(
        &profile_reader,
        r#"module profile_reader version 1
type Status = enum { Active, Revoked }
state Session { status: Status = Active, bad_access: bool = false, }
effects {
  readonly read_status(cur: Status) -> Status;
  mutating revoke() -> () apply { status = Revoked; };
  mutating grant() -> () apply { if status == Revoked { bad_access = true; } };
}
invariant INV_NO_REVOKED_ACCESS "Must never grant access after revocation" { !bad_access }
flow do_revoke() requires status == Active { @rev perform revoke() on { Rejected | Ambiguous => { return Err("err"); } }; }
flow check_and_grant() {
  @rd let st = perform read_status(status) on { Rejected | Ambiguous => { return Err("err"); } };
  if st == Active { @gr perform grant() on { Rejected | Ambiguous => { return Err("err"); } }; }
}
"#,
    )
    .unwrap();

    // 1. SAFE: valid SER trace + on_call under storage:ser -> ASSUMPTION_HELD_APP_SAFE (exit 0)
    let r_safe = run_ilvm(&[
        "trace",
        "consistency",
        hist_dir.join("elle_serializable_ok.jsonl").to_str().unwrap(),
        "--spec",
        on_call.to_str().unwrap(),
        "--env",
        "storage:ser",
        "--format",
        "json",
    ]);
    assert!(r_safe.status.success(), "expected SAFE: {:?}", r_safe);
    let j_safe = String::from_utf8_lossy(&r_safe.stdout);
    assert!(j_safe.contains("\"verdict\": \"ASSUMPTION_HELD_APP_SAFE\""), "{j_safe}");

    // 2. IMPACTED: Elle Write Skew trace breaks SER -> degrades to SI -> kernel catches INV_AT_LEAST_ONE_ON_CALL!
    let r_imp = run_ilvm(&[
        "trace",
        "consistency",
        hist_dir.join("elle_write_skew.jsonl").to_str().unwrap(),
        "--spec",
        on_call.to_str().unwrap(),
        "--env",
        "storage:ser",
        "--format",
        "json",
    ]);
    assert!(!r_imp.status.success(), "IMPACTED must exit non-zero");
    let j_imp = String::from_utf8_lossy(&r_imp.stdout);
    assert!(j_imp.contains("\"verdict\": \"ASSUMPTION_BROKEN_APP_IMPACTED\""), "{j_imp}");
    assert!(j_imp.contains("\"observed_storage\": \"storage:si\""), "{j_imp}");
    assert!(j_imp.contains("\"broken_invariant\": \"INV_AT_LEAST_ONE_ON_CALL\""), "{j_imp}");

    // 3. IMMUNE: Same broken DB trace (SER -> SI), but conflict-materialized app STILL PASSES in kernel!
    let r_imm = run_ilvm(&[
        "trace",
        "consistency",
        hist_dir.join("elle_write_skew.jsonl").to_str().unwrap(),
        "--spec",
        on_call_fenced.to_str().unwrap(),
        "--env",
        "storage:ser",
        "--format",
        "json",
    ]);
    assert!(r_imm.status.success(), "IMMUNE should exit 0 without --strict-assumption:\n{}", String::from_utf8_lossy(&r_imm.stdout));
    let j_imm = String::from_utf8_lossy(&r_imm.stdout);
    assert!(j_imm.contains("\"verdict\": \"ASSUMPTION_BROKEN_APP_IMMUNE\""), "{j_imm}");
    assert!(j_imm.contains("\"assumption_held\": false"), "{j_imm}");
    assert!(j_imm.contains("\"app_impacted\": false"), "{j_imm}");

    // Same IMMUNE case with `--strict-assumption` fails closed (exit 1)!
    let r_imm_strict = run_ilvm(&[
        "trace",
        "consistency",
        hist_dir.join("elle_write_skew.jsonl").to_str().unwrap(),
        "--spec",
        on_call_fenced.to_str().unwrap(),
        "--env",
        "storage:ser",
        "--strict-assumption",
    ]);
    assert!(!r_imm_strict.status.success(), "--strict-assumption must fail on IMMUNE");

    // 4. IMMUNE (SI -> RC): Elle Lost Update breaks SI, degrades to RC, yet CAS app is formally IMMUNE!
    let r_cas_imm = run_ilvm(&[
        "trace",
        "consistency",
        hist_dir.join("elle_lost_update.jsonl").to_str().unwrap(),
        "--spec",
        bank_cas.to_str().unwrap(),
        "--env",
        "storage:si",
        "--format",
        "json",
    ]);
    assert!(r_cas_imm.status.success());
    let j_cas = String::from_utf8_lossy(&r_cas_imm.stdout);
    assert!(j_cas.contains("\"verdict\": \"ASSUMPTION_BROKEN_APP_IMMUNE\""), "{j_cas}");
    assert!(j_cas.contains("\"observed_storage\": \"storage:rc\""), "{j_cas}");

    // 5. IMPACTED (Linearizable -> Eventual): Jepsen non-linearizable trace breaks profile_reader!
    let r_lin_imp = run_ilvm(&[
        "trace",
        "consistency",
        hist_dir.join("jepsen_kv_non_linearizable.jsonl").to_str().unwrap(),
        "--spec",
        profile_reader.to_str().unwrap(),
        "--env",
        "storage:linearizable",
        "--format",
        "json",
    ]);
    assert!(!r_lin_imp.status.success());
    let j_lin = String::from_utf8_lossy(&r_lin_imp.stdout);
    assert!(j_lin.contains("\"verdict\": \"ASSUMPTION_BROKEN_APP_IMPACTED\""), "{j_lin}");
    assert!(j_lin.contains("\"observed_storage\": \"storage:eventual\""), "{j_lin}");
    assert!(j_lin.contains("\"broken_invariant\": \"INV_NO_REVOKED_ACCESS\""), "{j_lin}");

    let _ = fs::remove_dir_all(&tmp);
}
