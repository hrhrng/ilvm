//! End-to-End Integration Suite for Issue #17:
//! Production Trace Bridge — OpenTelemetry (OTLP JSON) & Structured Log Adapters +
//! Live `observe()` / `observe_shadow_jsonl()` Probes -> `ilvm trace check / cov / mine / diff / consistency`
//! with 100% `secret<T>` PII redaction verification.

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
fn test_issue17_otel_and_structured_logs_to_check_cov_mine_and_consistency() {
    let root = repo_root();
    let spec = root.join("examples/sandbox_migrate_v1.ilvm");
    let tmp = std::env::temp_dir().join(format!("ilvm_issue17_otel_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // 1. Real OTLP JSON export (spans intentionally unsorted to prove deterministic timestamp sorting!)
    let otel_file = tmp.join("migrate_otel.json");
    fs::write(
        &otel_file,
        r#"{
  "resourceSpans": [
    {
      "resource": {
        "attributes": [
          {"key": "service.name", "value": {"stringValue": "sandbox-orchestrator"}}
        ]
      },
      "scopeSpans": [
        {
          "spans": [
            {
              "traceId": "4bf92f3577b34da6a3ce929d0e0e4736",
              "spanId": "0005",
              "name": "@start_target",
              "startTimeUnixNano": "1700000005000",
              "endTimeUnixNano": "1700000005900",
              "attributes": [
                {"key": "ilvm.kind", "value": {"stringValue": "effect_ok"}},
                {"key": "ilvm.effect", "value": {"stringValue": "start_on"}},
                {"key": "ilvm.checkpoint", "value": {"stringValue": "start_target"}},
                {"key": "ilvm.state.owner", "value": {"stringValue": "NodeB"}},
                {"key": "ilvm.state.phase", "value": {"stringValue": "Running"}},
                {"key": "ilvm.state.fence", "value": {"intValue": "2"}}
              ]
            },
            {
              "traceId": "4bf92f3577b34da6a3ce929d0e0e4736",
              "spanId": "0001",
              "name": "migrate",
              "startTimeUnixNano": "1700000001000",
              "endTimeUnixNano": "1700000001500",
              "attributes": [
                {"key": "ilvm.kind", "value": {"stringValue": "start"}},
                {"key": "ilvm.flow", "value": {"stringValue": "migrate"}},
                {"key": "ilvm.arg.target", "value": {"stringValue": "NodeB"}},
                {"key": "ilvm.state.phase", "value": {"stringValue": "Migrating"}},
                {"key": "ilvm.state.fence", "value": {"intValue": "1"}}
              ]
            },
            {
              "traceId": "4bf92f3577b34da6a3ce929d0e0e4736",
              "spanId": "0003",
              "name": "@snapshot",
              "startTimeUnixNano": "1700000003000",
              "endTimeUnixNano": "1700000003500",
              "attributes": [
                {"key": "ilvm.kind", "value": {"stringValue": "effect_ok"}},
                {"key": "ilvm.effect", "value": {"stringValue": "checkpoint"}},
                {"key": "ilvm.value", "value": {"stringValue": "snap-001"}}
              ]
            },
            {
              "traceId": "4bf92f3577b34da6a3ce929d0e0e4736",
              "spanId": "0002",
              "name": "@bump",
              "startTimeUnixNano": "1700000002000",
              "endTimeUnixNano": "1700000002500",
              "attributes": [
                {"key": "ilvm.kind", "value": {"stringValue": "effect_ok"}},
                {"key": "ilvm.effect", "value": {"stringValue": "bump_fence"}},
                {"key": "ilvm.value", "value": {"intValue": "2"}},
                {"key": "ilvm.state.fence", "value": {"intValue": "2"}}
              ]
            },
            {
              "traceId": "4bf92f3577b34da6a3ce929d0e0e4736",
              "spanId": "0004",
              "name": "@fence_old",
              "startTimeUnixNano": "1700000004000",
              "endTimeUnixNano": "1700000004500",
              "attributes": [
                {"key": "ilvm.kind", "value": {"stringValue": "effect_ok"}},
                {"key": "ilvm.effect", "value": {"stringValue": "fence_node"}}
              ]
            }
          ]
        }
      ]
    }
  ]
}"#,
    )
    .unwrap();

    let otel_jsonl = tmp.join("migrate_otel.jsonl");
    let ing_otel = Command::new(ilvm_bin())
        .args([
            "trace",
            "ingest",
            otel_file.to_str().unwrap(),
            "--spec",
            spec.to_str().unwrap(),
            "--out",
            otel_jsonl.to_str().unwrap(),
            "--stats-json",
        ])
        .output()
        .expect("ingest otel");
    assert!(
        ing_otel.status.success(),
        "otel ingest failed: {}",
        String::from_utf8_lossy(&ing_otel.stderr)
    );
    let ing_stats = String::from_utf8_lossy(&ing_otel.stdout);
    assert!(
        ing_stats.contains("\"format\":\"otel\"")
            && ing_stats.contains("\"target\":\"trace\"")
            && ing_stats.contains("\"events_out\":5"),
        "unexpected otel stats: {ing_stats}"
    );

    // 2. Structured JSON service logs fixture (zap / tracing-subscriber style)
    let log_file = tmp.join("migrate_structured.log");
    fs::write(
        &log_file,
        r#"{"ts":10,"level":"INFO","trace_id":"req-log-1","msg":"flow_start","fields":{"kind":"start","flow":"migrate","args":{"target":"NodeB"},"expect_state":{"phase":"Migrating","fence":1}}}
{"ts":20,"level":"INFO","trace_id":"req-log-1","msg":"eff","fields":{"kind":"effect_ok","effect":"bump_fence","value":2,"expect_state":{"fence":2}}}
{"ts":30,"level":"INFO","trace_id":"req-log-1","msg":"eff","fields":{"kind":"effect_ok","effect":"checkpoint","value":"snap-002"}}
{"ts":40,"level":"INFO","trace_id":"req-log-1","msg":"eff","fields":{"kind":"effect_ok","effect":"fence_node"}}
{"ts":50,"level":"INFO","trace_id":"req-log-1","msg":"eff","fields":{"kind":"effect_ok","effect":"start_on","expect_state":{"owner":"NodeB","phase":"Running","fence":2}}}
"#,
    )
    .unwrap();
    let log_jsonl = tmp.join("migrate_log.jsonl");
    let ing_log = Command::new(ilvm_bin())
        .args([
            "trace",
            "ingest",
            log_file.to_str().unwrap(),
            "--spec",
            spec.to_str().unwrap(),
            "--out",
            log_jsonl.to_str().unwrap(),
        ])
        .output()
        .expect("ingest log");
    assert!(
        ing_log.status.success(),
        "log ingest failed: {}",
        String::from_utf8_lossy(&ing_log.stderr)
    );

    // Feed BOTH ingested traces into `ilvm trace check`, `ilvm trace cov`, and `ilvm trace mine`!
    for path in [&otel_jsonl, &log_jsonl] {
        let chk = Command::new(ilvm_bin())
            .args([
                "trace",
                "check",
                spec.to_str().unwrap(),
                path.to_str().unwrap(),
            ])
            .output()
            .expect("trace check");
        assert!(
            chk.status.success(),
            "trace check failed on {}:\n{}\n{}",
            path.display(),
            String::from_utf8_lossy(&chk.stdout),
            String::from_utf8_lossy(&chk.stderr)
        );
    }

    let cov = Command::new(ilvm_bin())
        .args([
            "trace",
            "cov",
            spec.to_str().unwrap(),
            otel_jsonl.to_str().unwrap(),
            log_jsonl.to_str().unwrap(),
            "--min-checkpoint-pct",
            "100",
        ])
        .output()
        .expect("trace cov");
    assert!(
        cov.status.success(),
        "trace cov failed:\n{}\n{}",
        String::from_utf8_lossy(&cov.stdout),
        String::from_utf8_lossy(&cov.stderr)
    );

    let mine = Command::new(ilvm_bin())
        .args([
            "trace",
            "mine",
            otel_jsonl.to_str().unwrap(),
            log_jsonl.to_str().unwrap(),
            "--spec",
            spec.to_str().unwrap(),
        ])
        .output()
        .expect("trace mine");
    assert!(
        mine.status.success(),
        "trace mine failed:\n{}\n{}",
        String::from_utf8_lossy(&mine.stdout),
        String::from_utf8_lossy(&mine.stderr)
    );

    // 3. OTLP JSON -> `ilvm trace consistency --model linearizable` (both valid & violation!)
    let otel_hist_bad = tmp.join("kv_bad_otel.json");
    fs::write(
        &otel_hist_bad,
        r#"{
  "resourceSpans": [{
    "scopeSpans": [{
      "spans": [
        {
          "traceId": "sess-1", "spanId": "w1", "name": "kv.write",
          "startTimeUnixNano": "10", "endTimeUnixNano": "20",
          "attributes": [
            {"key": "ilvm.kind", "value": {"stringValue": "write"}},
            {"key": "ilvm.key", "value": {"stringValue": "balance"}},
            {"key": "ilvm.value", "value": {"stringValue": "100"}}
          ]
        },
        {
          "traceId": "sess-2", "spanId": "r1", "name": "kv.read",
          "startTimeUnixNano": "30", "endTimeUnixNano": "40",
          "attributes": [
            {"key": "ilvm.kind", "value": {"stringValue": "read"}},
            {"key": "ilvm.key", "value": {"stringValue": "balance"}},
            {"key": "ilvm.value", "value": {"stringValue": "0"}}
          ]
        }
      ]
    }]
  }]
}"#,
    )
    .unwrap();
    let hist_jsonl = tmp.join("kv_bad.jsonl");
    let ing_hist = Command::new(ilvm_bin())
        .args([
            "trace",
            "ingest",
            otel_hist_bad.to_str().unwrap(),
            "--target",
            "consistency",
            "--out",
            hist_jsonl.to_str().unwrap(),
        ])
        .output()
        .expect("ingest consistency");
    assert!(ing_hist.status.success());

    let cons = Command::new(ilvm_bin())
        .args([
            "trace",
            "consistency",
            hist_jsonl.to_str().unwrap(),
            "--model",
            "linearizable",
        ])
        .output()
        .expect("trace consistency");
    let cons_all = format!(
        "{}\n{}",
        String::from_utf8_lossy(&cons.stdout),
        String::from_utf8_lossy(&cons.stderr)
    );
    assert!(
        !cons.status.success() && cons_all.contains("NON_LINEARIZABLE"),
        "stale read after write in OTel trace must fail linearizability:\n{cons_all}"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_issue17_live_observe_shadow_probe_otel_ingest_zero_pii_and_trace_diff_quotienting() {
    let root = repo_root();
    let spec = root.join("examples/frontend_checkout_flow.ilvm");
    let tmp = std::env::temp_dir().join(format!("ilvm_issue17_live_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // 1. Build live Rust core with `--shadow-probe` (`observe_shadow_jsonl`) for `frontend_checkout_flow.ilvm`
    let build = Command::new(ilvm_bin())
        .args([
            "build",
            spec.to_str().unwrap(),
            "--emit",
            "rust",
            "--shadow-probe",
            "--out",
            tmp.to_str().unwrap(),
        ])
        .output()
        .expect("build shadow-probe rust core");
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );

    let lib_rlib = tmp.join("libcheckout.rlib");
    let rustc_lib = Command::new("rustc")
        .args([
            "-O",
            "--edition=2024",
            "--crate-type=lib",
            "--crate-name=checkout",
            tmp.join("frontend_checkout_flow_v1.rs").to_str().unwrap(),
            "-o",
            lib_rlib.to_str().unwrap(),
        ])
        .output()
        .expect("compile checkout rlib");
    assert!(
        rustc_lib.status.success(),
        "rustc checkout lib failed:\n{}",
        String::from_utf8_lossy(&rustc_lib.stderr)
    );

    // 2. Compile & run a live dual-service harness emitting OTel OTLP JSON & structured logs
    //    carrying real `secret<string>` PII (`auth_token = "sk-live-SUPER-SECRET-PII-99999"`),
    //    AND measure `observe()` vs `step_into()` overhead!
    let harness_rs = tmp.join("live_service.rs");
    let old_otel = tmp.join("old_service_otel.json");
    let new_otel = tmp.join("new_service_otel.json");
    fs::write(
        &harness_rs,
        r###"
extern crate checkout;
use std::fs;
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let old_out = &args[1];
    let new_out = &args[2];
    let raw_secret = "sk-live-SUPER-SECRET-PII-99999";

    // Measure `step_into` vs `observe` overhead over 200,000 steps
    let iters = 100_000usize;
    let mut m1 = checkout::Machine::new();
    let t0 = Instant::now();
    for _ in 0..iters {
        let _ = m1.step_into(
            checkout::Input::StartSubmitCheckout { submitted_cart: checkout::CartPayload },
            |_| {},
        );
        let _ = m1.step_into(
            checkout::Input::Resume(checkout::EffectOutcome::ValidateCartOk(false)),
            |_| {},
        );
        std::hint::black_box(&m1);
    }
    let step_ns = t0.elapsed().as_nanos() as f64 / (iters * 2) as f64;

    let mut m2 = checkout::Machine::new();
    let t1 = Instant::now();
    for _ in 0..iters {
        let _ = m2.observe(
            checkout::Input::StartSubmitCheckout { submitted_cart: checkout::CartPayload },
            checkout::OnViolation::FailFast,
            |_| {},
            |ev| panic!("violation: {ev:?}"),
        );
        let _ = m2.observe(
            checkout::Input::Resume(checkout::EffectOutcome::ValidateCartOk(false)),
            checkout::OnViolation::FailFast,
            |_| {},
            |ev| panic!("violation: {ev:?}"),
        );
        std::hint::black_box(&m2);
    }
    let observe_ns = t1.elapsed().as_nanos() as f64 / (iters * 2) as f64;
    println!("OBSERVE_OVERHEAD step_into_ns={step_ns:.2} observe_ns={observe_ns:.2} delta_ns={:.2}", observe_ns - step_ns);

    // Emit 50 paired live requests as OTel OTLP JSON spans wrapping `observe_shadow_jsonl()`
    // PLUS a raw `ilvm.state.auth_token` attribute containing real secret PII!
    let mut old_spans = Vec::new();
    let mut new_spans = Vec::new();

    for req_i in 0..50usize {
        let req_id = format!("req-{req_i:04}");
        let mut old_m = checkout::Machine::new();
        let mut new_m = checkout::Machine::new();

        // Both start checkout cleanly -> parked at @validate_cart
        let old_rec = old_m
            .observe_shadow_jsonl(
                &req_id,
                &["tier=pro"],
                checkout::Input::StartSubmitCheckout { submitted_cart: checkout::CartPayload },
                checkout::OnViolation::FailFast,
                |_| {},
                |ev| panic!("old violation: {ev:?}"),
            )
            .unwrap();
        assert!(old_rec.contains("\"checkpoint\":\"validate_cart\""));

        let _ = new_m
            .observe_shadow_jsonl(
                &req_id,
                &["tier=pro"],
                checkout::Input::StartSubmitCheckout { submitted_cart: checkout::CartPayload },
                checkout::OnViolation::FailFast,
                |_| {},
                |ev| panic!("new violation: {ev:?}"),
            )
            .unwrap();

        // Now diverge: old accepts cart (`Charging`), buggy new rejects cart (`Editing`)
        let old_rec2 = old_m
            .observe_shadow_jsonl(
                &req_id,
                &["tier=pro"],
                checkout::Input::Resume(checkout::EffectOutcome::ValidateCartOk(true)),
                checkout::OnViolation::FailFast,
                |_| {},
                |ev| panic!("old violation 2: {ev:?}"),
            )
            .unwrap();
        let new_rec2 = new_m
            .observe_shadow_jsonl(
                &req_id,
                &["tier=pro"],
                checkout::Input::Resume(checkout::EffectOutcome::ValidateCartOk(false)),
                checkout::OnViolation::FailFast,
                |_| {},
                |ev| panic!("new violation 2: {ev:?}"),
            )
            .unwrap();
        assert!(old_rec2.contains("\"outcome\":\"parked\""));
        assert!(new_rec2.contains("\"outcome\":\"finished_err\""));

        let ts = 1_700_000_000_000u64 + (req_i as u64) * 1000;
        old_spans.push(format!(
            r#"{{"traceId":"{req_id}","spanId":"old-{req_i:04}","name":"@validate_cart","startTimeUnixNano":"{ts}","endTimeUnixNano":"{}","attributes":[{{"key":"ilvm.kind","value":{{"stringValue":"checkpoint"}}}},{{"key":"ilvm.checkpoint","value":{{"stringValue":"validate_cart"}}}},{{"key":"ilvm.outcome","value":{{"stringValue":"parked"}}}},{{"key":"ilvm.env_outcome","value":{{"stringValue":"ok"}}}},{{"key":"ilvm.features","value":{{"arrayValue":{{"values":[{{"stringValue":"tier=pro"}}]}} }}}},{{"key":"ilvm.state.phase","value":{{"stringValue":"Charging"}}}},{{"key":"ilvm.state.auth_token","value":{{"stringValue":"{raw_secret}"}}}}]}}"#,
            ts + 10
        ));
        new_spans.push(format!(
            r#"{{"traceId":"{req_id}","spanId":"new-{req_i:04}","name":"@validate_cart","startTimeUnixNano":"{ts}","endTimeUnixNano":"{}","attributes":[{{"key":"ilvm.kind","value":{{"stringValue":"checkpoint"}}}},{{"key":"ilvm.checkpoint","value":{{"stringValue":"validate_cart"}}}},{{"key":"ilvm.outcome","value":{{"stringValue":"finished_err"}}}},{{"key":"ilvm.env_outcome","value":{{"stringValue":"ok"}}}},{{"key":"ilvm.features","value":{{"arrayValue":{{"values":[{{"stringValue":"tier=pro"}}]}} }}}},{{"key":"ilvm.state.phase","value":{{"stringValue":"Editing"}}}},{{"key":"ilvm.state.auth_token","value":{{"stringValue":"{raw_secret}"}}}}]}}"#,
            ts + 10
        ));
    }

    let wrap = |spans: Vec<String>| {
        format!(
            r#"{{"resourceSpans":[{{"scopeSpans":[{{"spans":[{}]}}]}}]}}"#,
            spans.join(",")
        )
    };
    fs::write(old_out, wrap(old_spans)).unwrap();
    fs::write(new_out, wrap(new_spans)).unwrap();
}
"###,
    )
    .unwrap();

    let svc_bin = tmp.join("live_service_bin");
    let rustc_bin = Command::new("rustc")
        .args([
            "-O",
            "--edition=2024",
            "--extern",
            &format!("checkout={}", lib_rlib.display()),
            harness_rs.to_str().unwrap(),
            "-o",
            svc_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile live service");
    assert!(
        rustc_bin.status.success(),
        "rustc live service failed:\n{}",
        String::from_utf8_lossy(&rustc_bin.stderr)
    );

    let run_svc = Command::new(&svc_bin)
        .args([old_otel.to_str().unwrap(), new_otel.to_str().unwrap()])
        .output()
        .expect("run live service");
    assert!(
        run_svc.status.success(),
        "live service failed: {}",
        String::from_utf8_lossy(&run_svc.stderr)
    );
    println!("{}", String::from_utf8_lossy(&run_svc.stdout).trim());

    // 3. Ingest both OTel exports using `--spec examples/frontend_checkout_flow.ilvm` (auto-reads `secret<string> auth_token`!)
    let old_jsonl = tmp.join("old_ingested.jsonl");
    let new_jsonl = tmp.join("new_ingested.jsonl");
    for (src_f, dst_f) in [(&old_otel, &old_jsonl), (&new_otel, &new_jsonl)] {
        let ing = Command::new(ilvm_bin())
            .args([
                "trace",
                "ingest",
                src_f.to_str().unwrap(),
                "--spec",
                spec.to_str().unwrap(),
                "--out",
                dst_f.to_str().unwrap(),
                "--stats-json",
            ])
            .output()
            .expect("ingest shadow otel");
        assert!(
            ing.status.success(),
            "ingest failed: {}",
            String::from_utf8_lossy(&ing.stderr)
        );
        let stats = String::from_utf8_lossy(&ing.stdout);
        assert!(
            stats.contains("\"secret_values_redacted\":50"),
            "must redact all 50 secret<string> auth_token values (100% rate): {stats}"
        );
        let emitted = fs::read_to_string(dst_f).unwrap();
        assert!(
            !emitted.contains("sk-live-SUPER-SECRET-PII-99999"),
            "ZERO raw secret<T> PII allowed in ingested JSONL!"
        );
    }

    // 4. Feed ingested JSONLs into `ilvm trace diff` -> 50 diverging requests quotient to 1 canonical fingerprint with 0 PII!
    let diff = Command::new(ilvm_bin())
        .args([
            "trace",
            "diff",
            old_jsonl.to_str().unwrap(),
            new_jsonl.to_str().unwrap(),
            "--spec",
            spec.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .expect("trace diff");
    let diff_out = String::from_utf8_lossy(&diff.stdout);
    assert!(
        !diff.status.success()
            && diff_out.contains("\"diverging_requests\": 50")
            && diff_out.contains("\"hit_count\": 50")
            && !diff_out.contains("sk-live-SUPER-SECRET-PII-99999"),
        "expected 50 live diverging requests quotiented into 1 cluster with 0 PII:\n{diff_out}\n{}",
        String::from_utf8_lossy(&diff.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}
