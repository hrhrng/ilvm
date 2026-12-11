//! Permanent Pillar 9 CLI & 6-Kernel Paranoid Proof Attestation Integration Tests:
//! - `ilvm tv-check` (real-source Rust/TS/Go/Java AST extraction + TV Lean emission)
//! - `ilvm check --emit-lean-lowering` (event-labeled certified CPS lowering)
//! - `ilvm attest-lean --paranoid` (6 independent kernels: `Lean paranoid`, `lean4lean`,
//!   `nanoda`, `con-leche`, `con-ron`, `Lean default`)
//! - Anti-vacuity negatives: `sorry` proof and forged `axiom` proof MUST be rejected!

use std::path::{Path, PathBuf};
use std::process::Command;

fn ilvm_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_ilvm"))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn find_lean() -> Option<String> {
    if let Ok(p) = std::env::var("ILVM_LEAN_BIN")
        && Path::new(&p).is_file()
    {
        return Some(p);
    }
    if let Ok(home) = std::env::var("HOME") {
        let cand = format!("{home}/.elan/bin/lean");
        if Path::new(&cand).is_file() {
            return Some(cand);
        }
    }
    None
}

#[test]
fn pillar9_cli_tv_check_and_lowering_and_6kernel_attestation() {
    let ilvm = ilvm_bin();
    let root = repo_root();
    let spec = root.join("examples/sandbox_migrate_v1.ilvm");
    let tmp = std::env::temp_dir().join(format!("ilvm_p9_cli_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    // 1. Emit real Rust code via `ilvm build`
    let gen_dir = tmp.join("gen");
    let st = Command::new(&ilvm)
        .args([
            "build",
            spec.to_str().unwrap(),
            "--emit",
            "rust",
            "--out",
            gen_dir.to_str().unwrap(),
        ])
        .status()
        .unwrap();
    assert!(st.success(), "ilvm build --emit rust failed");
    let rs_file = gen_dir.join("sandbox_migrate_v1.rs");
    assert!(rs_file.is_file());

    // 2. Run `ilvm tv-check --format json`
    let tv_dir = tmp.join("tv");
    let tv_out = Command::new(&ilvm)
        .args([
            "tv-check",
            spec.to_str().unwrap(),
            "--target-file",
            rs_file.to_str().unwrap(),
            "--emit-lean",
            tv_dir.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert!(
        tv_out.status.success(),
        "ilvm tv-check failed: {}",
        String::from_utf8_lossy(&tv_out.stderr)
    );
    let tv_stdout = String::from_utf8_lossy(&tv_out.stdout);
    assert!(tv_stdout.contains("\"language\": \"Rust\""));
    assert!(tv_stdout.contains("\"bitmask_sets\": 1"));
    let tv_lean = tv_dir.join("sandbox_migrate_v1_rust_tv.lean");
    assert!(tv_lean.is_file());

    // 3. Run `ilvm check --emit-lean-lowering`
    let low_dir = tmp.join("low");
    let low_out = Command::new(&ilvm)
        .args([
            "check",
            spec.to_str().unwrap(),
            "--emit-lean-lowering",
            low_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        low_out.status.success(),
        "ilvm check --emit-lean-lowering failed: {}",
        String::from_utf8_lossy(&low_out.stderr)
    );
    let low_lean = low_dir.join("sandbox_migrate_v1_lowering.lean");
    assert!(low_lean.is_file());

    // 4. If Lean 4.36+ is installed, run 6-kernel paranoid attestation + tampered negatives!
    if let Some(lean_bin) = find_lean() {
        // 4a. Attest Pillar 9a Real-Source Rust TV proof across ALL 6 independent kernels
        // AND persist its standalone `.ndjson` proof cone (`--export-out`).
        let tv_export = tmp.join("sandbox_rust_tv.ndjson");
        let att_tv = Command::new(&ilvm)
            .args([
                "attest-lean",
                tv_lean.to_str().unwrap(),
                "--theorems",
                "SandboxMigrateV1.tv_compiled_exec_safety,SandboxMigrateV1.tv_execStep_sound,SandboxMigrateV1.tv_execStep_complete,SandboxMigrateV1.tv_invariants_exact,SandboxMigrateV1.tv_init_refines",
                "--paranoid",
                "--export-out",
                tv_export.to_str().unwrap(),
                "--lean-bin",
                &lean_bin,
                "--format",
                "json",
            ])
            .output()
            .unwrap();
        let att_tv_s = String::from_utf8_lossy(&att_tv.stdout);
        assert!(
            att_tv.status.success(),
            "6-kernel attestation failed on TV proof:\n{att_tv_s}\n{}",
            String::from_utf8_lossy(&att_tv.stderr)
        );
        assert!(att_tv_s.contains("\"passed\": true"));
        assert!(att_tv_s.contains("\"mode\": \"compile_and_export\""));
        assert!(att_tv_s.contains("\"kernels_count\": 6"));
        assert!(att_tv_s.contains("\"lean4lean\""));
        assert!(att_tv_s.contains("\"nanoda\""));
        assert!(att_tv_s.contains("\"con-leche\""));
        assert!(att_tv_s.contains("\"con-ron\""));
        assert!(att_tv_s.contains("\"forbidden_axioms\": []"));
        assert!(
            tv_export.is_file(),
            "expected --export-out .ndjson file to be persisted"
        );

        // 4a-offline. Decoupled verification from archived `.ndjson` ONLY (no `.lean` file!)
        let att_offline = Command::new(&ilvm)
            .args([
                "attest-lean",
                "--from-export",
                tv_export.to_str().unwrap(),
                "--paranoid",
                "--lean-bin",
                &lean_bin,
                "--format",
                "json",
            ])
            .output()
            .unwrap();
        let att_offline_s = String::from_utf8_lossy(&att_offline.stdout);
        assert!(
            att_offline.status.success(),
            "decoupled --from-export 6-kernel attestation failed:\n{att_offline_s}\n{}",
            String::from_utf8_lossy(&att_offline.stderr)
        );
        assert!(att_offline_s.contains("\"mode\": \"from_export\""));
        assert!(att_offline_s.contains("\"passed\": true"));
        assert!(att_offline_s.contains("\"kernels_count\": 6"));
        assert!(att_offline_s.contains("\"compile_ms\": 0"));
        assert!(att_offline_s.contains("\"export_ms\": 0"));

        // 4a-tamper. Anti-vacuity negative #3: tampered `.ndjson` proof cone MUST be REJECTED!
        let tampered_export = tmp.join("tampered_tv.ndjson");
        let raw_ndjson = std::fs::read_to_string(&tv_export).unwrap();
        std::fs::write(
            &tampered_export,
            format!("{raw_ndjson}\n{{\"axiom\":{{\"name\":1,\"type\":0,\"levelParams\":[]}}}}\n"),
        )
        .unwrap();
        let att_tampered = Command::new(&ilvm)
            .args([
                "attest-lean",
                "--from-export",
                tampered_export.to_str().unwrap(),
                "--paranoid",
                "--lean-bin",
                &lean_bin,
                "--format",
                "json",
            ])
            .output()
            .unwrap();
        let att_tampered_s = String::from_utf8_lossy(&att_tampered.stdout);
        assert!(
            !att_tampered.status.success(),
            "ANTI-VACUITY FAILURE: `ilvm attest-lean --from-export --paranoid` MUST reject tampered .ndjson! Output: {att_tampered_s}"
        );
        assert!(att_tampered_s.contains("\"passed\": false"));

        // 4a-empty. Anti-vacuity negative #4: header-only 0-declaration `.ndjson` AND missing
        // theorem name MUST BOTH be REJECTED fail-closed (D27 anti-vacuity hardening)!
        let empty_export = tmp.join("empty_header_only.ndjson");
        std::fs::write(
            &empty_export,
            "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9\",\"version\":\"4.36.0\"}}}\n",
        )
        .unwrap();
        let att_empty = Command::new(&ilvm)
            .args([
                "attest-lean",
                "--from-export",
                empty_export.to_str().unwrap(),
                "--paranoid",
                "--lean-bin",
                &lean_bin,
                "--format",
                "json",
            ])
            .output()
            .unwrap();
        assert!(
            !att_empty.status.success(),
            "ANTI-VACUITY FAILURE: header-only 0-declaration .ndjson MUST be rejected! Output: {}",
            String::from_utf8_lossy(&att_empty.stdout)
        );

        let att_missing = Command::new(&ilvm)
            .args([
                "attest-lean",
                tv_lean.to_str().unwrap(),
                "--theorems",
                "SandboxMigrateV1.phantom_nonexistent_theorem",
                "--paranoid",
                "--lean-bin",
                &lean_bin,
                "--format",
                "json",
            ])
            .output()
            .unwrap();
        assert!(
            !att_missing.status.success(),
            "ANTI-VACUITY FAILURE: missing theorem name MUST be rejected fail-closed! Output: {}",
            String::from_utf8_lossy(&att_missing.stdout)
        );

        // 4a-sandbox. Verify `--require-sandbox` fails closed when bwrap is unavailable via COMPARATOR_BWRAP!
        let att_req_sb = Command::new(&ilvm)
            .env("COMPARATOR_BWRAP", "/nonexistent_bwrap_binary_for_test")
            .args([
                "attest-lean",
                "--from-export",
                tv_export.to_str().unwrap(),
                "--paranoid",
                "--require-sandbox",
                "--lean-bin",
                &lean_bin,
                "--format",
                "json",
            ])
            .output()
            .unwrap();
        let att_req_sb_s = String::from_utf8_lossy(&att_req_sb.stdout);
        assert!(
            !att_req_sb.status.success(),
            "FAIL-CLOSED FAILURE: `--require-sandbox` MUST fail when bwrap is unavailable! Output: {att_req_sb_s}"
        );
        assert!(att_req_sb_s.contains("\"sandboxed\": false"));
        assert!(att_req_sb_s.contains("\"require_sandbox\": true"));

        // 4b. Attest Pillar 9b Certified CPS Lowering proof across ALL 6 independent kernels
        let att_low = Command::new(&ilvm)
            .args([
                "attest-lean",
                low_lean.to_str().unwrap(),
                "--theorems",
                "SandboxMigrateV1.ast_unbounded_safety,SandboxMigrateV1.lowering_forward_sim,SandboxMigrateV1.lowering_backward_sim,SandboxMigrateV1.lowering_init_sim",
                "--paranoid",
                "--lean-bin",
                &lean_bin,
                "--format",
                "json",
            ])
            .output()
            .unwrap();
        let att_low_s = String::from_utf8_lossy(&att_low.stdout);
        assert!(
            att_low.status.success(),
            "6-kernel attestation failed on lowering proof:\n{att_low_s}\n{}",
            String::from_utf8_lossy(&att_low.stderr)
        );
        assert!(att_low_s.contains("\"passed\": true"));
        assert!(att_low_s.contains("\"kernels_count\": 6"));
        assert!(att_low_s.contains("\"forbidden_axioms\": []"));

        // 4c. Anti-vacuity negative #1: `sorry` proof MUST be REJECTED!
        let bad_sorry = tmp.join("bad_sorry.lean");
        std::fs::write(
            &bad_sorry,
            "namespace BadSorry\ntheorem fake_safety : 1 = 2 := by sorry\nend BadSorry\n",
        )
        .unwrap();
        let att_sorry = Command::new(&ilvm)
            .args([
                "attest-lean",
                bad_sorry.to_str().unwrap(),
                "--theorems",
                "BadSorry.fake_safety",
                "--paranoid",
                "--lean-bin",
                &lean_bin,
                "--format",
                "json",
            ])
            .output()
            .unwrap();
        let att_sorry_s = String::from_utf8_lossy(&att_sorry.stdout);
        assert!(
            !att_sorry.status.success(),
            "ANTI-VACUITY FAILURE: `ilvm attest-lean --paranoid` MUST reject `sorry` proof! Output: {att_sorry_s}"
        );
        assert!(
            att_sorry_s.contains("sorryAx"),
            "expected sorryAx in forbidden axioms report: {att_sorry_s}"
        );

        // 4d. Anti-vacuity negative #2: forged custom `axiom` MUST be REJECTED!
        let bad_ax = tmp.join("bad_axiom.lean");
        std::fs::write(
            &bad_ax,
            "namespace BadAx\naxiom forged_backdoor : 1 = 2\ntheorem fake_safety : 1 = 2 := forged_backdoor\nend BadAx\n",
        )
        .unwrap();
        let att_ax = Command::new(&ilvm)
            .args([
                "attest-lean",
                bad_ax.to_str().unwrap(),
                "--theorems",
                "BadAx.fake_safety",
                "--paranoid",
                "--lean-bin",
                &lean_bin,
                "--format",
                "json",
            ])
            .output()
            .unwrap();
        let att_ax_s = String::from_utf8_lossy(&att_ax.stdout);
        assert!(
            !att_ax.status.success(),
            "ANTI-VACUITY FAILURE: `ilvm attest-lean --paranoid` MUST reject forged custom axiom! Output: {att_ax_s}"
        );
        assert!(
            att_ax_s.contains("BadAx.forged_backdoor"),
            "expected BadAx.forged_backdoor in forbidden axioms report: {att_ax_s}"
        );
    }

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn pillar9_fuzzer_regression_lease_stale_sub_guarded_by_all_4_langs() {
    let ilvm = ilvm_bin();
    let tmp = std::env::temp_dir().join(format!("ilvm_p9_fuzz_reg_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    // Exercises D15 (zero-cp), D16 (single inv), D17/D24 (nested if), D18/D19 (lease clock),
    // D20 (guarded_by lowering), D22 (Go/Java ilvmSub), D23 (stale_allowed)!
    let cases: &[(&str, &str)] = &[
        (
            "lease_stale_sub",
            r#"module lease_stale_sub version 1
type LeaseState = enum { Valid, Uncertain, Expired }
state S {
  lease ls: LeaseState = Valid,
  cnt: u64 = 1,
  flag: bool = false,
}
effects {
  readonly stale_allowed peek(b: bool) -> bool;
}
invariant INV_CNT "cnt bounded" { cnt <= 2 }
flow dec_and_peek() requires ls == Valid && cnt >= 1 {
  cnt = cnt - 1;
  @cp_peek
  let rv = perform peek(flag) on {
    Rejected | Ambiguous => { return Err("peek_err"); }
  };
  if rv == true {
    if ls == Valid {
      flag = true;
    } else {
      flag = false;
    }
  }
  return Ok();
}
"#,
        ),
        (
            "guarded_lock_bank",
            r#"module guarded_lock_bank version 1
state Vault {
  mu: bool = false,
  guarded_by(mu) balance: u64 = 0,
}
effects {
  mutating flush() -> ();
}
invariant INV_BAL "balance bounded" { balance <= 2 }
flow deposit() requires mu == false && balance < 2 {
  mu = true;
  balance = balance + 1;
  @cp_flush
  perform flush() on {
    Rejected | Ambiguous => {
      mu = false;
      return Err("flush_err");
    }
  };
  mu = false;
  return Ok();
}
"#,
        ),
    ];

    for (name, src) in cases {
        let sp = tmp.join(format!("{name}.ilvm"));
        std::fs::write(&sp, src).unwrap();

        let low_dir = tmp.join(format!("low_{name}"));
        let st_low = Command::new(&ilvm)
            .args([
                "check",
                sp.to_str().unwrap(),
                "--emit-lean-lowering",
                low_dir.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            st_low.status.success(),
            "lowering emit failed for {name}: {}",
            String::from_utf8_lossy(&st_low.stderr)
        );
        let low_lean = std::fs::read_dir(&low_dir)
            .unwrap()
            .filter_map(Result::ok)
            .map(|e| e.path())
            .find(|p| p.to_string_lossy().ends_with("_lowering.lean"))
            .expect("missing lowering lean file");

        let gen_dir = tmp.join(format!("gen_{name}"));
        let st_bld = Command::new(&ilvm)
            .args([
                "build",
                sp.to_str().unwrap(),
                "--emit",
                "rust,ts,go,java",
                "--out",
                gen_dir.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            st_bld.status.success(),
            "4-lang build failed for {name}: {}",
            String::from_utf8_lossy(&st_bld.stderr)
        );

        let mut lean_files = vec![low_lean];
        for (lang, ext) in [("rust", "rs"), ("ts", "ts"), ("go", "go"), ("java", "java")] {
            let tfile = std::fs::read_dir(&gen_dir)
                .unwrap()
                .filter_map(Result::ok)
                .map(|e| e.path())
                .find(|p| p.extension().and_then(|e| e.to_str()) == Some(ext))
                .expect("missing emitted target file");
            let tv_dir = tmp.join(format!("tv_{name}_{lang}"));
            let st_tv = Command::new(&ilvm)
                .args([
                    "tv-check",
                    sp.to_str().unwrap(),
                    "--target-file",
                    tfile.to_str().unwrap(),
                    "--emit-lean",
                    tv_dir.to_str().unwrap(),
                ])
                .output()
                .unwrap();
            assert!(
                st_tv.status.success(),
                "tv-check failed for {name}.{ext}: {}",
                String::from_utf8_lossy(&st_tv.stderr)
            );
            let tv_lean = std::fs::read_dir(&tv_dir)
                .unwrap()
                .filter_map(Result::ok)
                .map(|e| e.path())
                .find(|p| p.extension().and_then(|e| e.to_str()) == Some("lean"))
                .expect("missing TV lean file");
            lean_files.push(tv_lean);
        }

        if let Some(lean_bin) = find_lean() {
            for lf in &lean_files {
                let lp = Command::new(&lean_bin).arg(lf).output().unwrap();
                let combined = format!(
                    "{}\n{}",
                    String::from_utf8_lossy(&lp.stdout),
                    String::from_utf8_lossy(&lp.stderr)
                );
                assert!(
                    lp.status.success() && !combined.contains("sorryAx"),
                    "Lean 4 proof failed for {}:\n{combined}",
                    lf.display()
                );
            }
        }
    }

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn test_kernel_extension_soundness_6kernel_attestation_and_anti_vacuity() {
    let ilvm = ilvm_bin();
    let root = repo_root();
    let proof = root.join("spec/proofs/kernel_extension_soundness.lean");
    assert!(
        proof.is_file(),
        "missing formal kernel extension proof file: {}",
        proof.display()
    );

    let theorems = [
        "IlvmKernelSoundness.core_alpha_invariant",
        "IlvmKernelSoundness.lcf_elaboration_alpha_invariant",
        "IlvmKernelSoundness.monotonic_extension_is_valid",
        "IlvmKernelSoundness.append_only_exemption_violates_no_weakening",
        "IlvmKernelSoundness.exact_kernel_radar_is_sound",
        "IlvmKernelSoundness.append_only_radar_is_unsound",
    ]
    .join(",");

    let Some(lean_bin) = find_lean() else {
        // Without Lean installed, strip Lean comments before verifying zero `sorry` / `axiom` declarations.
        let src = std::fs::read_to_string(&proof).unwrap();
        let mut stripped = String::with_capacity(src.len());
        let bytes = src.as_bytes();
        let mut i = 0usize;
        let mut block_depth = 0usize;
        while i < bytes.len() {
            if block_depth > 0 {
                if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                    block_depth += 1;
                    i += 2;
                } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                    block_depth -= 1;
                    i += 2;
                } else {
                    if bytes[i] == b'\n' {
                        stripped.push('\n');
                    }
                    i += 1;
                }
            } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth = 1;
                i += 2;
            } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            } else {
                stripped.push(bytes[i] as char);
                i += 1;
            }
        }
        assert!(
            !stripped.contains("sorry"),
            "kernel_extension_soundness.lean must not contain sorry outside comments"
        );
        assert!(
            !stripped
                .lines()
                .any(|l| l.trim_start().starts_with("axiom ")),
            "kernel_extension_soundness.lean must not declare custom axioms"
        );
        return;
    };

    // 1. Positive gate: attest all 6 theorems across ALL 6 independent proof kernels.
    let att = Command::new(&ilvm)
        .args([
            "attest-lean",
            proof.to_str().unwrap(),
            "--theorems",
            &theorems,
            "--paranoid",
            "--lean-bin",
            &lean_bin,
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&att.stdout);
    let stderr = String::from_utf8_lossy(&att.stderr);
    assert!(
        att.status.success(),
        "6-kernel attestation of kernel_extension_soundness.lean failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("\"passed\": true"),
        "expected passed=true:\n{stdout}"
    );
    assert!(
        stdout.contains("\"kernels_count\": 6"),
        "expected 6 independent kernels:\n{stdout}"
    );
    assert!(
        stdout.contains("\"forbidden_axioms\": []"),
        "expected zero forbidden axioms:\n{stdout}"
    );
    for kernel in [
        "Lean paranoid",
        "lean4lean",
        "nanoda",
        "con-leche",
        "con-ron",
        "Lean default",
    ] {
        assert!(
            stdout.contains(kernel),
            "expected independent kernel `{kernel}` in attestation report:\n{stdout}"
        );
    }
    assert!(
        !stdout.contains("sorryAx"),
        "proof must have ZERO sorryAx:\n{stdout}"
    );
    assert!(
        !stdout.contains("Classical.choice"),
        "proof should stay constructive (no Classical.choice):\n{stdout}"
    );

    // 2. Negative anti-vacuity gates: tampering with `sorry` OR a forged `axiom` to smuggle
    // an unsound exemption MUST be rejected by `ilvm attest-lean --paranoid`!
    let tmp = std::env::temp_dir().join(format!("ilvm_kes_neg_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let base_src = std::fs::read_to_string(&proof).unwrap();

    let sorry_file = tmp.join("tampered_sorry.lean");
    let sorry_src = base_src.replacen(
        "end IlvmKernelSoundness",
        "\ntheorem bogus_exemption_ok : RadarSound RadarWithAppendOnlyExemption := by sorry\nend IlvmKernelSoundness",
        1,
    );
    std::fs::write(&sorry_file, sorry_src).unwrap();
    let neg_sorry = Command::new(&ilvm)
        .args([
            "attest-lean",
            sorry_file.to_str().unwrap(),
            "--theorems",
            "IlvmKernelSoundness.bogus_exemption_ok",
            "--paranoid",
            "--lean-bin",
            &lean_bin,
        ])
        .output()
        .unwrap();
    assert!(
        !neg_sorry.status.success(),
        "anti-vacuity FAILED: attest-lean must reject `sorry` exemption proof!"
    );

    let axiom_file = tmp.join("tampered_axiom.lean");
    let axiom_src = base_src.replacen(
        "end IlvmKernelSoundness",
        "\naxiom forged_exemption_ok : RadarSound RadarWithAppendOnlyExemption\ntheorem forged_thm : RadarSound RadarWithAppendOnlyExemption := forged_exemption_ok\nend IlvmKernelSoundness",
        1,
    );
    std::fs::write(&axiom_file, axiom_src).unwrap();
    let neg_axiom = Command::new(&ilvm)
        .args([
            "attest-lean",
            axiom_file.to_str().unwrap(),
            "--theorems",
            "IlvmKernelSoundness.forged_thm",
            "--paranoid",
            "--lean-bin",
            &lean_bin,
        ])
        .output()
        .unwrap();
    assert!(
        !neg_axiom.status.success(),
        "anti-vacuity FAILED: attest-lean must reject forged `axiom` exemption proof!"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}
