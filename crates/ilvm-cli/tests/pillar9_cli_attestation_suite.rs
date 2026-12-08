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
        .args(["build", spec.to_str().unwrap(), "--emit", "rust", "--out", gen_dir.to_str().unwrap()])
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
        let att_tv = Command::new(&ilvm)
            .args([
                "attest-lean",
                tv_lean.to_str().unwrap(),
                "--theorems",
                "SandboxMigrateV1.tv_compiled_exec_safety,SandboxMigrateV1.tv_execStep_sound,SandboxMigrateV1.tv_execStep_complete,SandboxMigrateV1.tv_invariants_exact,SandboxMigrateV1.tv_init_refines",
                "--paranoid",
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
        assert!(att_tv_s.contains("\"kernels_count\": 6"));
        assert!(att_tv_s.contains("\"lean4lean\""));
        assert!(att_tv_s.contains("\"nanoda\""));
        assert!(att_tv_s.contains("\"con-leche\""));
        assert!(att_tv_s.contains("\"con-ron\""));
        assert!(att_tv_s.contains("\"forbidden_axioms\": []"));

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
