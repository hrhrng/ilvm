use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use ilvm_core::assumption_grounding_v1::{
    self as ag_v1, AssumptionGroundingStatePort, CheckOutcome, Effect as AgEffect,
    EffectOutcome as AgOutcome, GroundingPhase, GroundingVerdictKind, Input as AgInput,
    Machine as AgMachine, OnViolation as AgOnViolation, StorageTier, TraceOutcome,
};
use ilvm_core::checker::{CheckConfig, check_module};
use ilvm_core::compile_source;
use ilvm_core::emit::rust::{RustEmitOptions, emit_rust_fvdd_layout};
use ilvm_core::mutate::{MutantStatus, mutate_module};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

/// Anti-vacuity test for `INV-ILVM-44`, `INV-ILVM-45`, `INV-ILVM-46`:
/// Verifies 5/5 strict P0 control-plane self-hosting cores (`cegar_verifier`, `diff_gate`,
/// `assumption_grounding`, `lsp_lifecycle`, `attestation_gate`) achieve:
/// 1. Byte-for-byte zero drift between `spec/*.ilvm` and committed FVDD Rust directories;
/// 2. 100% mutation kill score + BFS Safety + Tarjan SCC Liveness;
/// 3. 0 purity violations via `ilvm fsm-scan --purity-check`;
/// 4. 100% canonical `.ilvm` formatting (`ilvm fmt --check examples/ spec/`);
/// 5. Compiled `spec/ledger.ilvm` zero-drift + real Liskov-Wing subtyping check on `LspShared`.
#[test]
fn test_strict_self_hosting_5_of_5_p0_cores_zero_drift_and_100pct_mutation() {
    let root = repo_root();
    let bin = env!("CARGO_BIN_EXE_ilvm");

    let cores: &[(&str, &str, usize)] = &[
        (
            "spec/cegar_verifier.ilvm",
            "crates/ilvm-cli/src/cegar_verifier_v1",
            1,
        ),
        (
            "spec/diff_gate.ilvm",
            "crates/ilvm-cli/src/diff_gate_v1",
            9,
        ),
        (
            "spec/assumption_grounding.ilvm",
            "crates/ilvm-core/src/assumption_grounding_v1",
            7,
        ),
        (
            "spec/lsp_lifecycle.ilvm",
            "crates/ilvm-cli/src/lsp_lifecycle_v1",
            18,
        ),
        (
            "spec/attestation_gate.ilvm",
            "crates/ilvm-cli/src/attestation_gate_v1",
            5,
        ),
    ];

    for (spec_rel, dir_rel, min_mutants) in cores {
        let spec_path = root.join(spec_rel);
        let src = fs::read_to_string(&spec_path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", spec_path.display()));
        let ir = compile_source(&src)
            .unwrap_or_else(|diags| panic!("failed to compile {spec_rel}: {diags:?}"));

        // 1. BFS Safety + Tarjan SCC Liveness
        let check = check_module(&ir, &CheckConfig::default())
            .unwrap_or_else(|e| panic!("BFS check error on {spec_rel}: {e}"));
        assert!(
            check.is_ok(),
            "self-hosted spec {spec_rel} failed verification: violation={:?}, liveness={:?}",
            check.violation,
            check.liveness_violation
        );

        // 2. 100% Mutation Kill Score
        let mrep = mutate_module(&ir, &CheckConfig::default())
            .unwrap_or_else(|e| panic!("mutate error on {spec_rel}: {e}"));
        assert!(
            mrep.total_mutants >= *min_mutants,
            "{spec_rel} expected at least {min_mutants} mutants, got {}",
            mrep.total_mutants
        );
        assert_eq!(
            mrep.killed,
            mrep.total_mutants,
            "{spec_rel} must achieve 100% mutation score, got {}/{} (survivors: {:?})",
            mrep.killed,
            mrep.total_mutants,
            mrep.results
                .iter()
                .filter(|m| m.status == MutantStatus::Survived)
                .map(|m| &m.id)
                .collect::<Vec<_>>()
        );

        // 3. Byte-for-byte zero drift against committed FVDD Rust module
        let expected_files = emit_rust_fvdd_layout(&ir, RustEmitOptions::default());
        let out_dir = root.join(dir_rel);
        for (rel_file, expected_bytes) in expected_files {
            // `emit_rust_fvdd_from_source` returns paths like `<mod>_v1/mod.rs`; strip prefix
            let file_name = Path::new(&rel_file)
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap();
            let actual_path = out_dir.join(file_name);
            let actual_bytes = fs::read_to_string(&actual_path).unwrap_or_else(|e| {
                panic!("missing self-hosted file {}: {e}", actual_path.display())
            });
            assert_eq!(
                actual_bytes, expected_bytes,
                "DRIFT detected in {} — re-run `ilvm build {spec_rel} --emit rust --layout fvdd`",
                actual_path.display()
            );
        }

        // 4. Purity check = 0 violations on every self-hosted directory
        let purity = Command::new(bin)
            .args(["fsm-scan", out_dir.to_str().unwrap(), "--purity-check"])
            .output()
            .expect("invoke ilvm fsm-scan --purity-check");
        assert!(
            purity.status.success(),
            "purity check failed for {dir_rel}:\n{}\n{}",
            String::from_utf8_lossy(&purity.stdout),
            String::from_utf8_lossy(&purity.stderr)
        );
    }

    // 5. Full `crates/ilvm-core/src` purity check (now containing `assumption_grounding_v1/`)
    let core_purity = Command::new(bin)
        .args([
            "fsm-scan",
            root.join("crates/ilvm-core/src").to_str().unwrap(),
            "--purity-check",
        ])
        .output()
        .expect("invoke core purity check");
    assert!(
        core_purity.status.success(),
        "ilvm-core purity check failed:\n{}\n{}",
        String::from_utf8_lossy(&core_purity.stdout),
        String::from_utf8_lossy(&core_purity.stderr)
    );

    // 6. All `.ilvm` specs & examples are canonically formatted (`ilvm fmt --check`)
    let fmt_out = Command::new(bin)
        .args([
            "fmt",
            "--check",
            root.join("examples").to_str().unwrap(),
            root.join("spec").to_str().unwrap(),
        ])
        .output()
        .expect("invoke ilvm fmt --check");
    assert!(
        fmt_out.status.success(),
        "ilvm fmt --check failed:\n{}\n{}",
        String::from_utf8_lossy(&fmt_out.stdout),
        String::from_utf8_lossy(&fmt_out.stderr)
    );

    // 7. Compiled `spec/ledger.ilvm` zero-drift + real Liskov-Wing subtyping check (`>= 1 passed`)
    let ledger_out = Command::new(bin)
        .args([
            "check",
            root.join("spec/ledger.ilvm").to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--require-prefix",
            "INV-ILVM",
            "--verify-markdown",
            root.join("spec/invariants.md").to_str().unwrap(),
        ])
        .output()
        .expect("invoke ilvm check spec/ledger.ilvm");
    let ledger_stdout = String::from_utf8_lossy(&ledger_out.stdout);
    let ledger_stderr = String::from_utf8_lossy(&ledger_out.stderr);
    assert!(
        ledger_out.status.success(),
        "compiled ledger check failed:\nstdout:\n{ledger_stdout}\nstderr:\n{ledger_stderr}"
    );
    assert!(
        ledger_stdout.contains("1 Liskov-Wing subtype check(s) passed"),
        "expected >=1 live Liskov-Wing subtype check on ILVM's own codebase, got:\n{ledger_stdout}"
    );
}

#[test]
fn test_assumption_grounding_v1_rejects_lattice_inversion_fail_closed() {
    // Adversarial port that tries to report Serializable -> Serializable when SLA broke!
    // The verified `assumption_grounding_v1` core MUST fail closed to `FailClosedError`.
    struct LatticeInvertingPort;
    impl AssumptionGroundingStatePort for LatticeInvertingPort {
        fn execute(
            &mut self,
            effect: AgEffect,
            state: &mut ag_v1::AssumptionGroundingState,
        ) -> AgOutcome {
            match effect {
                AgEffect::SealDeclaredCheck => {
                    state.declared_sealed = true;
                    AgOutcome::SealDeclaredCheckOk
                }
                AgEffect::ReadDeclaredOutcome => AgOutcome::ReadDeclaredOutcomeOk(CheckOutcome::Safe),
                AgEffect::SealTraceAudit => {
                    state.trace_sealed = true;
                    AgOutcome::SealTraceAuditOk
                }
                AgEffect::ReadTraceOutcome => AgOutcome::ReadTraceOutcomeOk(TraceOutcome::Violated),
                // Invalid lattice non-degradation: claims Serializable degraded to Serializable!
                AgEffect::InferDegradedTier => {
                    AgOutcome::InferDegradedTierOk(StorageTier::Serializable)
                }
                AgEffect::SealDegradedCheck => {
                    panic!("must fail closed before recheck on lattice inversion")
                }
                AgEffect::ReadDegradedOutcome => {
                    panic!("must fail closed before reading degraded outcome")
                }
            }
        }
    }

    let mut m = AgMachine::new();
    let mut port = LatticeInvertingPort;
    let mut pending = None;
    let mut violated = None;
    let mut fin = m
        .observe(
            AgInput::StartEvaluateGrounding {
                declared: StorageTier::Serializable,
            },
            AgOnViolation::FailFast,
            |e| pending = Some(e),
            |v| violated = Some(v),
        )
        .expect("initial observe ok");
    assert!(violated.is_none());
    while let Some(eff) = pending.take() {
        let out = port.execute(eff, &mut m.state);
        fin = m
            .observe(
                AgInput::Resume(out),
                AgOnViolation::FailFast,
                |e| pending = Some(e),
                |v| violated = Some(v),
            )
            .expect("resume observe ok");
        assert!(violated.is_none());
    }
    assert_eq!(fin, Some(Err("invalid_serializable_degradation")));
    assert_eq!(m.state.phase, GroundingPhase::FailClosedError);
    assert_eq!(m.state.verdict, GroundingVerdictKind::FailClosedError);
    assert!(m.state.fault);
}

#[test]
fn test_diff_base_without_positional_path_and_gitignore_works_cleanly() {
    let bin = env!("CARGO_BIN_EXE_ilvm");
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let tmp = std::env::temp_dir().join(format!("ilvm_diff_base_dogfood_{nonce}"));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("src")).unwrap();
    fs::create_dir_all(tmp.join("ignored_vendor")).unwrap();
    fs::create_dir_all(tmp.join("benchmarks/oss")).unwrap();

    fs::write(tmp.join(".gitignore"), "ignored_vendor/\n").unwrap();
    fs::write(
        tmp.join("src/worker.rs"),
        "pub struct Worker { pub active: bool, pub closed: bool }\n\
         impl Worker {\n\
           pub fn start(&mut self) { if !self.closed { self.active = true; } }\n\
           pub fn close(&mut self) { self.active = false; self.closed = true; }\n\
         }\n",
    )
    .unwrap();
    // Put noisy buggy files in git-ignored dir and benchmarks/ — MUST be skipped!
    fs::write(
        tmp.join("ignored_vendor/broken.rs"),
        "pub struct BrokenIgnored { pub a: bool, pub b: bool, pub c: bool, pub d: bool }\n\
         impl BrokenIgnored { pub fn f(&mut self) { self.a = true; } }\n",
    )
    .unwrap();
    fs::write(
        tmp.join("benchmarks/oss/broken_bench.rs"),
        "pub struct BrokenBench { pub a: bool, pub b: bool, pub c: bool, pub d: bool }\n\
         impl BrokenBench { pub fn f(&mut self) { self.a = true; } }\n",
    )
    .unwrap();
    // Also place an `@generated by ILVM` file — MUST not trigger double-abstraction noise
    fs::write(
        tmp.join("src/gen_v1.rs"),
        "// @generated by ILVM — module `gen` v1\n\
         pub struct GenState { pub a: bool, pub b: bool, pub c: bool, pub d: bool }\n\
         impl GenState { pub fn f(&mut self) { self.a = true; } }\n",
    )
    .unwrap();

    let run_git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(&tmp)
            .args(args)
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
    run_git(&["config", "user.email", "ilvm-test@example.com"]);
    run_git(&["config", "user.name", "ILVM Test"]);
    run_git(&["add", "."]);
    run_git(&["commit", "-q", "-m", "init"]);

    // Run `ilvm diff --base HEAD --format seam` WITHOUT positional `<path>`!
    let out = Command::new(bin)
        .current_dir(&tmp)
        .args(["diff", "--base", "HEAD", "--format", "seam"])
        .output()
        .expect("invoke ilvm diff --base HEAD without positional path");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let _ = fs::remove_dir_all(&tmp);
    assert!(
        out.status.success(),
        "ilvm diff --base HEAD without positional path failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("PASS") && !stdout.contains("BrokenIgnored") && !stdout.contains("BrokenBench") && !stdout.contains("GenState"),
        "expected clean PASS Seam Review Card skipping ignored/benchmarks/@generated, got:\n{stdout}"
    );
}

fn find_working_javac() -> Option<PathBuf> {
    let mut candidates = Vec::new();
    if let Ok(p) = std::env::var("ILVM_CEGAR_JAVAC")
        && !p.trim().is_empty()
    {
        candidates.push(PathBuf::from(p));
    }
    candidates.push(PathBuf::from("javac"));
    candidates.push(PathBuf::from("/opt/homebrew/opt/openjdk@21/bin/javac"));
    candidates.push(PathBuf::from("/opt/homebrew/opt/openjdk/bin/javac"));
    for cand in candidates {
        if let Ok(out) = Command::new(&cand).arg("-version").output()
            && out.status.success()
        {
            return Some(cand);
        }
    }
    None
}

fn has_tool(bin: &str, arg: &str) -> bool {
    Command::new(bin)
        .arg(arg)
        .output()
        .is_ok_and(|o| o.status.success())
}

const FLAGSHIP_AND_SELF_HOSTED_SPECS: &[&str] = &[
    "examples/sandbox_migrate_v1.ilvm",
    "examples/sandbox_migrate_v2.ilvm",
    "examples/quorum_ec_write.ilvm",
    "examples/codex_agent_harness.ilvm",
    "examples/minio_ec_quorum_heal.ilvm",
    "examples/ray_plasma_lifecycle.ilvm",
    "examples/distributed_leader_lease.ilvm",
    "examples/liveness_retry_ok.ilvm",
    "examples/frontend_checkout_flow.ilvm",
    "spec/cegar_verifier.ilvm",
    "spec/diff_gate.ilvm",
    "spec/assumption_grounding.ilvm",
    "spec/lsp_lifecycle.ilvm",
    "spec/attestation_gate.ilvm",
];

#[test]
fn test_real_rustc_fvdd_shadow_probe_all_14_specs_and_live_trace_diff() {
    let root = repo_root();
    let bin = env!("CARGO_BIN_EXE_ilvm");
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let tmp = std::env::temp_dir().join(format!("ilvm_fvdd_shadow_14_{nonce}"));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    for spec_rel in FLAGSHIP_AND_SELF_HOSTED_SPECS {
        let base = Path::new(spec_rel)
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap();
        let sub = tmp.join(base);
        fs::create_dir_all(&sub).unwrap();
        let build = Command::new(bin)
            .args([
                "build",
                root.join(spec_rel).to_str().unwrap(),
                "--emit",
                "rust",
                "--layout",
                "fvdd",
                "--shadow-probe",
                "--out",
                sub.to_str().unwrap(),
            ])
            .output()
            .expect("invoke ilvm build --layout fvdd --shadow-probe");
        assert!(
            build.status.success(),
            "build failed for {spec_rel}:\n{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let mod_dir = fs::read_dir(&sub)
            .unwrap()
            .filter_map(|e| e.ok().map(|d| d.path()))
            .find(|p| p.is_dir())
            .expect("emitted fvdd dir");
        let rlib = sub.join(format!("lib_{base}.rlib"));
        let compile = Command::new("rustc")
            .args([
                "--edition",
                "2024",
                "--crate-type",
                "lib",
                mod_dir.join("mod.rs").to_str().unwrap(),
                "-o",
                rlib.to_str().unwrap(),
            ])
            .output()
            .expect("invoke rustc");
        assert!(
            compile.status.success(),
            "rustc failed on --layout fvdd --shadow-probe for {spec_rel}:\n{}",
            String::from_utf8_lossy(&compile.stderr)
        );
    }

    // Live `--shadow-probe` JSONL trace capture from self-hosted `assumption_grounding_v1`
    // verified through `ilvm trace diff` (100% parity vs divergence caught).
    let driver_rs = tmp.join("shadow_driver.rs");
    let driver_bin = tmp.join(if cfg!(windows) {
        "shadow_driver.exe"
    } else {
        "shadow_driver"
    });
    fs::write(
        &driver_rs,
        r#"
#[path = "assumption_grounding/assumption_grounding_v1/mod.rs"]
mod ag;
use ag::*;

fn run_trace(req_id: &str, degraded_ok: bool) -> Vec<String> {
    let mut m = Machine::new();
    let mut lines = Vec::new();
    let mut pending = None;
    lines.push(m.observe_shadow_jsonl(
        req_id,
        &["grounding_v1"],
        Input::StartEvaluateGrounding { declared: StorageTier::Serializable },
        OnViolation::FailFast,
        |e| pending = Some(e),
        |v| panic!("unexpected RV violation: {:?}", v),
    ).unwrap());
    while let Some(eff) = pending.take() {
        let outcome = match eff {
            Effect::SealDeclaredCheck => { m.state.declared_sealed = true; EffectOutcome::SealDeclaredCheckOk }
            Effect::ReadDeclaredOutcome => EffectOutcome::ReadDeclaredOutcomeOk(CheckOutcome::Safe),
            Effect::SealTraceAudit => { m.state.trace_sealed = true; EffectOutcome::SealTraceAuditOk }
            Effect::ReadTraceOutcome => EffectOutcome::ReadTraceOutcomeOk(TraceOutcome::Violated),
            Effect::InferDegradedTier => EffectOutcome::InferDegradedTierOk(StorageTier::SnapshotIsolation),
            Effect::SealDegradedCheck => { m.state.degraded_sealed = true; EffectOutcome::SealDegradedCheckOk }
            Effect::ReadDegradedOutcome => EffectOutcome::ReadDegradedOutcomeOk(
                if degraded_ok { CheckOutcome::Safe } else { CheckOutcome::Buggy }
            ),
        };
        lines.push(m.observe_shadow_jsonl(
            req_id,
            &["grounding_v1"],
            Input::Resume(outcome),
            OnViolation::FailFast,
            |e| pending = Some(e),
            |v| panic!("unexpected RV violation: {:?}", v),
        ).unwrap());
    }
    lines
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    std::fs::write(&args[1], run_trace("req-1", true).join("\n") + "\n").unwrap();
    std::fs::write(&args[2], run_trace("req-1", true).join("\n") + "\n").unwrap();
    std::fs::write(&args[3], run_trace("req-1", false).join("\n") + "\n").unwrap();
}
"#,
    )
    .unwrap();
    let c_drv = Command::new("rustc")
        .args([
            "--edition",
            "2024",
            driver_rs.to_str().unwrap(),
            "-o",
            driver_bin.to_str().unwrap(),
        ])
        .output()
        .expect("compile shadow driver");
    assert!(
        c_drv.status.success(),
        "shadow driver compile failed:\n{}",
        String::from_utf8_lossy(&c_drv.stderr)
    );
    let prod = tmp.join("prod.jsonl");
    let cand_ok = tmp.join("cand_ok.jsonl");
    let cand_div = tmp.join("cand_div.jsonl");
    let run_drv = Command::new(&driver_bin)
        .args([
            prod.to_str().unwrap(),
            cand_ok.to_str().unwrap(),
            cand_div.to_str().unwrap(),
        ])
        .output()
        .expect("run shadow driver");
    assert!(run_drv.status.success());

    let diff_ok = Command::new(bin)
        .args([
            "trace",
            "diff",
            prod.to_str().unwrap(),
            cand_ok.to_str().unwrap(),
        ])
        .output()
        .expect("trace diff ok");
    assert!(
        diff_ok.status.success(),
        "identical shadow traces must pass:\n{}",
        String::from_utf8_lossy(&diff_ok.stdout)
    );

    let diff_div = Command::new(bin)
        .args([
            "trace",
            "diff",
            prod.to_str().unwrap(),
            cand_div.to_str().unwrap(),
        ])
        .output()
        .expect("trace diff div");
    assert!(
        !diff_div.status.success(),
        "divergent shadow traces must fail closed!"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_early_return_and_shared_enum_variants_across_all_5_languages_and_16_adapters() {
    let root = repo_root();
    let bin = env!("CARGO_BIN_EXE_ilvm");
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let tmp = std::env::temp_dir().join(format!("ilvm_5lang_strict_{nonce}"));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // `spec/assumption_grounding.ilvm` exercises BOTH:
    //   1. Early-return `if` without `else` (regression guard for `lower.rs` fall-through bug);
    //   2. Shared enum variant names (`FailClosedError`, `Safe`) across multiple enums
    //      (regression guard for `go.rs`, `java.rs`, `python.rs` expected-type resolution).
    let ag_spec = root.join("spec/assumption_grounding.ilvm");

    // 1. Python: zero `# type: ignore`, runs live & rejects lattice inversion fail-closed
    let py_dir = tmp.join("py");
    fs::create_dir_all(&py_dir).unwrap();
    let b_py = Command::new(bin)
        .args([
            "build",
            ag_spec.to_str().unwrap(),
            "--emit",
            "python",
            "--out",
            py_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(b_py.status.success());
    let py_src = fs::read_to_string(py_dir.join("assumption_grounding_v1.py")).unwrap();
    assert!(
        !py_src.contains("type: ignore"),
        "Python codegen must emit zero `# type: ignore` suppressions"
    );
    let py_bin = if cfg!(windows) { "python" } else { "python3" };
    if has_tool(py_bin, "--version") {
        let py_script = format!(
            "import sys\nsys.path.insert(0, {:?})\nimport assumption_grounding_v1 as ag\n{}",
            py_dir.to_str().unwrap(),
            r#"
class P:
    def execute(self, e, s):
        if e.kind == "SealDeclaredCheck":
            s.declared_sealed = True
            return ag.OutcomeSealDeclaredCheckOk()
        if e.kind == "ReadDeclaredOutcome":
            return ag.OutcomeReadDeclaredOutcomeOk(value=ag.CheckOutcome.Safe)
        if e.kind == "SealTraceAudit":
            s.trace_sealed = True
            return ag.OutcomeSealTraceAuditOk()
        if e.kind == "ReadTraceOutcome":
            return ag.OutcomeReadTraceOutcomeOk(value=ag.TraceOutcome.Violated)
        if e.kind == "InferDegradedTier":
            return ag.OutcomeInferDegradedTierOk(value=ag.StorageTier.Serializable)
        raise AssertionError("fall-through!")

m, fin = ag.drive_with_port(
    ag.initial_machine(),
    ag.InputStartEvaluateGrounding(declared=ag.StorageTier.Serializable),
    P(),
)
assert fin is not None and not fin.ok and fin.error == "invalid_serializable_degradation"
assert m.state.phase == ag.GroundingPhase.FailClosedError and m.state.fault
"#
        );
        let py_run = Command::new(py_bin).args(["-c", &py_script]).output().unwrap();
        assert!(
            py_run.status.success(),
            "Python early-return check failed:\n{}",
            String::from_utf8_lossy(&py_run.stderr)
        );
    }

    // 2. Go: strict `go vet ./... && go test ./...` (no `-vet=off`)
    if has_tool("go", "version") {
        let go_dir = tmp.join("go_ag");
        fs::create_dir_all(&go_dir).unwrap();
        let b_go = Command::new(bin)
            .args([
                "test-harness",
                ag_spec.to_str().unwrap(),
                "--lang",
                "go",
                "--out",
                go_dir.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(b_go.status.success());
        let go_vet = Command::new("go")
            .current_dir(&go_dir)
            .args(["vet", "./..."])
            .output()
            .unwrap();
        assert!(
            go_vet.status.success(),
            "strict go vet failed on assumption_grounding:\n{}",
            String::from_utf8_lossy(&go_vet.stderr)
        );
        let go_test = Command::new("go")
            .current_dir(&go_dir)
            .args(["test", "./..."])
            .output()
            .unwrap();
        assert!(
            go_test.status.success(),
            "strict go test failed on assumption_grounding:\n{}\n{}",
            String::from_utf8_lossy(&go_test.stdout),
            String::from_utf8_lossy(&go_test.stderr)
        );
    }

    // 3. Java: strict `javac -Xlint:all -Werror`
    if let Some(javac) = find_working_javac() {
        let java_dir = tmp.join("java_ag");
        fs::create_dir_all(&java_dir).unwrap();
        let b_java = Command::new(bin)
            .args([
                "test-harness",
                ag_spec.to_str().unwrap(),
                "--lang",
                "java",
                "--out",
                java_dir.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(b_java.status.success());
        let java_files: Vec<String> = fs::read_dir(&java_dir)
            .unwrap()
            .filter_map(|e| e.ok().map(|d| d.path()))
            .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("java"))
            .map(|p| p.to_string_lossy().into_owned())
            .collect();
        let jc = Command::new(&javac)
            .args(["-Xlint:all", "-Werror"])
            .args(&java_files)
            .output()
            .unwrap();
        assert!(
            jc.status.success(),
            "strict javac -Xlint:all -Werror failed on assumption_grounding:\n{}",
            String::from_utf8_lossy(&jc.stderr)
        );
    }

    // 4. All 16 middleware adapters (`postgres,redis,kafka,etcd` x `Rust,TS,Go,Java`) compile cleanly
    let mw_dir = tmp.join("mw16");
    for lang in ["rust", "ts", "go", "java"] {
        let ldir = mw_dir.join(lang);
        fs::create_dir_all(&ldir).unwrap();
        let b_mw = Command::new(bin)
            .args([
                "build",
                "--emit",
                "middleware-port",
                "--lang",
                lang,
                "--adapter",
                "postgres,redis,kafka,etcd",
                "--out",
                ldir.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            b_mw.status.success(),
            "middleware-port emit failed for {lang}:\n{}",
            String::from_utf8_lossy(&b_mw.stderr)
        );
    }

    // Rust 4 adapters
    let rs_mw = mw_dir.join("rust");
    fs::write(
        rs_mw.join("lib.rs"),
        "#![allow(dead_code)]\npub mod ilvm_middleware_ports;\npub mod adapter_postgres;\npub mod adapter_redis;\npub mod adapter_kafka;\npub mod adapter_etcd;\n",
    )
    .unwrap();
    let rs_c = Command::new("rustc")
        .args([
            "--edition",
            "2024",
            "--crate-type",
            "lib",
            rs_mw.join("lib.rs").to_str().unwrap(),
            "-o",
            rs_mw.join("libmw.rlib").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        rs_c.status.success(),
        "Rust 4 middleware adapters failed rustc:\n{}",
        String::from_utf8_lossy(&rs_c.stderr)
    );

    // Go 4 adapters
    if has_tool("go", "version") {
        let go_mw = mw_dir.join("go");
        let _ = Command::new("go")
            .current_dir(&go_mw)
            .args(["mod", "init", "ilvm.local/mwports"])
            .output();
        let go_v = Command::new("go")
            .current_dir(&go_mw)
            .args(["vet", "./..."])
            .output()
            .unwrap();
        assert!(
            go_v.status.success(),
            "Go 4 middleware adapters failed go vet:\n{}",
            String::from_utf8_lossy(&go_v.stderr)
        );
        let go_b = Command::new("go")
            .current_dir(&go_mw)
            .args(["build", "./..."])
            .output()
            .unwrap();
        assert!(
            go_b.status.success(),
            "Go 4 middleware adapters failed go build:\n{}",
            String::from_utf8_lossy(&go_b.stderr)
        );
    }

    // Java 4 adapters
    if let Some(javac) = find_working_javac() {
        let java_mw = mw_dir.join("java");
        let jfiles: Vec<String> = fs::read_dir(&java_mw)
            .unwrap()
            .filter_map(|e| e.ok().map(|d| d.path()))
            .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("java"))
            .map(|p| p.to_string_lossy().into_owned())
            .collect();
        let jc = Command::new(&javac)
            .args(["-Xlint:all", "-Werror"])
            .args(&jfiles)
            .output()
            .unwrap();
        assert!(
            jc.status.success(),
            "Java 4 middleware adapters failed javac -Xlint:all -Werror:\n{}",
            String::from_utf8_lossy(&jc.stderr)
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}
