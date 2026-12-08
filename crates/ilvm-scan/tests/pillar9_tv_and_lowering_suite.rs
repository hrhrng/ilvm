//! Permanent Pillar 9a + 9b Integration Test Suite:
//! - Pillar 9a: Real-Source 4-Language Translation Validation (`emit/rust.rs`, `typescript.rs`,
//!   `go.rs`, `java.rs` parsed independently via `syn`, `oxc_parser`, `tree-sitter-go`,
//!   `tree-sitter-java` and proved strongly bisimilar in Official Lean 4, zero `sorryAx`)
//!   + 6 real target-source anti-vacuity mutations across all 4 languages.
//! - Pillar 9b: Event-Labeled Certified CPS Lowering (`crates/ilvm-core/src/lower.rs` out of TCB)
//!   across 5 flagship specs + 3 `LoweringFaultInjection` negatives.

use std::process::Command;

use ilvm_core::checker::CheckConfig;
use ilvm_core::compile_source;
use ilvm_core::emit::lean_lowering::{
    LoweringFaultInjection, emit_lean_certified_lowering, emit_lean_certified_lowering_with_fault,
};
use ilvm_core::emit::lean_tv::emit_lean_translation_validation;
use ilvm_core::emit::{Target, emit_target};
use ilvm_core::parser::parse_module;
use ilvm_core::tv::{TvLanguage, TvTypeSchema};
use ilvm_scan::tv_extract::extract_target_tv;

fn find_lean() -> Option<String> {
    if let Ok(p) = std::env::var("ILVM_LEAN_BIN")
        && std::path::Path::new(&p).is_file()
    {
        return Some(p);
    }
    if let Ok(home) = std::env::var("HOME") {
        let cand = format!("{home}/.elan/bin/lean");
        if std::path::Path::new(&cand).is_file() {
            return Some(cand);
        }
    }
    None
}

fn verify_tv_specs(tag: &str, specs: &[(&str, &str, &str)]) {
    let lean = find_lean();
    let tmp = std::env::temp_dir().join(format!("ilvm_p9a_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    for &(name, ns, ilvm_src) in specs {
        let ir = compile_source(ilvm_src).expect("compile ilvm");
        let schema = TvTypeSchema::from_ir(&ir);
        let cfg = CheckConfig::default();

        for (lang, target, ext) in [
            (TvLanguage::Rust, Target::Rust, "rs"),
            (TvLanguage::TypeScript, Target::TypeScript, "ts"),
            (TvLanguage::Go, Target::Go, "go"),
            (TvLanguage::Java, Target::Java, "java"),
        ] {
            let emitted = emit_target(&ir, target);
            let extracted = extract_target_tv(lang, &format!("{name}.{ext}"), &emitted, &schema)
                .unwrap_or_else(|e| panic!("extract_target_tv failed on {name}.{ext}: {e}"));
            assert!(
                !extracted.flow_arms.is_empty(),
                "expected extracted flow arms for {name}.{ext}"
            );
            assert!(
                !extracted.invariants.is_empty(),
                "expected extracted invariants for {name}.{ext}"
            );
            let mut lean_src = emit_lean_translation_validation(&ir, &cfg, &extracted);
            assert!(lean_src.contains("theorem tv_compiled_exec_safety"));
            assert!(lean_src.contains("theorem tv_execStep_sound"));
            assert!(lean_src.contains("theorem tv_execStep_complete"));
            assert!(lean_src.contains("theorem tv_invariants_exact"));
            assert!(lean_src.contains("theorem tv_init_refines"));

            if let Some(lean_bin) = &lean {
                lean_src.push_str(&format!(
                    "\n#print axioms {ns}.tv_init_refines\n\
                     #print axioms {ns}.tv_invariants_exact\n\
                     #print axioms {ns}.tv_execStep_sound\n\
                     #print axioms {ns}.tv_execStep_complete\n\
                     #print axioms {ns}.tv_compiled_exec_safety\n"
                ));
                let fp = tmp.join(format!("{name}_{ext}_tv.lean"));
                std::fs::write(&fp, &lean_src).unwrap();
                let out = Command::new(lean_bin).arg(&fp).output().unwrap();
                let txt = format!(
                    "{}\n{}",
                    String::from_utf8_lossy(&out.stdout),
                    String::from_utf8_lossy(&out.stderr)
                );
                assert!(
                    out.status.success() && !txt.contains("sorryAx"),
                    "Lean 4 TV failed on {name}.{ext}:\n{txt}"
                );
            }
        }
    }

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn pillar9a_real_source_4lang_tv_core_specs() {
    verify_tv_specs(
        "core",
        &[
            (
                "sandbox_migrate_v1",
                "SandboxMigrateV1",
                include_str!("../../../examples/sandbox_migrate_v1.ilvm"),
            ),
            (
                "quorum_ec_write",
                "QuorumEcWriteV1",
                include_str!("../../../examples/quorum_ec_write.ilvm"),
            ),
        ],
    );
}

#[test]
fn pillar9a_real_source_4lang_tv_extended_specs() {
    verify_tv_specs(
        "ext",
        &[
            (
                "codex_agent_harness",
                "CodexAgentHarnessV1",
                include_str!("../../../examples/codex_agent_harness.ilvm"),
            ),
            (
                "frontend_checkout_flow",
                "FrontendCheckoutFlowV1",
                include_str!("../../../examples/frontend_checkout_flow.ilvm"),
            ),
        ],
    );
}

#[test]
fn pillar9a_real_source_anti_vacuity_6_mutations() {
    let Some(lean_bin) = find_lean() else {
        return;
    };
    let tmp = std::env::temp_dir().join(format!("ilvm_p9a_mut_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    let sb_ir = compile_source(include_str!("../../../examples/sandbox_migrate_v1.ilvm")).unwrap();
    let sb_schema = TvTypeSchema::from_ir(&sb_ir);
    let q_ir = compile_source(include_str!("../../../examples/quorum_ec_write.ilvm")).unwrap();
    let q_schema = TvTypeSchema::from_ir(&q_ir);

    let sb_rs = emit_target(&sb_ir, Target::Rust);
    let q_ts = emit_target(&q_ir, Target::TypeScript);
    let sb_go = emit_target(&sb_ir, Target::Go);
    let q_java = emit_target(&q_ir, Target::Java);

    // 1. Rust bitmask `remove` corrupted (`&= !mask` -> `|= mask`)
    let mut_rs_bm = sb_rs.replace("self.0 &= !mask;", "self.0 |= mask;");
    assert_ne!(sb_rs, mut_rs_bm, "mutation 1 must alter Rust bitmask");

    // 2. Rust flow guard weakened (`(target != self.state.owner)` -> `true`)
    let mut_rs_guard = sb_rs.replace("(target != self.state.owner)", "true");
    assert_ne!(sb_rs, mut_rs_guard, "mutation 2 must alter Rust guard");

    // 3. Rust `InMemoryPort::execute` effect-`apply` corrupted (`live_nodes.remove(&(node))` -> `live_nodes.insert(node)`)
    let mut_rs_port = sb_rs.replace("state.live_nodes.remove(&(node));", "state.live_nodes.insert(node);");
    assert_ne!(sb_rs, mut_rs_port, "mutation 3 must alter Rust InMemoryPort::execute");

    // 4. TypeScript quorum duplicate-branch guard deleted (the real emitter bug TV caught!)
    let dup_guard = "if (((quorumOkMask | quorumRejMask | quorumAmbMask) & bit) !== 0) return { ok: false, code: \"MISMATCHED_OUTCOME\", message: \"duplicate quorum branch outcome\" };";
    let mut_ts_quorum = q_ts.replace(dup_guard, "");
    assert_ne!(q_ts, mut_ts_quorum, "mutation 4 must alter TS quorum dup-bit guard");

    // 5. Go state transition corrupted (`state.Phase = PhaseRunning` -> `state.Phase = PhaseMigrating`)
    let mut_go_state = sb_go.replacen("state.Phase = PhaseRunning", "state.Phase = PhaseMigrating", 1);
    assert_ne!(sb_go, mut_go_state, "mutation 5 must alter Go state transition");

    // 6. Java quorum threshold weakened (`okCnt >= 2` -> `okCnt >= 1`)
    let mut_java_k = q_java.replace("if (okCnt >= 2)", "if (okCnt >= 1)");
    assert_ne!(q_java, mut_java_k, "mutation 6 must alter Java quorum threshold");

    let cases: [(&str, TvLanguage, &ilvm_core::ir::IrModule, &TvTypeSchema, String); 6] = [
        ("rust_bitmask_remove", TvLanguage::Rust, &sb_ir, &sb_schema, mut_rs_bm),
        ("rust_flow_guard_dropped", TvLanguage::Rust, &sb_ir, &sb_schema, mut_rs_guard),
        ("rust_port_apply_corrupted", TvLanguage::Rust, &sb_ir, &sb_schema, mut_rs_port),
        ("ts_quorum_dup_guard_dropped", TvLanguage::TypeScript, &q_ir, &q_schema, mut_ts_quorum),
        ("go_state_phase_corrupted", TvLanguage::Go, &sb_ir, &sb_schema, mut_go_state),
        ("java_quorum_threshold_weakened", TvLanguage::Java, &q_ir, &q_schema, mut_java_k),
    ];

    for (label, lang, ir, schema, mutated_src) in cases {
        let extracted = extract_target_tv(lang, label, &mutated_src, schema)
            .unwrap_or_else(|e| panic!("expected parseable mutated target {label}: {e}"));
        let lean_src = emit_lean_translation_validation(ir, &CheckConfig::default(), &extracted);
        let fp = tmp.join(format!("mut_{label}.lean"));
        std::fs::write(&fp, &lean_src).unwrap();
        let out = Command::new(&lean_bin).arg(&fp).output().unwrap();
        assert!(
            !out.status.success(),
            "ANTI-VACUITY FAILURE: Lean 4 MUST reject real-source mutation `{label}`!"
        );
    }

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn pillar9b_certified_lowering_5_specs_and_3_faults() {
    let lean = find_lean();
    let tmp = std::env::temp_dir().join(format!("ilvm_p9b_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    let specs = [
        (
            "sandbox_migrate_v1",
            "SandboxMigrateV1",
            include_str!("../../../examples/sandbox_migrate_v1.ilvm"),
        ),
        (
            "quorum_ec_write",
            "QuorumEcWriteV1",
            include_str!("../../../examples/quorum_ec_write.ilvm"),
        ),
        (
            "codex_agent_harness",
            "CodexAgentHarnessV1",
            include_str!("../../../examples/codex_agent_harness.ilvm"),
        ),
        (
            "frontend_checkout_flow",
            "FrontendCheckoutFlowV1",
            include_str!("../../../examples/frontend_checkout_flow.ilvm"),
        ),
        (
            "liveness_retry_ok",
            "LivenessRetryOkV1",
            include_str!("../../../examples/liveness_retry_ok.ilvm"),
        ),
    ];

    for (name, ns, ilvm_src) in specs {
        let ast = parse_module(ilvm_src).expect("parse raw AST");
        let ir = compile_source(ilvm_src).expect("compile IR");
        let cfg = CheckConfig::default();
        let mut lean_src = emit_lean_certified_lowering(&ast, &ir, &cfg);
        assert!(lean_src.contains("theorem lowering_init_sim"));
        assert!(lean_src.contains("theorem lowering_forward_sim"));
        assert!(lean_src.contains("theorem lowering_backward_sim"));
        assert!(lean_src.contains("theorem ast_unbounded_safety"));

        if let Some(lean_bin) = &lean {
            lean_src.push_str(&format!(
                "\n#print axioms {ns}.lowering_init_sim\n\
                 #print axioms {ns}.lowering_forward_sim\n\
                 #print axioms {ns}.lowering_backward_sim\n\
                 #print axioms {ns}.ast_unbounded_safety\n"
            ));
            let fp = tmp.join(format!("{name}_lowering.lean"));
            std::fs::write(&fp, &lean_src).unwrap();
            let out = Command::new(lean_bin).arg(&fp).output().unwrap();
            let txt = format!(
                "{}\n{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            assert!(
                out.status.success() && !txt.contains("sorryAx"),
                "Certified lowering failed on {name}:\n{txt}"
            );
        }
    }

    if let Some(lean_bin) = &lean {
        let sb_src = include_str!("../../../examples/sandbox_migrate_v1.ilvm");
        let sb_ast = parse_module(sb_src).unwrap();
        let sb_ir = compile_source(sb_src).unwrap();
        for fault in [
            LoweringFaultInjection::DropTailAfterFirstCheckpoint,
            LoweringFaultInjection::SwapRejectedAndAmbiguous,
            LoweringFaultInjection::DropFirstFlowGuard,
        ] {
            let bad = emit_lean_certified_lowering_with_fault(
                &sb_ast,
                &sb_ir,
                &CheckConfig::default(),
                fault,
            );
            let fp = tmp.join(format!("fault_{fault:?}.lean"));
            std::fs::write(&fp, &bad).unwrap();
            let out = Command::new(lean_bin).arg(&fp).output().unwrap();
            assert!(
                !out.status.success(),
                "ANTI-VACUITY FAILURE: Lean 4 MUST reject lowering fault {fault:?}!"
            );
        }
    }

    let _ = std::fs::remove_dir_all(&tmp);
}
