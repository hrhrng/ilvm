use std::fs;
use std::path::PathBuf;
use std::process::Command;

use ilvm_core::checker::CheckConfig;
use ilvm_core::emit::Target;
use ilvm_core::emit::mermaid::emit_mermaid;
use ilvm_core::{
    check_source, compile_source, diff_sources, emit_from_source, traces_from_source,
    validate_trace_from_source,
};

fn example_src(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(name);
    fs::read_to_string(&path).expect("example file should exist")
}

#[test]
fn test_deterministic_check_output() {
    let src = example_src("sandbox_migrate_v1.ilvm");
    let (_, r1) = check_source(&src, &CheckConfig::default()).expect("safe v1 must compile");
    let (_, r2) = check_source(&src, &CheckConfig::default()).expect("safe v1 must compile");
    assert!(r1.is_ok(), "safe v1 must satisfy all invariants");
    assert_eq!(r1, r2, "INV-ILVM-1: check output must be 100% deterministic");
    assert!(r1.states_explored > 5);
    assert!(r1.reachable_checkpoints.contains("bump"));
    assert!(r1.reachable_checkpoints.contains("snapshot"));
    assert!(r1.reachable_checkpoints.contains("fence_old"));
    assert!(r1.reachable_checkpoints.contains("start_target"));
}

#[test]
fn test_neg_buggy_migration_catches_dual_active() {
    let src = example_src("sandbox_migrate_v1_buggy.ilvm");
    let (_, report) = check_source(&src, &CheckConfig::default()).expect("buggy v1 parses");
    let cex = report
        .violation
        .expect("INV-ILVM-4: buggy migration MUST violate INV_S1");
    assert_eq!(cex.invariant_id, "INV_S1");
    assert!(cex.business_description.contains("两个节点"));
    assert!(cex.trace.len() >= 4);
}

#[test]
fn test_neg_ambiguous_fallback_without_fence_caught() {
    // Even if @fence_old exists on the happy path, falling back to restart `old`
    // after `start_on(target)` returns `Ambiguous` MUST be caught via Ambiguous(applied=true)!
    let src = r#"
module ambiguous_bug version 1

type NodeId = enum { NodeA, NodeB }
type Phase  = enum { Running, Migrating, NeedsReconcile }

state Sandbox {
  phase: Phase = Running,
  owner: NodeId = NodeA,
  monotonic fence: u64 = 1,
  live_nodes: set<NodeId> = {NodeA},
}

effects {
  mutating fence_node(node: NodeId) -> ()
    apply { live_nodes.remove(node); };
  mutating start_on(node: NodeId) -> ()
    apply { live_nodes.insert(node); };
}

invariant INV_S1 "单活不变量" {
  live_nodes.len() <= 1
}

flow migrate(target: NodeId) requires phase == Running && target != owner {
  let old = owner;
  phase = Migrating;

  @fence_old
  perform fence_node(old) on {
    Rejected | Ambiguous => { phase = NeedsReconcile; return Err("fence_fail"); }
  };

  @start_target
  perform start_on(target) on {
    Rejected => { phase = NeedsReconcile; return Err("rejected"); }
    Ambiguous => {
      // BUG: target may have actually started (Ambiguous(applied=true))!
      // Blindly falling back to restart `old` without fencing `target` causes split-brain!
      @bad_fallback
      perform start_on(old) on {
        _ => { phase = NeedsReconcile; return Err("fallback_fail"); }
      };
      phase = Running;
      return Err("fell_back");
    }
  };

  owner = target;
  phase = Running;
}
"#;
    let (_, report) = check_source(src, &CheckConfig::default()).expect("valid syntax");
    let cex = report
        .violation
        .expect("Ambiguous(applied=true) + blind fallback MUST trigger INV_S1");
    assert_eq!(cex.invariant_id, "INV_S1");
    assert!(
        cex.trace
            .iter()
            .any(|s| s.event.contains("Ambiguous(applied=true)")),
        "counterexample must exercise Ambiguous(applied=true): {:?}",
        cex.trace
    );
}

#[test]
fn test_neg_missing_ambiguous_arm_rejected() {
    let src = r#"
module missing_amb version 1
state S { x: u64 = 0 }
effects { mutating write(v: u64) -> (); }
flow run() {
  @w
  perform write(1) on {
    Rejected => { return Err("rej"); }
  };
}
"#;
    let diags = compile_source(src).expect_err("INV-ILVM-2: must reject missing Ambiguous handler");
    assert!(
        diags.iter().any(|d| d.code == "E_MISSING_AMBIGUOUS_HANDLER"),
        "expected E_MISSING_AMBIGUOUS_HANDLER, got {diags:?}"
    );
}

#[test]
fn test_neg_monotonic_decrease_rejected() {
    let src = r#"
module mono_bad version 1
state S { monotonic fence: u64 = 5 }
flow run() {
  fence = fence - 1;
}
"#;
    let diags = compile_source(src).expect_err("INV-ILVM-3: must reject monotonic decrement");
    assert!(
        diags.iter().any(|d| d.code == "E_MONOTONIC_DECREASE"),
        "expected E_MONOTONIC_DECREASE, got {diags:?}"
    );
}

#[test]
fn test_upgrade_v1_to_v2_passes() {
    let v1 = example_src("sandbox_migrate_v1.ilvm");
    let v2 = example_src("sandbox_migrate_v2.ilvm");
    let report = diff_sources(&v1, &v2, &CheckConfig::default()).expect("diff compiles");
    assert!(
        report.is_compatible(),
        "valid v1 -> v2 upgrade should pass, got issues: {:?}",
        report.issues
    );
    assert_eq!(report.checkpoint_mappings.get("bump").map(String::as_str), Some("bump_v2"));
    assert!(report.states_migrated_and_verified > 5);
}

#[test]
fn test_neg_unmapped_checkpoint_rejected() {
    let v1 = example_src("sandbox_migrate_v1.ilvm");
    // Strip the migrate block from v2 so `@bump` has no target in v2 (`@bump_v2` renamed without lens)
    let v2_raw = example_src("sandbox_migrate_v2.ilvm");
    let v2_without_lens = v2_raw
        .split("\nmigrate v1 -> v2 {")
        .next()
        .expect("v2 has migrate block");
    let report =
        diff_sources(&v1, v2_without_lens, &CheckConfig::default()).expect("diff runs");
    assert!(!report.is_compatible());
    assert!(
        report
            .issues
            .iter()
            .any(|d| d.code == "E_UPGRADE_DROPPED_CHECKPOINT"),
        "INV-ILVM-5: expected E_UPGRADE_DROPPED_CHECKPOINT, got {:?}",
        report.issues
    );
}

#[test]
fn test_emit_all_targets_and_rustc_executes_generated_rust() {
    let src = example_src("sandbox_migrate_v1.ilvm");
    let (_, rs) = emit_from_source(&src, Target::Rust).expect("emit rust");
    let (_, ts) = emit_from_source(&src, Target::TypeScript).expect("emit ts");
    let (_, qnt) = emit_from_source(&src, Target::Quint).expect("emit quint");
    let (_, lean) = emit_from_source(&src, Target::Lean).expect("emit lean");

    assert!(ts.contains("export type CheckpointFrame ="));
    assert!(qnt.contains("val SafetyInvariant = INV_S1 and INV_S2"));
    assert!(lean.contains("theorem initial_satisfies_inv_s1"));

    // INV-ILVM-6: Compile and execute the emitted Rust FSM with real `rustc`!
    let tmp_dir = std::env::temp_dir().join(format!("ilvm_rustc_test_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("create temp dir");

    let driver = format!(
        r#"{rs}

fn main() {{
    let mut m = Machine::new();
    assert!(m.check_invariants().is_ok());

    let out1 = m.step(Input::StartMigrate {{ target: NodeId::NodeB }}).unwrap();
    assert_eq!(out1.effects, vec![Effect::BumpFence {{ next: 2 }}]);
    assert!(matches!(m.active_frame, Some(CheckpointFrame::V1_Bump {{ .. }})));

    let out2 = m.step(Input::Resume(EffectOutcome::BumpFenceOk(2))).unwrap();
    assert_eq!(out2.effects, vec![Effect::Checkpoint {{ node: NodeId::NodeA, fence: 2 }}]);

    let out3 = m.step(Input::Resume(EffectOutcome::CheckpointOk(String::from("snap-1")))).unwrap();
    assert_eq!(out3.effects, vec![Effect::FenceNode {{ node: NodeId::NodeA, fence: 2 }}]);

    // Simulate external fence_node effect applied
    m.state.live_nodes.remove(&NodeId::NodeA);
    let out4 = m.step(Input::Resume(EffectOutcome::FenceNodeOk)).unwrap();
    assert_eq!(out4.effects, vec![Effect::StartOn {{ node: NodeId::NodeB, snap: String::from("snap-1"), fence: 2 }}]);

    // Simulate external start_on effect applied
    m.state.live_nodes.insert(NodeId::NodeB);
    let out5 = m.step(Input::Resume(EffectOutcome::StartOnOk)).unwrap();
    assert_eq!(out5.finished, Some(Ok(())));
    assert_eq!(m.state.owner, NodeId::NodeB);
    assert_eq!(m.state.phase, Phase::Running);
    assert_eq!(m.state.fence, 2);
    assert!(m.active_frame.is_none());
    assert!(m.check_invariants().is_ok());
}}
"#
    );

    let rs_path = tmp_dir.join("generated_driver.rs");
    let bin_path = tmp_dir.join("generated_driver");
    fs::write(&rs_path, driver).expect("write generated rust driver");

    let compile = Command::new("rustc")
        .arg("--edition=2024")
        .arg(&rs_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("invoke rustc");
    assert!(
        compile.status.success(),
        "rustc failed to compile emitted Rust:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&bin_path)
        .output()
        .expect("run compiled generated fsm");
    assert!(
        run.status.success(),
        "compiled generated FSM panicked:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn test_mermaid_visual_highlights_counterexample() {
    let safe_src = example_src("sandbox_migrate_v1.ilvm");
    let (ir_safe, rep_safe) = check_source(&safe_src, &CheckConfig::default()).unwrap();
    let mmd_safe = emit_mermaid(&ir_safe, rep_safe.violation.as_ref());
    assert!(mmd_safe.contains("flowchart TD"));
    assert!(mmd_safe.contains("CP_fence_old"));
    assert!(!mmd_safe.contains("VIOLATION:"));

    let buggy_src = example_src("sandbox_migrate_v1_buggy.ilvm");
    let (ir_buggy, rep_buggy) = check_source(&buggy_src, &CheckConfig::default()).unwrap();
    let mmd_buggy = emit_mermaid(&ir_buggy, rep_buggy.violation.as_ref());
    assert!(mmd_buggy.contains("VIOLATION: INV_S1"));
    assert!(mmd_buggy.contains("style Violation"));
}

#[test]
fn test_cross_language_json_trace_differential_replay_rust_vs_typescript() {
    let src = example_src("sandbox_migrate_v1.ilvm");
    let (_, suite, json) =
        traces_from_source(&src, &CheckConfig::default()).expect("generate trace suite");
    assert!(
        suite.cases.len() >= 9,
        "expected happy path + Rejected & Ambiguous for all 4 checkpoints, got {}",
        suite.cases.len()
    );

    let (_, rs_code) = emit_from_source(&src, Target::Rust).expect("emit rust");
    let (_, ts_code) = emit_from_source(&src, Target::TypeScript).expect("emit ts");

    let tmp_dir =
        std::env::temp_dir().join(format!("ilvm_drt_cross_lang_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("create temp dir");

    let traces_path = tmp_dir.join("traces.json");
    let ts_path = tmp_dir.join("sandbox_migrate_v1.ts");
    let ts_runner_path = tmp_dir.join("replay.ts");
    let rs_runner_path = tmp_dir.join("replay.rs");
    let rs_bin_path = tmp_dir.join("replay_bin");

    fs::write(&traces_path, &json).expect("write traces.json");
    fs::write(&ts_path, &ts_code).expect("write generated ts");

    // 1. TypeScript differential replay runner (native Node 24 TypeScript execution!)
    let ts_runner = r#"
import fs from "node:fs";
import assert from "node:assert/strict";
import { initialState, step } from "./sandbox_migrate_v1.ts";

const suite = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
let totalSteps = 0;

for (const tc of suite.cases) {
  let machine = { state: initialState(), activeFrame: null };
  for (let i = 0; i < tc.steps.length; i++) {
    const s = tc.steps[i];
    let input;
    if (s.input.kind === "StartMigrate") {
      input = { kind: "StartMigrate", target: s.input.args.target };
    } else if (s.input.kind === "Resume") {
      if (s.input.outcome === "Rejected") input = { kind: "Resume", outcome: { kind: "Rejected" } };
      else if (s.input.outcome === "Ambiguous") input = { kind: "Resume", outcome: { kind: "Ambiguous" } };
      else if ("value" in s.input) input = { kind: "Resume", outcome: { kind: s.input.outcome, value: s.input.value } };
      else input = { kind: "Resume", outcome: { kind: s.input.outcome } };
    }
    const res = step(machine, input);
    machine = res.machine;

    assert.equal(
      machine.activeFrame ? machine.activeFrame.step : null,
      s.expected_checkpoint,
      `${tc.name} step ${i}: checkpoint mismatch`
    );
    assert.deepEqual(
      res.effects.map((e) => {
        const { kind, ...rest } = e;
        return { kind, args: rest };
      }),
      s.expected_effects,
      `${tc.name} step ${i}: effects mismatch`
    );
    assert.deepEqual(
      machine.state,
      s.expected_state,
      `${tc.name} step ${i}: state mismatch`
    );
    assert.deepEqual(
      res.finished ?? null,
      s.expected_finished,
      `${tc.name} step ${i}: finished mismatch`
    );
    totalSteps++;
  }
}
console.log(`TS_DRT_OK cases=${suite.cases.length} steps=${totalSteps}`);
"#;
    fs::write(&ts_runner_path, ts_runner).expect("write ts replay runner");

    // 2. Rust differential replay runner generated straight from the same TraceSuite
    let mut rs_cases = String::new();
    for tc in &suite.cases {
        rs_cases.push_str("    {\n        let mut m = Machine::new();\n");
        for step in &tc.steps {
            let input_expr = match &step.input {
                ilvm_core::traces::TraceInput::StartFlow { args, .. } => {
                    let target = args.get("target").unwrap();
                    format!("Input::StartMigrate {{ target: NodeId::{target} }}")
                }
                ilvm_core::traces::TraceInput::ResumeOk { effect, value } => {
                    let vname = format!("{}Ok", ilvm_core::ir::to_pascal_case(effect));
                    match value {
                        Some(ilvm_core::checker::Value::U64(n)) => {
                            format!("Input::Resume(EffectOutcome::{vname}({n}))")
                        }
                        Some(ilvm_core::checker::Value::Str(s)) => {
                            format!("Input::Resume(EffectOutcome::{vname}(String::from({s:?})))")
                        }
                        _ => format!("Input::Resume(EffectOutcome::{vname})"),
                    }
                }
                ilvm_core::traces::TraceInput::ResumeRejected => {
                    "Input::Resume(EffectOutcome::Rejected)".to_string()
                }
                ilvm_core::traces::TraceInput::ResumeAmbiguous => {
                    "Input::Resume(EffectOutcome::Ambiguous)".to_string()
                }
            };
            let cp_check = match &step.expected_checkpoint {
                None => "assert!(m.active_frame.is_none());".to_string(),
                Some(tag) => {
                    let variant = format!(
                        "V{}_{}",
                        suite.version,
                        ilvm_core::ir::to_pascal_case(
                            tag.trim_start_matches(&format!("v{}_", suite.version))
                        )
                    );
                    format!("assert!(matches!(m.active_frame, Some(CheckpointFrame::{variant} {{ .. }})));")
                }
            };
            let phase = step.expected_state.get("phase").unwrap();
            let owner = step.expected_state.get("owner").unwrap();
            let fence = step.expected_state.get("fence").unwrap();
            let fin_check = match &step.expected_finished {
                None => "assert_eq!(out.finished, None);".to_string(),
                Some(ilvm_core::traces::TraceFinished::Ok) => {
                    "assert_eq!(out.finished, Some(Ok(())));".to_string()
                }
                Some(ilvm_core::traces::TraceFinished::Err(e)) => {
                    format!("assert_eq!(out.finished, Some(Err({e:?})));")
                }
            };
            rs_cases.push_str(&format!(
                "        let out = m.step({input_expr}).unwrap();\n\
                 \x20       {cp_check}\n\
                 \x20       assert_eq!(m.state.phase, Phase::{phase});\n\
                 \x20       assert_eq!(m.state.owner, NodeId::{owner});\n\
                 \x20       assert_eq!(m.state.fence, {fence});\n\
                 \x20       assert_eq!(out.effects.len(), {});\n\
                 \x20       {fin_check}\n\
                 \x20       total_steps += 1;\n",
                step.expected_effects.len()
            ));
        }
        rs_cases.push_str("    }\n");
    }

    let rs_runner = format!(
        "{rs_code}\n\nfn main() {{\n    let mut total_steps = 0usize;\n{rs_cases}    println!(\"RS_DRT_OK cases={} steps={{}}\", total_steps);\n}}\n",
        suite.cases.len()
    );
    fs::write(&rs_runner_path, rs_runner).expect("write rs replay runner");

    // Compile & run Rust replay
    let rs_compile = Command::new("rustc")
        .arg("--edition=2024")
        .arg(&rs_runner_path)
        .arg("-o")
        .arg(&rs_bin_path)
        .output()
        .expect("rustc replay");
    assert!(
        rs_compile.status.success(),
        "rustc failed:\n{}",
        String::from_utf8_lossy(&rs_compile.stderr)
    );
    let rs_run = Command::new(&rs_bin_path).output().expect("run rust replay");
    assert!(
        rs_run.status.success(),
        "rust DRT replay failed:\n{}",
        String::from_utf8_lossy(&rs_run.stderr)
    );
    let rs_stdout = String::from_utf8_lossy(&rs_run.stdout);
    assert!(rs_stdout.contains("RS_DRT_OK"), "unexpected rust output: {rs_stdout}");

    // Run TypeScript replay via Node 24 (skip gracefully only if node is absent)
    if let Ok(ts_run) = Command::new("node")
        .arg(&ts_runner_path)
        .arg(&traces_path)
        .output()
    {
        assert!(
            ts_run.status.success(),
            "TypeScript DRT replay failed:\n{}",
            String::from_utf8_lossy(&ts_run.stderr)
        );
        let ts_stdout = String::from_utf8_lossy(&ts_run.stdout);
        assert!(ts_stdout.contains("TS_DRT_OK"), "unexpected ts output: {ts_stdout}");
    }

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn test_zero_intrusion_trace_check_valid_and_catches_skipped_fence_and_drift() {
    let spec = example_src("sandbox_migrate_v1.ilvm");
    let valid_log = example_src("runtime_trace_valid.jsonl");
    let skipped_fence_log = example_src("runtime_trace_skipped_fence.jsonl");

    // 1. Valid runtime trace passes completely
    let (_, ok_rep) = validate_trace_from_source(&spec, &valid_log).expect("valid trace parses");
    assert!(ok_rep.is_valid(), "expected valid trace, got {:?}", ok_rep.failure);
    assert_eq!(ok_rep.lines_checked, 5);
    assert_eq!(
        ok_rep.checkpoints_observed,
        vec!["bump", "snapshot", "fence_old", "start_target"]
    );

    // 2. Anti-vacuity: host implementation skips `fence_node` and calls `start_on` -> CAUGHT!
    let (_, bad_rep) =
        validate_trace_from_source(&spec, &skipped_fence_log).expect("bad trace parses");
    let fail = bad_rep
        .failure
        .expect("INV-ILVM-9: skipped fence_node MUST fail trace-check");
    assert_eq!(fail.code, "E_TRACE_EFFECT_MISMATCH");
    assert!(fail.message.contains("fence_node"));
    assert!(fail.message.contains("start_on"));

    // 3. Anti-vacuity: host state drifts from spec (`expect_state` mismatch) -> CAUGHT!
    let drifted_log = r#"
{"kind":"start","flow":"migrate","args":{"target":"NodeB"}}
{"kind":"effect_ok","effect":"bump_fence","value":2}
{"kind":"effect_ambiguous","effect":"checkpoint","expect_state":{"phase":"Running"}}
"#;
    let (_, drift_rep) = validate_trace_from_source(&spec, drifted_log).expect("drift trace parses");
    let drift_fail = drift_rep
        .failure
        .expect("runtime state drift MUST fail trace-check");
    assert_eq!(drift_fail.code, "E_TRACE_STATE_DRIFT");

    // 4. Anti-vacuity: monotonic fence decrease reported by buggy host -> CAUGHT!
    let regress_log = r#"
{"kind":"start","flow":"migrate","args":{"target":"NodeB"}}
{"kind":"effect_ok","effect":"bump_fence","value":0}
"#;
    let (_, mono_rep) = validate_trace_from_source(&spec, regress_log).expect("mono trace parses");
    let mono_fail = mono_rep
        .failure
        .expect("monotonic fence regression MUST fail trace-check");
    assert_eq!(mono_fail.code, "E_TRACE_MONOTONIC");
}
