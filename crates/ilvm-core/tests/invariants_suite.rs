use std::fs;
use std::path::PathBuf;
use std::process::Command;

use ilvm_core::checker::CheckConfig;
use ilvm_core::emit::Target;
use ilvm_core::{check_source, compile_source, diff_sources, emit_from_source};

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
