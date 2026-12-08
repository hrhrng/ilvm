//! CompCert-Style Verified Codegen Refinement & Strong Bisimulation Lean 4 Emitter.
//!
//! Pure, zero-I/O, zero-external-dependency (`BTreeMap`/`BTreeSet` only),
//! `#![forbid(unsafe_code)]`.
//!
//! Formally proves in the official Lean 4.36+ kernel (zero Mathlib, zero `sorryAx`, zero
//! `ofReduceBool`) that ILVM's compiled deterministic runtime representation refines and is
//! **strongly bisimilar** to the unbounded relational specification `Step` verified by
//! `emit/lean.rs`:
//!
//! 1. **64-Bit Bitmask Data-Representation Refinement (`BitVec 64` vs. extensional `Set_<Enum>`)**:
//!    Mirrors `emit/rust.rs`'s zero-allocation `u64` bitmask compression (`struct <Enum>Set(u64)`).
//!    Proves for every `set<Enum>` (`1 ≤ |Enum| ≤ 64`):
//!      - `wf_empty`, `wf_insert`, `wf_remove` (no upper garbage bits outside `0..|Enum|-1`)
//!      - `abs_empty`, `abs_insert`, `abs_remove`, `abs_contains`, `abs_len`
//!      - `abs_injective` (under `wf`, abstraction is an isomorphism!)
//!      - `wf_concretize`, `abs_concretize` (surjectivity for forward simulation)
//!
//! 2. **Compiled Deterministic Runtime `execStep` & `runExec`**:
//!    Models `emit/rust.rs`'s total deterministic `step(&mut self, input: Input) -> StepResult`
//!    with explicit `ExecInput` dispatch, fail-closed frame & `requires` rejection (no mutation
//!    on rejected inputs), `InMemoryPort::execute` effect `apply` semantics, and `BitVec 64`
//!    bitmask mutations.
//!
//! 3. **Four Machine-Checked CompCert Bisimulation & Safety-Transfer Theorems**:
//!      * `init_refines : Refines initialConcreteMachine initialMachine`
//!      * `execStep_sound` (Backward / Soundness Simulation):
//!        `∀ cm cm' inp m, Refines cm m → execStep cm inp = StepResult.Ok cm' → wfMachine cm' ∧ Step m (absMachine cm')`
//!      * `execStep_complete` (Forward Simulation — Strong Bisimulation Completeness):
//!        `∀ cm m m', Refines cm m → Step m m' → ∃ inp cm', execStep cm inp = StepResult.Ok cm' ∧ Refines cm' m'`
//!      * `compiled_exec_safety` (End-to-End Safety Transfer to Compiled Code):
//!        `∀ inputs : List ExecInput, let cm := runExec initialConcreteMachine inputs; wfMachine cm ∧ SafetyInv (absMachine cm)`
//!
//! 4. **Anti-Vacuity Compiler-Bug Injection (`RefinementFaultInjection`)**:
//!    - `WrongBitmaskRemove` (omits bitmask clear in `remove`) -> Lean 4 rejects `abs_remove` & `execStep_sound`
//!    - `DropGuardOnFirstInput` (drops a `requires` guard in `execStep`) -> Lean 4 rejects `execStep_sound`
//!    - `DropLastTransitionArm` (drops a transition branch in `execStep`) -> Lean 4 rejects `execStep_complete`

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::TypeExpr;
use crate::checker::{CheckConfig, MachineState, check_module};
use crate::emit::lean::{
    LeanCtorRecord, LeanEnv, build_unbounded_step_ctors, collect_finite_collections,
    emit_lean_val_expr, emit_lean_with_hints, format_frame_ctor_expr, lean_ident, lean_type,
    max_u64_const_in_module,
};
use crate::ir::{IrModule, to_pascal_case};

/// Optional deliberate compiler-bug injection for anti-vacuity verification of refinement proofs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum RefinementFaultInjection {
    /// Sound compilation (default): all 4 CompCert refinement/bisimulation theorems pass with zero `sorryAx`.
    #[default]
    None,
    /// Inject a bitmask codegen bug (`remove` fails to clear the bit) -> rejected by Lean 4!
    WrongBitmaskRemove,
    /// Inject a D6-style codegen bug (drop a precondition check on the first guarded input) -> rejected by Lean 4!
    DropGuardOnFirstInput,
    /// Inject a missing-branch codegen bug (reject the last transition arm unconditionally) -> rejected by Lean 4!
    DropLastTransitionArm,
}

/// Emit a complete standalone Lean 4 file proving CompCert-style data-representation refinement,
/// strong bisimulation (`execStep_sound` + `execStep_complete`), and end-to-end safety transfer
/// (`compiled_exec_safety`) for `ir`.
pub fn emit_lean_refinement(ir: &IrModule, cfg: &CheckConfig) -> String {
    emit_lean_refinement_with_fault(ir, cfg, RefinementFaultInjection::None)
}

/// Emit a Lean 4 refinement/bisimulation file with an optional fault injection for anti-vacuity tests.
pub fn emit_lean_refinement_with_fault(
    ir: &IrModule,
    cfg: &CheckConfig,
    fault: RefinementFaultInjection,
) -> String {
    let max_c = max_u64_const_in_module(ir);
    let hint_cfg = CheckConfig {
        max_concurrent_frames: 1,
        max_states: cfg.max_states.min(8_000),
        max_u64_bound: cfg.max_u64_bound.max(max_c.saturating_add(1)).min(8),
        ..CheckConfig::default()
    };
    let reachable_hints: Vec<MachineState> = match check_module(ir, &hint_cfg) {
        Ok(rep) => rep.reachable_states,
        Err(_) => Vec::new(),
    };

    // Start from the exact unbounded specification + `unbounded_safety` emitted by `lean.rs`
    let base = emit_lean_with_hints(ir, &reachable_hints);
    let ns = format!("{}V{}", to_pascal_case(&ir.name), ir.version);
    let end_marker = format!("end {ns}");
    let mut out = if let Some(pos) = base.rfind(&end_marker) {
        base[..pos].to_string()
    } else {
        base
    };

    let all_cps = ir.all_checkpoints();
    let cp_arg_types: BTreeMap<String, Vec<TypeExpr>> = all_cps
        .iter()
        .map(|(_, cp)| {
            let tys = if cp.quorum.is_none() {
                ir.effects
                    .get(&cp.effect)
                    .map(|e| e.params.iter().map(|p| p.ty.clone()).collect())
                    .unwrap_or_default()
            } else {
                Vec::new()
            };
            (cp.label.clone(), tys)
        })
        .collect();
    let ctors = build_unbounded_step_ctors(ir, &cp_arg_types);

    // Identify `set<Enum>` collections that Rust compiles to 64-bit bitmasks (`1 <= |Enum| <= 64`)
    // AND are NOT embedded inside `CheckpointFrame` / `Struct` / `Map` / `Option` (direct state fields
    // get full `BitVec 64` bitmask compression; complex nested sets stay extensional cleanly).
    let (all_set_enums, map_types) = collect_finite_collections(ir);
    let mut bitmask_enums: BTreeSet<String> = BTreeSet::new();
    for f in &ir.fields {
        if let TypeExpr::Set(inner) = &f.ty
            && let TypeExpr::Named(en) = inner.as_ref()
            && let Some(vs) = ir.enums.get(en)
            && !vs.is_empty()
            && vs.len() <= 64
        {
            bitmask_enums.insert(en.clone());
        }
    }
    // Exclude any enum set also used inside CheckpointFrame/Struct/Map/Fn params so type rewriting
    // on `ConcreteState` stays 100% type-exact without changing `CheckpointFrame`.
    let mut non_field_set_enums: BTreeSet<String> = BTreeSet::new();
    let mut scan_nested_sets = |ty: &TypeExpr| {
        let mut stack = vec![ty];
        while let Some(cur) = stack.pop() {
            match cur {
                TypeExpr::Set(inner) => {
                    if let TypeExpr::Named(en) = inner.as_ref() {
                        non_field_set_enums.insert(en.clone());
                    }
                }
                TypeExpr::Option(i) | TypeExpr::Secret(i) => stack.push(i),
                TypeExpr::Map(k, v) => {
                    stack.push(k);
                    stack.push(v);
                }
                _ => {}
            }
        }
    };
    for sfields in ir.structs.values() {
        for sf in sfields {
            scan_nested_sets(&sf.ty);
        }
    }
    for func in ir.functions.values() {
        for p in &func.params {
            scan_nested_sets(&p.ty);
        }
        scan_nested_sets(&func.ret);
    }
    for eff in ir.effects.values() {
        for p in &eff.params {
            scan_nested_sets(&p.ty);
        }
        scan_nested_sets(&eff.ret);
    }
    for fl in &ir.flows {
        for p in &fl.params {
            scan_nested_sets(&p.ty);
        }
        for cp in &fl.checkpoints {
            for (_, lty) in &cp.live_locals {
                scan_nested_sets(lty);
            }
        }
    }
    for f in &ir.fields {
        if !matches!(f.ty, TypeExpr::Set(_)) {
            scan_nested_sets(&f.ty);
        }
    }
    bitmask_enums.retain(|en| !non_field_set_enums.contains(en));
    let _ = &all_set_enums;

    let _ = writeln!(
        out,
        "-- ==========================================================================="
    );
    let _ = writeln!(
        out,
        "-- CompCert-Style Codegen Refinement & Strong Bisimulation (BitVec 64 + execStep)"
    );
    let _ = writeln!(
        out,
        "-- ===========================================================================\n"
    );

    // 1. Emit pure zero-import `BitVec 64` bitmask refinement lemmas (if any bitmask enum exists)
    if !bitmask_enums.is_empty() {
        emit_bv64_core_lemmas(&mut out);
        for ename in &bitmask_enums {
            let variants = &ir.enums[ename];
            emit_bitmask_set_refinement(&mut out, ename, variants, fault);
        }
    }

    // 2. Emit `ConcreteState`, `wfState`, `absState`, `concretizeState`, `ConcreteMachine`, `Refines`
    emit_concrete_machine_and_abstraction(&mut out, ir, &bitmask_enums);

    // 3. Emit deterministic compiled `ExecInput`, `StepResult`, `execStep`, `runExec`
    let (input_ctors, drop_guard_idx, drop_arm_idx) =
        emit_compiled_exec_step(&mut out, ir, &ctors, &bitmask_enums, fault);
    let _ = (drop_guard_idx, drop_arm_idx);

    // 4. Emit all 4 CompCert refinement / bisimulation / safety-transfer proofs
    emit_refinement_theorems(
        &mut out,
        ir,
        &ctors,
        &input_ctors,
        &bitmask_enums,
        &map_types,
    );

    let _ = writeln!(out, "end {ns}");
    out
}

fn emit_bv64_core_lemmas(out: &mut String) {
    let _ = writeln!(
        out,
        "private theorem bv64_test_bit (b : BitVec 64) (i : Nat) (hi : i < 64) :\n\
         \x20   ((b &&& ((1#64) <<< i)) != 0#64) = b.getLsbD i := by\n\
         \x20 cases h : b.getLsbD i\n\
         \x20 · rw [bne_eq_false_iff_eq]\n\
         \x20   apply BitVec.eq_of_getLsbD_eq\n\
         \x20   intro j hj\n\
         \x20   simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, BitVec.getLsbD_one]\n\
         \x20   by_cases hji : j = i\n\
         \x20   · subst hji; simp [h]\n\
         \x20   · cases hb : b.getLsbD j <;> simp\n\
         \x20     intro _ _\n\
         \x20     omega\n\
         \x20 · rw [bne_iff_ne]\n\
         \x20   intro heq\n\
         \x20   have := congrArg (fun x => BitVec.getLsbD x i) heq\n\
         \x20   simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one,\n\
         \x20              BitVec.getLsbD_zero, hi, h] at this\n\
         \x20   simp at this\n\n\
         private theorem bv64_test_or_bit (b : BitVec 64) (i k : Nat) (hi : i < 64) (hk : k < 64) :\n\
         \x20   ((b ||| ((1#64) <<< k)) &&& ((1#64) <<< i) != 0#64) =\n\
         \x20     (if i = k then true else ((b &&& ((1#64) <<< i)) != 0#64)) := by\n\
         \x20 rw [bv64_test_bit _ i hi, bv64_test_bit _ i hi]\n\
         \x20 simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]\n\
         \x20 by_cases hik : i = k\n\
         \x20 · subst hik; simp [hi]\n\
         \x20 · simp [hik]; intro _ _ _; omega\n\n\
         private theorem bv64_test_andnot_bit (b : BitVec 64) (i k : Nat) (hi : i < 64) (hk : k < 64) :\n\
         \x20   ((b &&& ~~~((1#64) <<< k)) &&& ((1#64) <<< i) != 0#64) =\n\
         \x20     (if i = k then false else ((b &&& ((1#64) <<< i)) != 0#64)) := by\n\
         \x20 rw [bv64_test_bit _ i hi, bv64_test_bit _ i hi]\n\
         \x20 simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]\n\
         \x20 by_cases hik : i = k\n\
         \x20 · subst hik; simp [hi]\n\
         \x20 · simp [hik, hi]; intro _; omega\n\n\
         private theorem bv64_wf_or_bit (b : BitVec 64) (n k : Nat) (hk : k < n)\n\
         \x20   (hwf : ∀ j : Nat, n ≤ j → j < 64 → b.getLsbD j = false) :\n\
         \x20   ∀ j : Nat, n ≤ j → j < 64 → (b ||| ((1#64) <<< k)).getLsbD j = false := by\n\
         \x20 intro j hnj hj64\n\
         \x20 simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, hwf j hnj hj64]\n\
         \x20 simp; intro _ _; omega\n\n\
         private theorem bv64_wf_andnot_bit (b : BitVec 64) (n k : Nat)\n\
         \x20   (hwf : ∀ j : Nat, n ≤ j → j < 64 → b.getLsbD j = false) :\n\
         \x20   ∀ j : Nat, n ≤ j → j < 64 → (b &&& ~~~((1#64) <<< k)).getLsbD j = false := by\n\
         \x20 intro j hnj hj64\n\
         \x20 simp only [BitVec.getLsbD_and, hwf j hnj hj64, Bool.false_and]\n"
    );
}

fn emit_bitmask_set_refinement(
    out: &mut String,
    ename: &str,
    variants: &[String],
    fault: RefinementFaultInjection,
) {
    let bm = format!("BitmaskSet_{ename}");
    let abs_ty = format!("Set_{ename}");
    let k = variants.len();

    let _ = writeln!(
        out,
        "/-- Concrete compiled 64-bit bitmask set mirroring `emit/rust.rs` (`struct {ename}Set(u64)`). -/\n\
         structure {bm} where\n\
         \x20 bits : BitVec 64\n\
         \x20 deriving DecidableEq, Repr\n"
    );
    let _ = writeln!(out, "@[simp] def {bm}.tag : {ename} → Nat");
    for (vi, v) in variants.iter().enumerate() {
        let _ = writeln!(out, "  | {ename}.{v} => {vi}");
    }
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "/-- Representation invariant: all unused bits `j ∈ [{k}, 64)` are zero. -/\n\
         def {bm}.wf (s : {bm}) : Prop :=\n\
         \x20 ∀ j : Nat, {k} ≤ j → j < 64 → s.bits.getLsbD j = false\n\n\
         def {bm}.empty : {bm} := ⟨0#64⟩\n\n\
         def {bm}.insert (s : {bm}) (e : {ename}) : {bm} :=\n\
         \x20 ⟨s.bits ||| ((1#64) <<< {bm}.tag e)⟩\n"
    );

    if fault == RefinementFaultInjection::WrongBitmaskRemove {
        // Deliberate compiler bug: `remove` forgets to clear the bit!
        let _ = writeln!(
            out,
            "-- [FAULT INJECTED: WrongBitmaskRemove] Buggy remove leaves bits unchanged!\n\
             def {bm}.remove (s : {bm}) (_e : {ename}) : {bm} := s\n"
        );
    } else {
        let _ = writeln!(
            out,
            "def {bm}.remove (s : {bm}) (e : {ename}) : {bm} :=\n\
             \x20 ⟨s.bits &&& ~~~((1#64) <<< {bm}.tag e)⟩\n"
        );
    }

    let _ = writeln!(
        out,
        "def {bm}.contains (s : {bm}) (e : {ename}) : Bool :=\n\
         \x20 (s.bits &&& ((1#64) <<< {bm}.tag e)) != 0#64\n"
    );
    let len_terms: Vec<String> = variants
        .iter()
        .map(|v| format!("(if s.contains {ename}.{v} then 1 else 0)"))
        .collect();
    let _ = writeln!(
        out,
        "def {bm}.len (s : {bm}) : Nat :=\n  {}\n",
        len_terms.join(" + ")
    );

    // Abstraction & concretization maps
    let _ = writeln!(out, "def abs_{abs_ty} (s : {bm}) : {abs_ty} := {{");
    for v in variants {
        let _ = writeln!(out, "  has_{v} := s.contains {ename}.{v}");
    }
    let _ = writeln!(out, "}}\n");

    let _ = writeln!(
        out,
        "private def {bm}.insertIf (cond : Bool) (s : {bm}) (e : {ename}) : {bm} :=\n\
         \x20 if cond then s.insert e else s\n"
    );
    let _ = writeln!(out, "def concretize_{abs_ty} (a : {abs_ty}) : {bm} :=");
    let mut expr = format!("{bm}.empty");
    for v in variants {
        expr = format!("({bm}.insertIf a.has_{v} ({expr}) {ename}.{v})");
    }
    let _ = writeln!(out, "  {expr}\n");

    // 1. wf_empty, wf_insert, wf_remove
    let _ = writeln!(
        out,
        "@[simp] theorem {bm}.wf_empty : {bm}.wf {bm}.empty := by\n\
         \x20 intro j _ _; simp [{bm}.empty]\n"
    );
    let _ = writeln!(
        out,
        "@[simp] theorem {bm}.wf_insert (s : {bm}) (e : {ename}) (hwf : s.wf) : (s.insert e).wf := by\n\
         \x20 cases e <;> (dsimp only [{bm}.wf, {bm}.insert, {bm}.tag]; exact bv64_wf_or_bit s.bits {k} _ (by omega) hwf)\n"
    );
    let _ = writeln!(
        out,
        "@[simp] theorem {bm}.wf_remove (s : {bm}) (e : {ename}) (hwf : s.wf) : (s.remove e).wf := by\n\
         \x20 cases e <;> (dsimp only [{bm}.wf, {bm}.remove, {bm}.tag]; exact bv64_wf_andnot_bit s.bits {k} _ hwf)\n"
    );

    // 2. abs_empty, abs_insert, abs_remove, abs_contains, abs_len
    let _ = writeln!(
        out,
        "@[simp] theorem {bm}.abs_empty : abs_{abs_ty} {bm}.empty = {abs_ty}.empty := by\n\
         \x20 simp [abs_{abs_ty}, {bm}.empty, {bm}.contains, {abs_ty}.empty]\n"
    );
    let qmarks = vec!["?_"; k].join(", ");
    let _ = writeln!(
        out,
        "@[simp] theorem {bm}.abs_insert (s : {bm}) (e : {ename}) :\n\
         \x20   abs_{abs_ty} (s.insert e) = {abs_ty}.insert (abs_{abs_ty} s) e := by\n\
         \x20 cases e <;> (\n\
         \x20   simp only [abs_{abs_ty}, {bm}.insert, {bm}.contains, {bm}.tag, {abs_ty}.insert, {abs_ty}.mk.injEq]\n\
         \x20   refine ⟨{qmarks}⟩ <;> (rw [bv64_test_or_bit _ _ _ (by omega) (by omega)]; rfl))\n"
    );
    let _ = writeln!(
        out,
        "@[simp] theorem {bm}.abs_remove (s : {bm}) (e : {ename}) :\n\
         \x20   abs_{abs_ty} (s.remove e) = {abs_ty}.remove (abs_{abs_ty} s) e := by\n\
         \x20 cases e <;> (\n\
         \x20   simp only [abs_{abs_ty}, {bm}.remove, {bm}.contains, {bm}.tag, {abs_ty}.remove, {abs_ty}.mk.injEq]\n\
         \x20   refine ⟨{qmarks}⟩ <;> (rw [bv64_test_andnot_bit _ _ _ (by omega) (by omega)]; rfl))\n"
    );
    let _ = writeln!(
        out,
        "@[simp] theorem {bm}.abs_contains (s : {bm}) (e : {ename}) :\n\
         \x20   s.contains e = {abs_ty}.contains (abs_{abs_ty} s) e := by\n\
         \x20 cases e <;> rfl\n"
    );
    let _ = writeln!(
        out,
        "@[simp] theorem {bm}.abs_len (s : {bm}) :\n\
         \x20   s.len = {abs_ty}.len (abs_{abs_ty} s) := rfl\n"
    );

    // 3. abs_injective under `wf` (true isomorphism!)
    let mut inj_body = String::new();
    for vi in 0..k {
        let _ = writeln!(
            inj_body,
            "    · by_cases h_{vi} : j = {vi}"
        );
        let _ = writeln!(
            inj_body,
            "      · subst h_{vi}"
        );
        let v = &variants[vi];
        let _ = writeln!(
            inj_body,
            "        have hc : s1.contains {ename}.{v} = s2.contains {ename}.{v} := congrArg {abs_ty}.has_{v} habs"
        );
        let _ = writeln!(
            inj_body,
            "        simp only [{bm}.contains, {bm}.tag, bv64_test_bit _ {vi} (by omega)] at hc; exact hc"
        );
    }
    let _ = writeln!(
        out,
        "theorem {bm}.abs_injective (s1 s2 : {bm}) (h1 : s1.wf) (h2 : s2.wf)\n\
         \x20   (habs : abs_{abs_ty} s1 = abs_{abs_ty} s2) : s1 = s2 := by\n\
         \x20 rcases s1 with ⟨b1⟩; rcases s2 with ⟨b2⟩\n\
         \x20 congr 1\n\
         \x20 apply BitVec.eq_of_getLsbD_eq\n\
         \x20 intro j hj\n\
         \x20 by_cases hlt : j < {k}"
    );
    let mut case_chain = String::new();
    for (vi, v) in variants.iter().enumerate() {
        let _ = writeln!(
            case_chain,
            "  · have hcases : {} := by omega",
            (0..k)
                .map(|idx| format!("j = {idx}"))
                .collect::<Vec<_>>()
                .join(" ∨ ")
        );
        let _ = (vi, v);
        break;
    }
    let _ = out.push_str(&case_chain);
    let _ = writeln!(out, "    repeat (any_goals rcases hcases with rfl | hcases)");
    for (vi, v) in variants.iter().enumerate() {
        let _ = writeln!(
            out,
            "    · have hc : ({bm}.mk b1).contains {ename}.{v} = ({bm}.mk b2).contains {ename}.{v} := congrArg {abs_ty}.has_{v} habs\n\
             \x20     simp only [{bm}.contains, {bm}.tag, bv64_test_bit _ {vi} (by omega)] at hc; exact hc"
        );
    }
    let _ = writeln!(
        out,
        "  · rw [h1 j (by omega) hj, h2 j (by omega) hj]\n"
    );

    // 4. wf_concretize & abs_concretize (O(k) linear-time surjectivity for Forward Bisimulation)
    let _ = writeln!(
        out,
        "private theorem {bm}.wf_insertIf (cond : Bool) (s : {bm}) (e : {ename}) (hwf : s.wf) :\n\
         \x20   ({bm}.insertIf cond s e).wf := by\n\
         \x20 cases cond <;> simp [{bm}.insertIf, {bm}.wf_insert, hwf]\n\n\
         private theorem {bm}.abs_insertIf (cond : Bool) (s : {bm}) (e : {ename}) :\n\
         \x20   abs_{abs_ty} ({bm}.insertIf cond s e) = if cond then {abs_ty}.insert (abs_{abs_ty} s) e else abs_{abs_ty} s := by\n\
         \x20 cases cond <;> simp [{bm}.insertIf, {bm}.abs_insert]\n\n\
         @[simp] theorem {bm}.wf_concretize (a : {abs_ty}) : (concretize_{abs_ty} a).wf := by\n\
         \x20 dsimp only [concretize_{abs_ty}]\n\
         \x20 repeat (first | exact {bm}.wf_empty | apply {bm}.wf_insertIf)\n\n\
         @[simp] theorem {bm}.abs_concretize (a : {abs_ty}) : abs_{abs_ty} (concretize_{abs_ty} a) = a := by\n\
         \x20 rcases a with ⟨{}⟩\n\
         \x20 dsimp only [concretize_{abs_ty}]\n\
         \x20 simp only [{bm}.abs_insertIf, {bm}.abs_empty]\n\
         \x20 {} simp [{abs_ty}.empty, {abs_ty}.insert]\n",
        (0..k).map(|i| format!("b_{i}")).collect::<Vec<_>>().join(", "),
        (0..k).map(|i| format!("cases b_{i} <;>")).collect::<Vec<_>>().join(" ")
    );
    let _ = inj_body;
}

fn rewrite_expr_to_concrete(expr: &str, bitmask_enums: &BTreeSet<String>) -> String {
    let mut res = expr.replace("__s", "__cs");
    for en in bitmask_enums {
        res = res.replace(&format!("Set_{en}."), &format!("BitmaskSet_{en}."));
    }
    res
}

fn concrete_field_type(ty: &TypeExpr, ir: &IrModule, bitmask_enums: &BTreeSet<String>) -> String {
    if let TypeExpr::Set(inner) = ty
        && let TypeExpr::Named(en) = inner.as_ref()
        && bitmask_enums.contains(en)
    {
        return format!("BitmaskSet_{en}");
    }
    lean_type(ty, ir)
}

fn emit_concrete_machine_and_abstraction(
    out: &mut String,
    ir: &IrModule,
    bitmask_enums: &BTreeSet<String>,
) {
    let state_ty = &ir.state_name;
    let _ = writeln!(
        out,
        "/-- Compiled concrete runtime state (with 64-bit `BitVec 64` bitmask sets mirroring `emit/rust.rs`). -/\n\
         structure ConcreteState where"
    );
    for f in &ir.fields {
        let _ = writeln!(
            out,
            "  {} : {}",
            lean_ident(&f.name),
            concrete_field_type(&f.ty, ir, bitmask_enums)
        );
    }
    let _ = writeln!(out, "  deriving DecidableEq, Repr\n");

    let init_env = LeanEnv {
        fields: BTreeMap::new(),
        locals: BTreeMap::new(),
        field_types: ir.fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect(),
        local_types: BTreeMap::new(),
    };
    let _ = writeln!(out, "@[simp] def initialConcreteState : ConcreteState := {{");
    for f in &ir.fields {
        let init_abs = emit_lean_val_expr(&f.init, ir, &init_env, Some(&f.ty));
        if let TypeExpr::Set(inner) = &f.ty
            && let TypeExpr::Named(en) = inner.as_ref()
            && bitmask_enums.contains(en)
        {
            let _ = writeln!(
                out,
                "  {} := concretize_Set_{en} ({init_abs})",
                lean_ident(&f.name)
            );
        } else {
            let init_c = rewrite_expr_to_concrete(&init_abs, bitmask_enums);
            let _ = writeln!(out, "  {} := {init_c}", lean_ident(&f.name));
        }
    }
    let _ = writeln!(out, "}}\n");

    let mut wf_conjs = Vec::new();
    for f in &ir.fields {
        if let TypeExpr::Set(inner) = &f.ty
            && let TypeExpr::Named(en) = inner.as_ref()
            && bitmask_enums.contains(en)
        {
            wf_conjs.push(format!("cs.{}.wf", lean_ident(&f.name)));
        }
    }
    let wf_body = if wf_conjs.is_empty() {
        "True".to_string()
    } else {
        wf_conjs.join(" ∧ ")
    };
    let _ = writeln!(out, "def wfState (cs : ConcreteState) : Prop :=\n  {wf_body}\n");

    let _ = writeln!(out, "def absState (cs : ConcreteState) : {state_ty} := {{");
    for f in &ir.fields {
        let fid = lean_ident(&f.name);
        if let TypeExpr::Set(inner) = &f.ty
            && let TypeExpr::Named(en) = inner.as_ref()
            && bitmask_enums.contains(en)
        {
            let _ = writeln!(out, "  {fid} := abs_Set_{en} cs.{fid}");
        } else {
            let _ = writeln!(out, "  {fid} := cs.{fid}");
        }
    }
    let _ = writeln!(out, "}}\n");

    let _ = writeln!(out, "def concretizeState (s : {state_ty}) : ConcreteState := {{");
    for f in &ir.fields {
        let fid = lean_ident(&f.name);
        if let TypeExpr::Set(inner) = &f.ty
            && let TypeExpr::Named(en) = inner.as_ref()
            && bitmask_enums.contains(en)
        {
            let _ = writeln!(out, "  {fid} := concretize_Set_{en} s.{fid}");
        } else {
            let _ = writeln!(out, "  {fid} := s.{fid}");
        }
    }
    let _ = writeln!(out, "}}\n");

    let mut bm_simps = String::new();
    for en in bitmask_enums {
        let _ = write!(
            bm_simps,
            ", BitmaskSet_{en}.wf_empty, BitmaskSet_{en}.wf_insert, BitmaskSet_{en}.wf_remove, \
             BitmaskSet_{en}.wf_concretize, BitmaskSet_{en}.abs_empty, BitmaskSet_{en}.abs_insert, \
             BitmaskSet_{en}.abs_remove, BitmaskSet_{en}.abs_contains, BitmaskSet_{en}.abs_len, \
             BitmaskSet_{en}.abs_concretize"
        );
    }

    let _ = writeln!(
        out,
        "@[simp] theorem wf_concretizeState (s : {state_ty}) : wfState (concretizeState s) := by\n\
         \x20 simp [wfState, concretizeState{bm_simps}]\n\n\
         @[simp] theorem abs_concretizeState (s : {state_ty}) : absState (concretizeState s) = s := by\n\
         \x20 cases s; simp [absState, concretizeState{bm_simps}]\n\n\
         theorem absState_injective (cs1 cs2 : ConcreteState) (h1 : wfState cs1) (h2 : wfState cs2)\n\
         \x20   (habs : absState cs1 = absState cs2) : cs1 = cs2 := by\n\
         \x20 rcases cs1 with ⟨{}⟩; rcases cs2 with ⟨{}⟩\n\
         \x20 simp only [wfState] at h1 h2\n\
         \x20 simp only [absState, {state_ty}.mk.injEq] at habs\n\
         \x20 congr 1",
        ir.fields
            .iter()
            .enumerate()
            .map(|(i, _)| format!("a_{i}"))
            .collect::<Vec<_>>()
            .join(", "),
        ir.fields
            .iter()
            .enumerate()
            .map(|(i, _)| format!("b_{i}"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    // Discharge each field equality in `absState_injective`
    let n_fields = ir.fields.len();
    let n_wf = wf_conjs.len();
    let mut wf_idx = 0usize;
    for (fi, f) in ir.fields.iter().enumerate() {
        let habs_proj = if n_fields == 1 {
            "habs".to_string()
        } else {
            let mut p = "habs".to_string();
            for _ in 0..fi {
                p.push_str(".2");
            }
            if fi + 1 < n_fields {
                p.push_str(".1");
            }
            p
        };
        if let TypeExpr::Set(inner) = &f.ty
            && let TypeExpr::Named(en) = inner.as_ref()
            && bitmask_enums.contains(en)
        {
            let proj = |base: &str| {
                if n_wf == 1 {
                    base.to_string()
                } else {
                    let mut p = base.to_string();
                    for _ in 0..wf_idx {
                        p.push_str(".2");
                    }
                    if wf_idx + 1 < n_wf {
                        p.push_str(".1");
                    }
                    p
                }
            };
            let _ = writeln!(
                out,
                "  · exact BitmaskSet_{en}.abs_injective _ _ ({}) ({}) ({habs_proj})",
                proj("h1"),
                proj("h2")
            );
            wf_idx += 1;
        } else {
            let _ = writeln!(out, "  · exact {habs_proj}");
        }
    }
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "structure ConcreteMachine where\n\
         \x20 state : ConcreteState\n\
         \x20 frame : CheckpointFrame\n\
         \x20 deriving DecidableEq, Repr\n\n\
         @[simp] def initialConcreteMachine : ConcreteMachine :=\n\
         \x20 {{ state := initialConcreteState, frame := CheckpointFrame.Idle }}\n\n\
         def wfMachine (cm : ConcreteMachine) : Prop := wfState cm.state\n\n\
         def absMachine (cm : ConcreteMachine) : Machine :=\n\
         \x20 {{ state := absState cm.state, frame := cm.frame }}\n\n\
         /-- Formal CompCert refinement relation between compiled concrete machine and abstract spec. -/\n\
         def Refines (cm : ConcreteMachine) (m : Machine) : Prop :=\n\
         \x20 wfMachine cm ∧ absMachine cm = m\n"
    );
}

struct ExecInputSpec {
    ctor_idx: usize,
    input_name: String,
    /// Binders carried on the `ExecInput` variant (excludes `__s` and frame-stored args).
    input_binders: Vec<(String, String)>,
}

fn emit_compiled_exec_step(
    out: &mut String,
    ir: &IrModule,
    ctors: &[LeanCtorRecord],
    bitmask_enums: &BTreeSet<String>,
    fault: RefinementFaultInjection,
) -> (Vec<ExecInputSpec>, Option<usize>, Option<usize>) {
    let mut inputs: Vec<ExecInputSpec> = Vec::new();
    for (ci, c) in ctors.iter().enumerate() {
        let ibs: Vec<(String, String)> = c
            .binders
            .iter()
            .filter(|(bn, _)| bn != &c.src_state_var && !c.src_frame_args.contains(bn))
            .cloned()
            .collect();
        inputs.push(ExecInputSpec {
            ctor_idx: ci,
            input_name: format!("in_{}", c.name),
            input_binders: ibs,
        });
    }

    let drop_guard_idx = if fault == RefinementFaultInjection::DropGuardOnFirstInput {
        ctors.iter().position(|c| !c.premises.is_empty())
    } else {
        None
    };
    let drop_arm_idx = if fault == RefinementFaultInjection::DropLastTransitionArm && !ctors.is_empty() {
        Some(ctors.len() - 1)
    } else {
        None
    };

    let _ = writeln!(out, "inductive ExecInput where");
    if inputs.is_empty() {
        let _ = writeln!(out, "  | noop");
    } else {
        for inp in &inputs {
            let mut sig = String::new();
            for (bn, bt) in &inp.input_binders {
                let _ = write!(sig, " ({bn} : {bt})");
            }
            let _ = writeln!(out, "  | {}{sig}", inp.input_name);
        }
    }
    let _ = writeln!(out, "  deriving DecidableEq, Repr\n");

    let _ = writeln!(
        out,
        "inductive StepResult (α : Type) where\n\
         \x20 | Ok (next : α)\n\
         \x20 | Rejected (reason : String)\n\
         \x20 deriving DecidableEq, Repr\n"
    );

    let _ = writeln!(
        out,
        "/-- Total, deterministic, fail-closed compiled transition function mirroring `emit/rust.rs::step`. -/\n\
         def execStep (cm : ConcreteMachine) (inp : ExecInput) : StepResult ConcreteMachine :="
    );
    if inputs.is_empty() {
        let _ = writeln!(out, "  StepResult.Rejected \"no_transitions\"\n");
    } else {
        let _ = writeln!(out, "  match inp with");
        for (ii, inp) in inputs.iter().enumerate() {
            let c = &ctors[inp.ctor_idx];
            let pat_args = if inp.input_binders.is_empty() {
                String::new()
            } else {
                format!(
                    " {}",
                    inp.input_binders
                        .iter()
                        .map(|(n, _)| n.as_str())
                        .collect::<Vec<_>>()
                        .join(" ")
                )
            };
            let _ = writeln!(out, "  | ExecInput.{}{pat_args} =>", inp.input_name);
            if drop_arm_idx == Some(ii) {
                let _ = writeln!(
                    out,
                    "      -- [FAULT INJECTED: DropLastTransitionArm]\n\
                     \x20     StepResult.Rejected \"dropped_arm\""
                );
                continue;
            }
            let src_fpat = format_frame_ctor_expr(ir.version, &c.src_frame, &c.src_frame_args);
            let next_cs = rewrite_expr_to_concrete(&c.next_state_expr, bitmask_enums);
            let next_fr = rewrite_expr_to_concrete(&c.next_frame_expr, bitmask_enums);
            let ok_expr = format!("StepResult.Ok {{ state := {next_cs}, frame := {next_fr} }}");

            let _ = writeln!(out, "      match cm.frame with");
            let _ = writeln!(out, "      | {src_fpat} =>");
            let _ = writeln!(out, "        let __cs := cm.state");
            if c.premises.is_empty() || drop_guard_idx == Some(ii) {
                if drop_guard_idx == Some(ii) {
                    let _ = writeln!(
                        out,
                        "        -- [FAULT INJECTED: DropGuardOnFirstInput] Skipped precondition!"
                    );
                }
                let _ = writeln!(out, "        {ok_expr}");
            } else {
                let conds: Vec<String> = c
                    .premises
                    .iter()
                    .map(|p| format!("({})", rewrite_expr_to_concrete(p, bitmask_enums)))
                    .collect();
                let _ = writeln!(
                    out,
                    "        if ({}) then {ok_expr} else StepResult.Rejected \"guard_failed\"",
                    conds.join(" ∧ ")
                );
            }
            let _ = writeln!(out, "      | _ => StepResult.Rejected \"wrong_frame\"");
        }
        let _ = writeln!(out);
    }

    let _ = writeln!(
        out,
        "/-- Deterministic multi-step runtime driver over an arbitrary sequence of inputs. -/\n\
         def runExec (cm : ConcreteMachine) : List ExecInput → ConcreteMachine\n\
         \x20 | [] => cm\n\
         \x20 | inp :: rest =>\n\
         \x20   match execStep cm inp with\n\
         \x20   | StepResult.Ok cm' => runExec cm' rest\n\
         \x20   | StepResult.Rejected _ => runExec cm rest\n"
    );

    (inputs, drop_guard_idx, drop_arm_idx)
}

fn emit_refinement_theorems(
    out: &mut String,
    ir: &IrModule,
    ctors: &[LeanCtorRecord],
    inputs: &[ExecInputSpec],
    bitmask_enums: &BTreeSet<String>,
    map_types: &BTreeSet<(String, TypeExpr)>,
) {
    let mut simp_lemmas: Vec<String> = vec![
        "wfMachine".to_string(),
        "absMachine".to_string(),
        "wfState".to_string(),
        "absState".to_string(),
        "Refines".to_string(),
    ];
    for en in bitmask_enums {
        simp_lemmas.push(format!("BitmaskSet_{en}.wf_empty"));
        simp_lemmas.push(format!("BitmaskSet_{en}.wf_insert"));
        simp_lemmas.push(format!("BitmaskSet_{en}.wf_remove"));
        simp_lemmas.push(format!("BitmaskSet_{en}.abs_empty"));
        simp_lemmas.push(format!("BitmaskSet_{en}.abs_insert"));
        simp_lemmas.push(format!("BitmaskSet_{en}.abs_remove"));
        simp_lemmas.push(format!("BitmaskSet_{en}.abs_contains"));
        simp_lemmas.push(format!("BitmaskSet_{en}.abs_len"));
    }
    let _ = map_types;
    let simp_str = simp_lemmas.join(", ");

    // Helper: bitmask-equality rewrite tactic if any bitmask field is compared by `=` in guards
    let mut bm_eq_rewrites = String::new();
    for en in bitmask_enums {
        let _ = write!(
            bm_eq_rewrites,
            ", BitmaskSet_{en}.abs_empty, BitmaskSet_{en}.abs_insert, BitmaskSet_{en}.abs_remove, \
             BitmaskSet_{en}.abs_contains, BitmaskSet_{en}.abs_len"
        );
    }

    // Theorem 1: init_refines
    let _ = writeln!(
        out,
        "/-- Theorem 1 (Initial Refinement): compiled initial bitmask machine refines `initialMachine`. -/\n\
         theorem init_refines : Refines initialConcreteMachine initialMachine := by\n\
         \x20 simp [initialConcreteMachine, initialConcreteState, initialMachine, initialState, {simp_str}{}]\n",
        bitmask_enums
            .iter()
            .map(|en| format!(", BitmaskSet_{en}.wf_concretize, BitmaskSet_{en}.abs_concretize"))
            .collect::<String>()
    );

    // Theorem 2: Per-input soundness lemmas + `execStep_sound` (Backward Simulation)
    let emit_sound_body = |out: &mut String, c: &LeanCtorRecord| {
        let mut step_args = Vec::new();
        for (bn, _) in &c.binders {
            if bn == &c.src_state_var {
                step_args.push("(absState __cs)".to_string());
            } else {
                step_args.push(bn.clone());
            }
        }
        if !c.premises.is_empty() {
            let conds: Vec<String> = c
                .premises
                .iter()
                .map(|p| format!("({})", rewrite_expr_to_concrete(p, bitmask_enums)))
                .collect();
            let guard_expr = conds.join(" ∧ ");
            let _ = writeln!(out, "    dsimp only at hex");
            let _ = writeln!(out, "    by_cases hcond : ({guard_expr})");
            let _ = writeln!(out, "    · rw [if_pos hcond] at hex");
            let _ = writeln!(out, "      injection hex with hcm'; subst hcm'");
            let _ = writeln!(out, "      refine ⟨?_, ?_⟩");
            let _ = writeln!(out, "      · simp_all [{simp_str}]");
            let _ = writeln!(
                out,
                "      · simp only [absMachine, absState{bm_eq_rewrites}]\n\
                 \x20       apply Step.{} {}\n\
                 \x20       all_goals (first | (simp_all [absState{bm_eq_rewrites}]; done) | (simp_all [absState{bm_eq_rewrites}]; omega) | grind)",
                c.name,
                step_args.join(" ")
            );
            let _ = writeln!(out, "    · rw [if_neg hcond] at hex; simp at hex");
        } else {
            let _ = writeln!(out, "    dsimp only at hex");
            let _ = writeln!(out, "    injection hex with hcm'; subst hcm'");
            let _ = writeln!(out, "    refine ⟨?_, ?_⟩");
            let _ = writeln!(out, "    · simp_all [{simp_str}]");
            let _ = writeln!(
                out,
                "    · simp only [absMachine, absState{bm_eq_rewrites}]\n\
                 \x20     exact Step.{} {}",
                c.name,
                step_args.join(" ")
            );
        }
    };

    for inp in inputs {
        let c = &ctors[inp.ctor_idx];
        let mut sig = String::from("(cm cm' : ConcreteMachine) (m : Machine)");
        for (bn, bt) in &inp.input_binders {
            let _ = write!(sig, " ({bn} : {bt})");
        }
        let call_args = if inp.input_binders.is_empty() {
            String::new()
        } else {
            format!(
                " {}",
                inp.input_binders
                    .iter()
                    .map(|(n, _)| n.as_str())
                    .collect::<Vec<_>>()
                    .join(" ")
            )
        };
        let _ = writeln!(
            out,
            "private theorem sound_{} {sig}\n\
             \x20   (href : Refines cm m)\n\
             \x20   (hex : execStep cm (ExecInput.{}{call_args}) = StepResult.Ok cm') :\n\
             \x20   wfMachine cm' ∧ Step m (absMachine cm') := by\n\
             \x20 rcases cm with ⟨__cs, __fr⟩\n\
             \x20 rcases href with ⟨hwf, rfl⟩\n\
             \x20 dsimp only [execStep] at hex",
            c.name, inp.input_name
        );
        // Split on frame and emit proof body INSIDE the matching branch!
        let all_cps = ir.all_checkpoints();
        if all_cps.is_empty() {
            let _ = writeln!(out, "  cases __fr");
            emit_sound_body(out, c);
        } else {
            let _ = writeln!(out, "  cases __fr with");
            if c.src_frame == "Idle" {
                let _ = writeln!(out, "  | Idle =>");
                emit_sound_body(out, c);
            } else {
                let _ = writeln!(out, "  | Idle => simp at hex");
            }
            for (_, cp) in &all_cps {
                let pat_name = format!("v{}_{}", ir.version, cp.label);
                if cp.label == c.src_frame {
                    let bstr = if c.src_frame_args.is_empty() {
                        String::new()
                    } else {
                        format!(" {}", c.src_frame_args.join(" "))
                    };
                    let _ = writeln!(out, "  | {pat_name}{bstr} =>");
                    emit_sound_body(out, c);
                } else {
                    let _ = writeln!(out, "  | {pat_name} => simp at hex");
                }
            }
        }
        let _ = writeln!(out);
    }

    let _ = writeln!(
        out,
        "/-- Theorem 2 (Backward / Soundness Simulation): every accepted compiled `execStep` corresponds to a valid `Step`. -/\n\
         theorem execStep_sound :\n\
         \x20   ∀ (cm cm' : ConcreteMachine) (inp : ExecInput) (m : Machine),\n\
         \x20     Refines cm m →\n\
         \x20     execStep cm inp = StepResult.Ok cm' →\n\
         \x20     wfMachine cm' ∧ Step m (absMachine cm') := by\n\
         \x20 intro cm cm' inp m href hex\n\
         \x20 cases inp with"
    );
    if inputs.is_empty() {
        let _ = writeln!(out, "  | noop => simp [execStep] at hex");
    } else {
        for inp in inputs {
            let c = &ctors[inp.ctor_idx];
            let pnames: Vec<&str> = inp.input_binders.iter().map(|(n, _)| n.as_str()).collect();
            let pat = if pnames.is_empty() {
                String::new()
            } else {
                format!(" {}", pnames.join(" "))
            };
            let _ = writeln!(
                out,
                "  | {}{pat} => exact sound_{} cm cm' m{pat} href hex",
                inp.input_name, c.name
            );
        }
    }
    let _ = writeln!(out);

    // Theorem 3: Per-constructor completeness lemmas + `execStep_complete` (Forward Simulation)
    for inp in inputs {
        let c = &ctors[inp.ctor_idx];
        let mut sig = String::from("(cm : ConcreteMachine)");
        for (bn, bt) in &c.binders {
            let _ = write!(sig, " ({bn} : {bt})");
        }
        for (pi, p) in c.premises.iter().enumerate() {
            let _ = write!(sig, " (hp_{pi} : {p})");
        }
        let src_fexpr = format_frame_ctor_expr(ir.version, &c.src_frame, &c.src_frame_args);
        let _ = writeln!(
            out,
            "private theorem complete_{} {sig}\n\
             \x20   (href : Refines cm {{ state := {}, frame := {src_fexpr} }}) :\n\
             \x20   ∃ (inp : ExecInput) (cm' : ConcreteMachine),\n\
             \x20     execStep cm inp = StepResult.Ok cm' ∧ Refines cm' {{ state := {}, frame := {} }} := by\n\
             \x20 rcases cm with ⟨__cs, __fr⟩\n\
             \x20 rcases href with ⟨hwf, habs⟩\n\
             \x20 simp only [absMachine, Machine.mk.injEq] at habs\n\
             \x20 rcases habs with ⟨hs_eq, hfr_eq⟩\n\
             \x20 subst hfr_eq\n\
             \x20 subst hs_eq",
            c.name, c.src_state_var, c.next_state_expr, c.next_frame_expr
        );
        let call_args = if inp.input_binders.is_empty() {
            String::new()
        } else {
            format!(
                " {}",
                inp.input_binders
                    .iter()
                    .map(|(n, _)| n.as_str())
                    .collect::<Vec<_>>()
                    .join(" ")
            )
        };
        let next_cs = rewrite_expr_to_concrete(&c.next_state_expr, bitmask_enums);
        let next_fr = rewrite_expr_to_concrete(&c.next_frame_expr, bitmask_enums);
        let _ = writeln!(
            out,
            "  refine ⟨ExecInput.{}{call_args}, {{ state := {next_cs}, frame := {next_fr} }}, ?_, ?_⟩",
            inp.input_name
        );
        if c.premises.is_empty() {
            let _ = writeln!(out, "  · dsimp only [execStep]");
        } else {
            let conds: Vec<String> = c
                .premises
                .iter()
                .map(|p| format!("({})", rewrite_expr_to_concrete(p, bitmask_enums)))
                .collect();
            let guard_expr = conds.join(" ∧ ");
            let _ = writeln!(
                out,
                "  · dsimp only [execStep]\n\
                 \x20   have hcond : ({guard_expr}) := by\n\
                 \x20     first | (simp_all [absState{bm_eq_rewrites}]; done) | (simp_all [absState{bm_eq_rewrites}]; omega) | grind\n\
                 \x20   rw [if_pos hcond]"
            );
        }
        let _ = writeln!(
            out,
            "  · refine ⟨?_, ?_⟩\n\
             \x20   · simp_all [{simp_str}]\n\
             \x20   · simp_all [absMachine, absState{bm_eq_rewrites}]\n"
        );
    }

    let _ = writeln!(
        out,
        "/-- Theorem 3 (Forward Simulation / Strong Bisimulation Completeness): every spec `Step` is realized by `execStep`. -/\n\
         theorem execStep_complete :\n\
         \x20   ∀ (cm : ConcreteMachine) (m m' : Machine),\n\
         \x20     Refines cm m →\n\
         \x20     Step m m' →\n\
         \x20     ∃ (inp : ExecInput) (cm' : ConcreteMachine),\n\
         \x20       execStep cm inp = StepResult.Ok cm' ∧ Refines cm' m' := by\n\
         \x20 intro cm m m' href hstep"
    );
    if ctors.is_empty() {
        let _ = writeln!(out, "  cases hstep with | noop hf => exact False.elim hf\n");
    } else {
        let _ = writeln!(out, "  cases hstep with");
        for c in ctors {
            let mut pat_args: Vec<String> = c.binders.iter().map(|(n, _)| n.clone()).collect();
            for pi in 0..c.premises.len() {
                pat_args.push(format!("hp_{pi}"));
            }
            let pat = if pat_args.is_empty() {
                String::new()
            } else {
                format!(" {}", pat_args.join(" "))
            };
            let _ = writeln!(
                out,
                "  | {}{pat} => exact complete_{} cm{pat} href",
                c.name, c.name
            );
        }
        let _ = writeln!(out);
    }

    // Theorem 4: End-to-End CompCert Safety Transfer Theorem
    let _ = writeln!(
        out,
        "/-- Theorem 4 (End-to-End CompCert Safety Transfer): for EVERY arbitrary input sequence\n\
         \x20   `inputs : List ExecInput` (with arbitrary unbounded Nat/String payloads), running the\n\
         \x20   compiled 64-bit bitmask deterministic runtime `runExec initialConcreteMachine inputs`\n\
         \x20   ALWAYS preserves `wfMachine` AND ALWAYS satisfies `SafetyInv (absMachine cm)`. -/\n\
         theorem compiled_exec_safety :\n\
         \x20   ∀ (inputs : List ExecInput),\n\
         \x20     let cm := runExec initialConcreteMachine inputs\n\
         \x20     wfMachine cm ∧ SafetyInv (absMachine cm) := by\n\
         \x20 have hreach : ∀ (inputs : List ExecInput) (cm : ConcreteMachine),\n\
         \x20     wfMachine cm → Reachable (absMachine cm) →\n\
         \x20     wfMachine (runExec cm inputs) ∧ Reachable (absMachine (runExec cm inputs)) := by\n\
         \x20   intro inputs\n\
         \x20   induction inputs with\n\
         \x20   | nil => intro cm hwf hr; exact ⟨hwf, hr⟩\n\
         \x20   | cons inp rest ih =>\n\
         \x20     intro cm hwf hr\n\
         \x20     dsimp only [runExec]\n\
         \x20     cases hex : execStep cm inp with\n\
         \x20     | Ok cm' =>\n\
         \x20       obtain ⟨hwf', hstep⟩ := execStep_sound cm cm' inp (absMachine cm) ⟨hwf, rfl⟩ hex\n\
         \x20       exact ih cm' hwf' (Reachable.step hr hstep)\n\
         \x20     | Rejected _ =>\n\
         \x20       exact ih cm hwf hr\n\
         \x20 intro inputs\n\
         \x20 obtain ⟨hwf0, habs0⟩ := init_refines\n\
         \x20 have hr0 : Reachable (absMachine initialConcreteMachine) := by rw [habs0]; exact Reachable.init\n\
         \x20 obtain ⟨hwf, hr⟩ := hreach inputs initialConcreteMachine hwf0 hr0\n\
         \x20 exact ⟨hwf, unbounded_safety (absMachine (runExec initialConcreteMachine inputs)) hr⟩\n"
    );
}
