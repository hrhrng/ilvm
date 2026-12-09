//! Real-Source Multi-Language Translation Validation (TV) Lean 4 Emitter.
//!
//! Pure, zero-I/O, zero-external-dependency (`BTreeMap`/`BTreeSet` only),
//! `#![forbid(unsafe_code)]`.
//!
//! Unlike `emit/lean_refinement.rs` (which models an idealized compiled runtime directly from
//! `IrModule`), `emit/lean_tv.rs` builds its entire target transition system (`BitmaskSet_<E>`,
//! `tvInitialState`, `tvCheckInvariants`, `tvExecStep`, `tvRunExec`) **100% from a
//! [`crate::tv::TvExtractedModel`] parsed out of the ACTUAL emitted `.rs`, `.ts`, `.go`, or
//! `.java` source file** by independent parsers (`syn`, `oxc_parser`, `tree-sitter-go`,
//! `tree-sitter-java` in `ilvm-scan::tv_extract`).
//!
//! Proving:
//!   1. `tv_init_refines`         — parsed target `initial()` refines `initialMachine`
//!   2. `tv_invariants_exact`     — parsed target `checkInvariants()` agrees iff with `SafetyInv`
//!   3. `tv_execStep_sound`       — every `Ok` step of the parsed target code simulates `Step`
//!   4. `tv_execStep_complete`    — every `Step` transition is matched by the parsed target code
//!   5. `tv_compiled_exec_safety` — every arbitrary `inputs : List TvInput` preserves `SafetyInv`
//!
//! in the Official Lean 4.36+ kernel (zero Mathlib, zero `sorryAx`, zero `Lean.ofReduceBool`)
//! genuinely moves `emit/rust.rs`, `emit/typescript.rs`, `emit/go.rs`, and `emit/java.rs`
//! **out of the Trusted Computing Base (TCB)**: any bug introduced in the actual emitted target
//! code immediately causes Lean 4 to reject the TV proof!

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::TypeExpr;
use crate::checker::{CheckConfig, MachineState, check_module};
use crate::emit::lean::{
    LeanCtorRecord, build_unbounded_step_ctors, collect_finite_collections, emit_lean_with_hints,
    format_frame_ctor_expr, lean_ident, lean_type, max_u64_const_in_module,
};
use crate::ir::{IrModule, to_pascal_case};
use crate::tv::{
    TvBinOp, TvBitmaskOp, TvBitmaskSetImpl, TvEffectApply, TvExpr, TvExtractedModel, TvLanguage,
    TvOutcomeKind, TvResumeArm, TvStmt,
};

/// Emit a complete standalone Official Lean 4 Translation Validation proof checking that the
/// **actual parsed target source code** (`extracted`) strongly bisimulates the unbounded
/// operational specification `Step` of `ir`.
pub fn emit_lean_translation_validation(
    ir: &IrModule,
    cfg: &CheckConfig,
    extracted: &TvExtractedModel,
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

    let (all_set_enums, map_types) = collect_finite_collections(ir);
    let mut bitmask_enums: BTreeSet<String> = BTreeSet::new();
    // Only Rust compiles `set<Enum>` to 64-bit `u64` bitmasks (`<Enum>Set(u64)`)
    if extracted.language == TvLanguage::Rust {
        for f in &ir.fields {
            if let TypeExpr::Set(inner) = &f.ty
                && let TypeExpr::Named(en) = inner.as_ref()
                && let Some(vars) = ir.enums.get(en)
                && !vars.is_empty()
                && vars.len() <= 64
            {
                bitmask_enums.insert(en.clone());
            }
        }
        // Exclude enums whose Set also appears in CheckpointFrame locals / effect params / structs / maps
        for (_, cp) in &all_cps {
            for (_, lty) in &cp.live_locals {
                remove_nested_sets(lty, &mut bitmask_enums);
            }
        }
        for eff in ir.effects.values() {
            for p in &eff.params {
                remove_nested_sets(&p.ty, &mut bitmask_enums);
            }
            remove_nested_sets(&eff.ret, &mut bitmask_enums);
        }
        for sfields in ir.structs.values() {
            for sf in sfields {
                remove_nested_sets(&sf.ty, &mut bitmask_enums);
            }
        }
        for (_, vty) in &map_types {
            remove_nested_sets(vty, &mut bitmask_enums);
        }
    }

    let _ = writeln!(
        out,
        "\n-- ==========================================================================="
    );
    let _ = writeln!(
        out,
        "-- Real-Source Translation Validation ({} AST -> Lean 4 Strong Bisimulation)",
        extracted.language.pascal_name()
    );
    let _ = writeln!(out, "-- Parsed target artifact: {}", extracted.source_label);
    let _ = writeln!(
        out,
        "-- Zero Mathlib, Zero sorryAx, Zero Lean.ofReduceBool."
    );
    let _ = writeln!(
        out,
        "-- ===========================================================================\n"
    );

    if !bitmask_enums.is_empty() {
        emit_bv64_core_lemmas(&mut out);
        for ename in &bitmask_enums {
            if let Some(variants) = ir.enums.get(ename) {
                let extracted_bm = extracted
                    .bitmask_sets
                    .iter()
                    .find(|b| &b.enum_name == ename);
                emit_tv_bitmask_set(&mut out, ename, variants, extracted_bm);
            }
        }
    }

    // ConcreteState / ConcreteMachine / wf / abs / Refines
    emit_tv_concrete_state(&mut out, ir, extracted, &bitmask_enums);

    // Optional runtime invariant monitor equivalence
    let emit_inv_thm = !ir.invariants.is_empty();
    if emit_inv_thm {
        emit_tv_invariants_check(&mut out, ir, extracted, &bitmask_enums);
    }

    // Collect emitted effect args for each checkpoint directly from `extracted` (NO peeking at IR!)
    let cp_emitted_effects = collect_cp_emitted_effects_from_tv(extracted);
    let effect_apply_map: BTreeMap<String, &TvEffectApply> = extracted
        .effect_applies
        .iter()
        .map(|ea| (ea.effect_name.clone(), ea))
        .collect();

    // Group Step constructors into concrete target logical inputs (`TvInput`)
    let tv_inputs = build_tv_inputs(ir, &ctors);

    // Emit `TvInput`, `StepResult`, `tvExecStep`, `tvRunExec` purely from `extracted`!
    emit_tv_exec_runtime(
        &mut out,
        ir,
        &ctors,
        &tv_inputs,
        extracted,
        &cp_emitted_effects,
        &effect_apply_map,
        &bitmask_enums,
    );

    // Emit all proofs: `tv_init_refines`, `tv_invariants_exact`, `tv_execStep_sound`,
    // `tv_execStep_complete`, `tv_compiled_exec_safety`!
    let mut simp_helpers: Vec<String> = Vec::new();
    for en in &all_set_enums {
        simp_helpers.push(format!("Set_{en}.empty"));
        simp_helpers.push(format!("Set_{en}.insert"));
        simp_helpers.push(format!("Set_{en}.remove"));
        simp_helpers.push(format!("Set_{en}.contains"));
        simp_helpers.push(format!("Set_{en}.len"));
    }
    for (k_enum, v_ty) in &map_types {
        let mn = crate::emit::lean::map_struct_name(k_enum, v_ty);
        simp_helpers.push(format!("{mn}.empty"));
        simp_helpers.push(format!("{mn}.insert"));
        simp_helpers.push(format!("{mn}.remove"));
        simp_helpers.push(format!("{mn}.contains_key"));
        simp_helpers.push(format!("{mn}.len"));
    }

    emit_tv_bisimulation_proofs(
        &mut out,
        ir,
        &ctors,
        &tv_inputs,
        extracted,
        &bitmask_enums,
        &simp_helpers,
        emit_inv_thm,
    );

    let _ = writeln!(out, "end {ns}");
    out
}

fn remove_nested_sets(ty: &TypeExpr, bitmask_enums: &mut BTreeSet<String>) {
    match ty {
        TypeExpr::Set(inner) => {
            if let TypeExpr::Named(en) = inner.as_ref() {
                bitmask_enums.remove(en);
            }
            remove_nested_sets(inner, bitmask_enums);
        }
        TypeExpr::Option(inner) | TypeExpr::Secret(inner) => {
            remove_nested_sets(inner, bitmask_enums);
        }
        TypeExpr::Map(k, v) => {
            remove_nested_sets(k, bitmask_enums);
            remove_nested_sets(v, bitmask_enums);
        }
        _ => {}
    }
}

fn emit_bv64_core_lemmas(out: &mut String) {
    let _ = writeln!(
        out,
        "private theorem tv_bv64_test_bit (b : BitVec 64) (i : Nat) (hi : i < 64) :\n\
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
         private theorem tv_bv64_test_or_bit (b : BitVec 64) (i k : Nat) (hi : i < 64) (hk : k < 64) :\n\
         \x20   ((b ||| ((1#64) <<< k)) &&& ((1#64) <<< i) != 0#64) =\n\
         \x20     (if i = k then true else ((b &&& ((1#64) <<< i)) != 0#64)) := by\n\
         \x20 rw [tv_bv64_test_bit _ i hi, tv_bv64_test_bit _ i hi]\n\
         \x20 simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]\n\
         \x20 by_cases hik : i = k\n\
         \x20 · subst hik; simp [hi]\n\
         \x20 · simp [hik]; intro _ _ _; omega\n\n\
         private theorem tv_bv64_test_andnot_bit (b : BitVec 64) (i k : Nat) (hi : i < 64) (hk : k < 64) :\n\
         \x20   ((b &&& ~~~((1#64) <<< k)) &&& ((1#64) <<< i) != 0#64) =\n\
         \x20     (if i = k then false else ((b &&& ((1#64) <<< i)) != 0#64)) := by\n\
         \x20 rw [tv_bv64_test_bit _ i hi, tv_bv64_test_bit _ i hi]\n\
         \x20 simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]\n\
         \x20 by_cases hik : i = k\n\
         \x20 · subst hik; simp [hi]\n\
         \x20 · simp [hik, hi]; intro _; omega\n\n\
         private theorem tv_bv64_wf_or_bit (b : BitVec 64) (n k : Nat) (hk : k < n)\n\
         \x20   (hwf : ∀ j : Nat, n ≤ j → j < 64 → b.getLsbD j = false) :\n\
         \x20   ∀ j : Nat, n ≤ j → j < 64 → (b ||| ((1#64) <<< k)).getLsbD j = false := by\n\
         \x20 intro j hnj hj64\n\
         \x20 simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, hwf j hnj hj64]\n\
         \x20 simp; intro _ _; omega\n\n\
         private theorem tv_bv64_wf_andnot_bit (b : BitVec 64) (n k : Nat)\n\
         \x20   (hwf : ∀ j : Nat, n ≤ j → j < 64 → b.getLsbD j = false) :\n\
         \x20   ∀ j : Nat, n ≤ j → j < 64 → (b &&& ~~~((1#64) <<< k)).getLsbD j = false := by\n\
         \x20 intro j hnj hj64\n\
         \x20 simp only [BitVec.getLsbD_and, hwf j hnj hj64, Bool.false_and]\n"
    );
}

fn emit_tv_bitmask_set(
    out: &mut String,
    ename: &str,
    variants: &[String],
    extracted_bm: Option<&TvBitmaskSetImpl>,
) {
    let bm = format!("TvBitmaskSet_{ename}");
    let abs_ty = format!("Set_{ename}");
    let k = variants.len();

    let insert_body = match extracted_bm.map(|b| &b.insert_op) {
        Some(TvBitmaskOp::BitOrMask) => format!("⟨s.bits ||| ((1#64) <<< {bm}.tag e)⟩"),
        Some(TvBitmaskOp::BitAndNotMask) => format!("⟨s.bits &&& ~~~((1#64) <<< {bm}.tag e)⟩"),
        Some(TvBitmaskOp::BitXorMask) => format!("⟨s.bits ^^^ ((1#64) <<< {bm}.tag e)⟩"),
        _ => "s".to_string(),
    };
    let remove_body = match extracted_bm.map(|b| &b.remove_op) {
        Some(TvBitmaskOp::BitAndNotMask) => format!("⟨s.bits &&& ~~~((1#64) <<< {bm}.tag e)⟩"),
        Some(TvBitmaskOp::BitOrMask) => format!("⟨s.bits ||| ((1#64) <<< {bm}.tag e)⟩"),
        Some(TvBitmaskOp::BitXorMask) => format!("⟨s.bits ^^^ ((1#64) <<< {bm}.tag e)⟩"),
        _ => "s".to_string(),
    };
    let contains_body = match extracted_bm.map(|b| &b.contains_op) {
        Some(TvBitmaskOp::BitTestMask) => format!("(s.bits &&& ((1#64) <<< {bm}.tag e)) != 0#64"),
        _ => "false".to_string(),
    };
    let len_body = if extracted_bm.is_some_and(|b| b.len_uses_popcnt) {
        variants
            .iter()
            .map(|v| format!("(if s.contains {ename}.{v} then 1 else 0)"))
            .collect::<Vec<_>>()
            .join(" + ")
    } else {
        "0".to_string()
    };

    let _ = writeln!(
        out,
        "/-- Concrete 64-bit bitmask set lifted directly from parsed Rust `impl {ename}Set`. -/\n\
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
        "def {bm}.wf (s : {bm}) : Prop :=\n\
         \x20 ∀ j : Nat, {k} ≤ j → j < 64 → s.bits.getLsbD j = false\n\n\
         def {bm}.empty : {bm} := ⟨0#64⟩\n\n\
         def {bm}.insert (s : {bm}) (e : {ename}) : {bm} :=\n\
         \x20 {insert_body}\n\n\
         def {bm}.remove (s : {bm}) (e : {ename}) : {bm} :=\n\
         \x20 {remove_body}\n\n\
         def {bm}.contains (s : {bm}) (e : {ename}) : Bool :=\n\
         \x20 {contains_body}\n\n\
         def {bm}.len (s : {bm}) : Nat :=\n\
         \x20 {len_body}\n"
    );

    let _ = writeln!(out, "def tvAbs_{abs_ty} (s : {bm}) : {abs_ty} := {{");
    for v in variants {
        let _ = writeln!(out, "  has_{v} := s.contains {ename}.{v}");
    }
    let _ = writeln!(out, "}}\n");

    let _ = writeln!(
        out,
        "private def {bm}.insertIf (cond : Bool) (s : {bm}) (e : {ename}) : {bm} :=\n\
         \x20 if cond then s.insert e else s\n"
    );
    let _ = writeln!(out, "def tvConcretize_{abs_ty} (a : {abs_ty}) : {bm} :=");
    let mut expr = format!("{bm}.empty");
    for v in variants {
        expr = format!("({bm}.insertIf a.has_{v} ({expr}) {ename}.{v})");
    }
    let _ = writeln!(out, "  {expr}\n");

    let qmarks = vec!["?_"; k].join(", ");
    let _ = writeln!(
        out,
        "@[simp] theorem {bm}.wf_empty : {bm}.wf {bm}.empty := by\n\
         \x20 intro j _ _; simp [{bm}.empty]\n\n\
         @[simp] theorem {bm}.wf_insert (s : {bm}) (e : {ename}) (hwf : s.wf) : (s.insert e).wf := by\n\
         \x20 cases e <;> (dsimp only [{bm}.wf, {bm}.insert, {bm}.tag]; exact tv_bv64_wf_or_bit s.bits {k} _ (by omega) hwf)\n\n\
         @[simp] theorem {bm}.wf_remove (s : {bm}) (e : {ename}) (hwf : s.wf) : (s.remove e).wf := by\n\
         \x20 cases e <;> (dsimp only [{bm}.wf, {bm}.remove, {bm}.tag]; exact tv_bv64_wf_andnot_bit s.bits {k} _ hwf)\n\n\
         @[simp] theorem {bm}.abs_empty : tvAbs_{abs_ty} {bm}.empty = {abs_ty}.empty := by\n\
         \x20 simp [tvAbs_{abs_ty}, {bm}.empty, {bm}.contains, {abs_ty}.empty]\n\n\
         @[simp] theorem {bm}.abs_insert (s : {bm}) (e : {ename}) :\n\
         \x20   tvAbs_{abs_ty} (s.insert e) = {abs_ty}.insert (tvAbs_{abs_ty} s) e := by\n\
         \x20 cases e <;> (\n\
         \x20   simp only [tvAbs_{abs_ty}, {bm}.insert, {bm}.contains, {bm}.tag, {abs_ty}.insert, {abs_ty}.mk.injEq]\n\
         \x20   refine ⟨{qmarks}⟩ <;> (rw [tv_bv64_test_or_bit _ _ _ (by omega) (by omega)]; rfl))\n\n\
         @[simp] theorem {bm}.abs_remove (s : {bm}) (e : {ename}) :\n\
         \x20   tvAbs_{abs_ty} (s.remove e) = {abs_ty}.remove (tvAbs_{abs_ty} s) e := by\n\
         \x20 cases e <;> (\n\
         \x20   simp only [tvAbs_{abs_ty}, {bm}.remove, {bm}.contains, {bm}.tag, {abs_ty}.remove, {abs_ty}.mk.injEq]\n\
         \x20   refine ⟨{qmarks}⟩ <;> (rw [tv_bv64_test_andnot_bit _ _ _ (by omega) (by omega)]; rfl))\n\n\
         @[simp] theorem {bm}.abs_contains (s : {bm}) (e : {ename}) :\n\
         \x20   s.contains e = {abs_ty}.contains (tvAbs_{abs_ty} s) e := by\n\
         \x20 cases e <;> rfl\n\n\
         @[simp] theorem {bm}.abs_len (s : {bm}) :\n\
         \x20   s.len = {abs_ty}.len (tvAbs_{abs_ty} s) := rfl\n"
    );

    let _ = writeln!(
        out,
        "private theorem {bm}.wf_insertIf (cond : Bool) (s : {bm}) (e : {ename}) (hwf : s.wf) :\n\
         \x20   ({bm}.insertIf cond s e).wf := by\n\
         \x20 cases cond <;> simp [{bm}.insertIf, {bm}.wf_insert, hwf]\n\n\
         private theorem {bm}.abs_insertIf (cond : Bool) (s : {bm}) (e : {ename}) :\n\
         \x20   tvAbs_{abs_ty} ({bm}.insertIf cond s e) = if cond then {abs_ty}.insert (tvAbs_{abs_ty} s) e else tvAbs_{abs_ty} s := by\n\
         \x20 cases cond <;> simp [{bm}.insertIf, {bm}.abs_insert]\n\n\
         @[simp] theorem {bm}.wf_concretize (a : {abs_ty}) : (tvConcretize_{abs_ty} a).wf := by\n\
         \x20 dsimp only [tvConcretize_{abs_ty}]\n\
         \x20 repeat (first | exact {bm}.wf_empty | apply {bm}.wf_insertIf)\n\n\
         @[simp] theorem {bm}.abs_concretize (a : {abs_ty}) : tvAbs_{abs_ty} (tvConcretize_{abs_ty} a) = a := by\n\
         \x20 rcases a with ⟨{}⟩\n\
         \x20 dsimp only [tvConcretize_{abs_ty}]\n\
         \x20 simp only [{bm}.abs_insertIf, {bm}.abs_empty]\n\
         \x20 {} simp [{abs_ty}.empty, {abs_ty}.insert]\n",
        (0..k).map(|i| format!("b_{i}")).collect::<Vec<_>>().join(", "),
        (0..k).map(|i| format!("cases b_{i} <;>")).collect::<Vec<_>>().join(" ")
    );
}

fn tv_concrete_field_type(ty: &TypeExpr, ir: &IrModule, bitmask_enums: &BTreeSet<String>) -> String {
    if let TypeExpr::Set(inner) = ty
        && let TypeExpr::Named(en) = inner.as_ref()
        && bitmask_enums.contains(en)
    {
        return format!("TvBitmaskSet_{en}");
    }
    lean_type(ty, ir)
}

fn emit_tv_concrete_state(
    out: &mut String,
    ir: &IrModule,
    extracted: &TvExtractedModel,
    bitmask_enums: &BTreeSet<String>,
) {
    let state_ty = &ir.state_name;
    let _ = writeln!(out, "structure TvConcreteState where");
    for f in &ir.fields {
        let _ = writeln!(
            out,
            "  {} : {}",
            lean_ident(&f.name),
            tv_concrete_field_type(&f.ty, ir, bitmask_enums)
        );
    }
    let _ = writeln!(out, "  deriving DecidableEq, Repr\n");

    let _ = writeln!(out, "structure TvConcreteMachine where");
    let _ = writeln!(out, "  state : TvConcreteState");
    let _ = writeln!(out, "  frame : CheckpointFrame");
    let _ = writeln!(out, "  deriving DecidableEq, Repr\n");

    let wf_terms: Vec<String> = ir
        .fields
        .iter()
        .filter_map(|f| {
            if let TypeExpr::Set(inner) = &f.ty
                && let TypeExpr::Named(en) = inner.as_ref()
                && bitmask_enums.contains(en)
            {
                Some(format!("(cs.{}.wf)", lean_ident(&f.name)))
            } else {
                None
            }
        })
        .collect();
    let wf_body = if wf_terms.is_empty() {
        "True".to_string()
    } else {
        wf_terms.join(" ∧ ")
    };
    let _ = writeln!(out, "@[simp] def tvWfState (cs : TvConcreteState) : Prop :=\n  {wf_body}\n");
    let quorum_cps: Vec<_> = ir
        .all_checkpoints()
        .into_iter()
        .filter_map(|(_, cp)| cp.quorum.as_ref().map(|q| (cp, q)))
        .collect();
    if quorum_cps.is_empty() {
        let _ = writeln!(
            out,
            "@[simp] def tvWfFrame (_fr : CheckpointFrame) : Prop := True\n"
        );
    } else {
        let _ = writeln!(out, "@[simp] def tvWfFrame : CheckpointFrame → Prop");
        for (cp, qspec) in &quorum_cps {
            let mut pats = vec![format!("CheckpointFrame.v{}_{}", ir.version, cp.label)];
            for _ in &cp.live_locals {
                pats.push("_".to_string());
            }
            for j in 0..qspec.branches.len() {
                pats.push(format!("q_{j}"));
            }
            let ok_sum = (0..qspec.branches.len())
                .map(|j| format!("(if q_{j} == QStatus.Ok then 1 else 0)"))
                .collect::<Vec<_>>()
                .join(" + ");
            let pend_sum = (0..qspec.branches.len())
                .map(|j| format!("(if q_{j} == QStatus.Pending then 1 else 0)"))
                .collect::<Vec<_>>()
                .join(" + ");
            let k_spec = qspec.required;
            let _ = writeln!(
                out,
                "  | {} => (({ok_sum}) < {k_spec}) ∧ (({ok_sum}) + ({pend_sum}) ≥ {k_spec})",
                pats.join(" ")
            );
        }
        let _ = writeln!(out, "  | _ => True\n");
    }
    let _ = writeln!(
        out,
        "@[simp] def tvWfMachine (cm : TvConcreteMachine) : Prop :=\n  tvWfState cm.state ∧ tvWfFrame cm.frame\n"
    );

    let _ = writeln!(out, "@[simp] def tvAbsState (cs : TvConcreteState) : {state_ty} := {{");
    for f in &ir.fields {
        let fnm = lean_ident(&f.name);
        if let TypeExpr::Set(inner) = &f.ty
            && let TypeExpr::Named(en) = inner.as_ref()
            && bitmask_enums.contains(en)
        {
            let _ = writeln!(out, "  {fnm} := tvAbs_Set_{en} cs.{fnm}");
        } else {
            let _ = writeln!(out, "  {fnm} := cs.{fnm}");
        }
    }
    let _ = writeln!(out, "}}\n");

    let _ = writeln!(
        out,
        "@[simp] def tvAbsMachine (cm : TvConcreteMachine) : Machine :=\n\
         \x20 {{ state := tvAbsState cm.state, frame := cm.frame }}\n\n\
         @[simp] def tvConcretizeState (s : {state_ty}) : TvConcreteState := {{"
    );
    for f in &ir.fields {
        let fnm = lean_ident(&f.name);
        if let TypeExpr::Set(inner) = &f.ty
            && let TypeExpr::Named(en) = inner.as_ref()
            && bitmask_enums.contains(en)
        {
            let _ = writeln!(out, "  {fnm} := tvConcretize_Set_{en} s.{fnm}");
        } else {
            let _ = writeln!(out, "  {fnm} := s.{fnm}");
        }
    }
    let _ = writeln!(out, "}}\n");

    let _ = writeln!(
        out,
        "@[simp] def tvConcretizeMachine (m : Machine) : TvConcreteMachine :=\n\
         \x20 {{ state := tvConcretizeState m.state, frame := m.frame }}\n\n\
         @[simp] def TvRefines (cm : TvConcreteMachine) (m : Machine) : Prop :=\n\
         \x20 tvWfMachine cm ∧ tvAbsMachine cm = m\n"
    );

    // Emit `tvInitialState` 100% from `extracted.initial_fields`!
    // If ANY field is missing or unrecognized in the parsed target code, emit a sentinel mismatch
    // via an opaque unprovable value (so `tv_init_refines` fails cleanly in Lean 4!).
    let empty_env = TvRenderEnv::empty(ir, bitmask_enums);
    let mut missing_init = false;
    let _ = writeln!(
        out,
        "/-- Initial state lifted 100% from parsed target `initial()` / `initialState()` / `InitialState()`. -/\n\
         def tvInitialState : Option TvConcreteState :="
    );
    let mut field_inits: Vec<(String, String)> = Vec::new();
    for f in &ir.fields {
        if let Some(ex) = extracted.initial_fields.get(&f.name) {
            if let Some(rendered) = render_tv_val_expr(ex, Some(&f.ty), &empty_env) {
                field_inits.push((lean_ident(&f.name), rendered));
            } else {
                missing_init = true;
                break;
            }
        } else {
            missing_init = true;
            break;
        }
    }
    if missing_init {
        let _ = writeln!(out, "  none\n");
    } else {
        let _ = writeln!(out, "  some {{");
        for (fnm, expr) in &field_inits {
            let _ = writeln!(out, "    {fnm} := {expr}");
        }
        let _ = writeln!(out, "  }}\n");
    }

    let _ = writeln!(
        out,
        "def tvInitialMachine : Option TvConcreteMachine :=\n\
         \x20 tvInitialState.map (fun s => {{ state := s, frame := CheckpointFrame.Idle }})\n"
    );
}

fn emit_tv_invariants_check(
    out: &mut String,
    ir: &IrModule,
    extracted: &TvExtractedModel,
    bitmask_enums: &BTreeSet<String>,
) {
    let env = TvRenderEnv::for_concrete_state(ir, "__cs", bitmask_enums);
    let _ = writeln!(
        out,
        "/-- Runtime invariant monitor lifted 100% from parsed target `checkInvariants`. -/\n\
         @[simp] def tvCheckInvariants (__cs : TvConcreteState) : Bool :="
    );
    let mut terms = Vec::new();
    let mut ok = !extracted.invariants.is_empty();
    for inv in &extracted.invariants {
        if let Some(r) = render_tv_val_expr(&inv.expr, Some(&TypeExpr::Bool), &env) {
            terms.push(format!("({r})"));
        } else {
            ok = false;
            break;
        }
    }
    if !ok || terms.is_empty() {
        let _ = writeln!(out, "  false\n");
    } else {
        let _ = writeln!(out, "  {}\n", terms.join(" && "));
    }
}

// ---------------------------------------------------------------------------
// Symbolic Evaluation of Extracted Target Statements
// ---------------------------------------------------------------------------

struct TvRenderEnv<'a> {
    ir: &'a IrModule,
    bitmask_enums: &'a BTreeSet<String>,
    field_exprs: BTreeMap<String, String>,
    local_exprs: BTreeMap<String, String>,
    local_types: BTreeMap<String, TypeExpr>,
}

impl<'a> TvRenderEnv<'a> {
    fn empty(ir: &'a IrModule, bitmask_enums: &'a BTreeSet<String>) -> Self {
        Self {
            ir,
            bitmask_enums,
            field_exprs: BTreeMap::new(),
            local_exprs: BTreeMap::new(),
            local_types: BTreeMap::new(),
        }
    }

    fn for_concrete_state(
        ir: &'a IrModule,
        state_var: &str,
        bitmask_enums: &'a BTreeSet<String>,
    ) -> Self {
        let mut field_exprs = BTreeMap::new();
        for f in &ir.fields {
            field_exprs.insert(f.name.clone(), format!("{state_var}.{}", lean_ident(&f.name)));
        }
        Self {
            ir,
            bitmask_enums,
            field_exprs,
            local_exprs: BTreeMap::new(),
            local_types: BTreeMap::new(),
        }
    }

    fn clone_env(&self) -> Self {
        Self {
            ir: self.ir,
            bitmask_enums: self.bitmask_enums,
            field_exprs: self.field_exprs.clone(),
            local_exprs: self.local_exprs.clone(),
            local_types: self.local_types.clone(),
        }
    }

    fn field_type(&self, field: &str) -> Option<&TypeExpr> {
        self.ir.fields.iter().find(|f| f.name == field).map(|f| &f.ty)
    }

    fn is_bitmask_enum(&self, ename: &str) -> bool {
        self.bitmask_enums.contains(ename)
    }

    fn set_prefix(&self, ename: &str) -> String {
        if self.is_bitmask_enum(ename) {
            format!("TvBitmaskSet_{ename}")
        } else {
            format!("Set_{ename}")
        }
    }

    fn infer_expr_type(&self, e: &TvExpr) -> Option<TypeExpr> {
        match e {
            TvExpr::BoolLit(_) | TvExpr::Not(_) | TvExpr::SetContains { .. }
            | TvExpr::MapContainsKey { .. } | TvExpr::OptionIsSome(_) | TvExpr::OptionIsNone(_) => {
                Some(TypeExpr::Bool)
            }
            TvExpr::IntLit(_) | TvExpr::SetLen(_) => Some(TypeExpr::U64),
            TvExpr::StrLit(_) => Some(TypeExpr::String),
            TvExpr::EnumLit { enum_name, .. } => Some(TypeExpr::Named(enum_name.clone())),
            TvExpr::StructLit { struct_name, .. } => Some(TypeExpr::Named(struct_name.clone())),
            TvExpr::SetEmpty { enum_name } | TvExpr::SetLit { enum_name, .. } => {
                Some(TypeExpr::Set(Box::new(TypeExpr::Named(enum_name.clone()))))
            }
            TvExpr::StateField(f) => self.field_type(f).cloned(),
            TvExpr::LocalVar(v) => self.local_types.get(v).cloned(),
            TvExpr::SomeExpr(inner) => self
                .infer_expr_type(inner)
                .map(|t| TypeExpr::Option(Box::new(t))),
            TvExpr::SecretWrap(inner) => self
                .infer_expr_type(inner)
                .map(|t| TypeExpr::Secret(Box::new(t))),
            TvExpr::BinOp { op, .. } => match op {
                TvBinOp::Add | TvBinOp::Sub => Some(TypeExpr::U64),
                _ => Some(TypeExpr::Bool),
            },
            TvExpr::MapGet { target, .. } => match self.infer_expr_type(target) {
                Some(TypeExpr::Map(_, v)) => Some(TypeExpr::Option(v)),
                _ => None,
            },
            TvExpr::FieldAccess { base, field } => {
                if let Some(TypeExpr::Named(sn)) = self.infer_expr_type(base)
                    && let Some(sfields) = self.ir.structs.get(&sn)
                    && let Some(sf) = sfields.iter().find(|p| p.name == *field)
                {
                    return Some(sf.ty.clone());
                }
                None
            }
            TvExpr::FnCall { name, .. } => self.ir.functions.get(name).map(|f| f.ret.clone()),
            TvExpr::Quantifier { .. } => Some(TypeExpr::Bool),
            _ => None,
        }
    }
}

fn render_tv_val_expr(
    e: &TvExpr,
    expected: Option<&TypeExpr>,
    env: &TvRenderEnv<'_>,
) -> Option<String> {
    // Coerce non-Option target expr into `some (...)` when target language uses nullable T | null
    if let Some(TypeExpr::Option(inner)) = expected {
        match e {
            TvExpr::NoneLit => return Some("none".to_string()),
            TvExpr::SomeExpr(x) => {
                let r = render_tv_val_expr(x, Some(inner), env)?;
                return Some(format!("(some {r})"));
            }
            _ => {
                if !matches!(env.infer_expr_type(e), Some(TypeExpr::Option(_))) {
                    let r = render_tv_val_expr(e, Some(inner), env)?;
                    return Some(format!("(some {r})"));
                }
            }
        }
    }
    if let Some(TypeExpr::Secret(inner)) = expected {
        return match e {
            TvExpr::SecretWrap(x) => render_tv_val_expr(x, Some(inner), env),
            other => render_tv_val_expr(other, Some(inner), env),
        };
    }

    match e {
        TvExpr::Unrecognized(_) => None,
        TvExpr::BoolLit(b) => Some(if *b { "true" } else { "false" }.to_string()),
        TvExpr::IntLit(n) => Some(format!("{n}")),
        TvExpr::StrLit(s) => {
            if let Some(TypeExpr::Named(en)) = expected
                && let Some(vars) = env.ir.enums.get(en)
                && vars.iter().any(|v| v == s)
            {
                return Some(format!("{en}.{s}"));
            }
            Some(format!("{s:?}"))
        }
        TvExpr::EnumLit { enum_name, variant } => Some(format!("{enum_name}.{variant}")),
        TvExpr::NoneLit => Some("none".to_string()),
        TvExpr::SomeExpr(x) => {
            let inner_hint = match expected {
                Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            Some(format!("(some {})", render_tv_val_expr(x, inner_hint, env)?))
        }
        TvExpr::OpaqueLit(s) => Some(format!("{s:?}")),
        TvExpr::SetEmpty { enum_name } => {
            let en = if !enum_name.is_empty() {
                enum_name.as_str()
            } else if let Some(TypeExpr::Set(inner)) = expected
                && let TypeExpr::Named(n) = inner.as_ref()
            {
                n.as_str()
            } else {
                return None;
            };
            Some(format!("{}.empty", env.set_prefix(en)))
        }
        TvExpr::SetLit { enum_name, elems } => {
            let en = if !enum_name.is_empty() {
                enum_name.as_str()
            } else if let Some(TypeExpr::Set(inner)) = expected
                && let TypeExpr::Named(n) = inner.as_ref()
            {
                n.as_str()
            } else {
                return None;
            };
            let pref = env.set_prefix(en);
            let mut acc = format!("{pref}.empty");
            let elem_ty = TypeExpr::Named(en.to_string());
            for el in elems {
                let re = render_tv_val_expr(el, Some(&elem_ty), env)?;
                acc = format!("({pref}.insert {acc} {re})");
            }
            Some(acc)
        }
        TvExpr::MapEmpty => {
            if let Some(TypeExpr::Map(k, v)) = expected
                && let TypeExpr::Named(kn) = k.as_ref()
            {
                let mn = crate::emit::lean::map_struct_name(kn, v);
                return Some(format!("{mn}.empty"));
            }
            None
        }
        TvExpr::StateField(f) => env.field_exprs.get(f).cloned(),
        TvExpr::LocalVar(v) => {
            if let Some(ex) = env.local_exprs.get(v) {
                Some(ex.clone())
            } else {
                Some(lean_ident(v))
            }
        }
        TvExpr::SecretWrap(x) => render_tv_val_expr(x, None, env),
        TvExpr::Not(x) => Some(format!("(!({}))", render_tv_val_expr(x, Some(&TypeExpr::Bool), env)?)),
        TvExpr::BinOp { op, lhs, rhs } => {
            let l_ty = env.infer_expr_type(lhs);
            let r_ty = env.infer_expr_type(rhs);
            let op_hint_l = match op {
                TvBinOp::And | TvBinOp::Or => Some(TypeExpr::Bool),
                TvBinOp::Add | TvBinOp::Sub | TvBinOp::Lt | TvBinOp::Le | TvBinOp::Gt | TvBinOp::Ge => {
                    Some(TypeExpr::U64)
                }
                TvBinOp::Eq | TvBinOp::Ne => r_ty.clone(),
            };
            let op_hint_r = match op {
                TvBinOp::And | TvBinOp::Or => Some(TypeExpr::Bool),
                TvBinOp::Add | TvBinOp::Sub | TvBinOp::Lt | TvBinOp::Le | TvBinOp::Gt | TvBinOp::Ge => {
                    Some(TypeExpr::U64)
                }
                TvBinOp::Eq | TvBinOp::Ne => l_ty.clone(),
            };
            // Handle Option null-check idiom (`x != none` -> `x.isSome`, `x == none` -> `x.isNone`)
            // or direct `decide (x = y)`!
            let rl = render_tv_val_expr(lhs, op_hint_l.as_ref(), env)?;
            let rr = render_tv_val_expr(rhs, op_hint_r.as_ref(), env)?;
            match op {
                TvBinOp::Eq => Some(format!("(decide ({rl} = {rr}))")),
                TvBinOp::Ne => Some(format!("(decide ({rl} ≠ {rr}))")),
                TvBinOp::Lt => Some(format!("(decide ({rl} < {rr}))")),
                TvBinOp::Le => Some(format!("(decide ({rl} ≤ {rr}))")),
                TvBinOp::Gt => Some(format!("(decide ({rl} > {rr}))")),
                TvBinOp::Ge => Some(format!("(decide ({rl} ≥ {rr}))")),
                TvBinOp::And => Some(format!("({rl} && {rr})")),
                TvBinOp::Or => Some(format!("({rl} || {rr})")),
                TvBinOp::Add => Some(format!("({rl} + {rr})")),
                TvBinOp::Sub => Some(format!("({rl} - {rr})")),
            }
        }
        TvExpr::SetContains { target, elem } => {
            let (en, ety) = match env.infer_expr_type(target) {
                Some(TypeExpr::Set(inner)) => match inner.as_ref() {
                    TypeExpr::Named(n) => (n.clone(), Some(inner.as_ref().clone())),
                    _ => return None,
                },
                _ => return None,
            };
            let rt = render_tv_val_expr(target, None, env)?;
            let re = render_tv_val_expr(elem, ety.as_ref(), env)?;
            Some(format!("({}.contains {rt} {re})", env.set_prefix(&en)))
        }
        TvExpr::SetLen(target) => match env.infer_expr_type(target) {
            Some(TypeExpr::Set(inner)) => match inner.as_ref() {
                TypeExpr::Named(en) => {
                    let rt = render_tv_val_expr(target, None, env)?;
                    Some(format!("({}.len {rt})", env.set_prefix(en)))
                }
                _ => None,
            },
            Some(TypeExpr::Map(k, v)) => match k.as_ref() {
                TypeExpr::Named(kn) => {
                    let mn = crate::emit::lean::map_struct_name(kn, &v);
                    let rt = render_tv_val_expr(target, None, env)?;
                    Some(format!("({mn}.len {rt})"))
                }
                _ => None,
            },
            _ => None,
        },
        TvExpr::SetInsert { target, elem } => {
            let (en, ety) = match env.infer_expr_type(target) {
                Some(TypeExpr::Set(inner)) => match inner.as_ref() {
                    TypeExpr::Named(n) => (n.clone(), Some(inner.as_ref().clone())),
                    _ => return None,
                },
                _ => return None,
            };
            let rt = render_tv_val_expr(target, None, env)?;
            let re = render_tv_val_expr(elem, ety.as_ref(), env)?;
            Some(format!("({}.insert {rt} {re})", env.set_prefix(&en)))
        }
        TvExpr::SetRemove { target, elem } => {
            let (en, ety) = match env.infer_expr_type(target) {
                Some(TypeExpr::Set(inner)) => match inner.as_ref() {
                    TypeExpr::Named(n) => (n.clone(), Some(inner.as_ref().clone())),
                    _ => return None,
                },
                _ => return None,
            };
            let rt = render_tv_val_expr(target, None, env)?;
            let re = render_tv_val_expr(elem, ety.as_ref(), env)?;
            Some(format!("({}.remove {rt} {re})", env.set_prefix(&en)))
        }
        TvExpr::MapInsert { target, key, val } => {
            let (kn, vty) = match env.infer_expr_type(target) {
                Some(TypeExpr::Map(k, v)) => match k.as_ref() {
                    TypeExpr::Named(n) => (n.clone(), (*v).clone()),
                    _ => return None,
                },
                _ => return None,
            };
            let mn = crate::emit::lean::map_struct_name(&kn, &vty);
            let rt = render_tv_val_expr(target, None, env)?;
            let rk = render_tv_val_expr(key, Some(&TypeExpr::Named(kn)), env)?;
            let rv = render_tv_val_expr(val, Some(&vty), env)?;
            Some(format!("({mn}.insert {rt} {rk} {rv})"))
        }
        TvExpr::MapContainsKey { target, key } => {
            let (kn, vty) = match env.infer_expr_type(target) {
                Some(TypeExpr::Map(k, v)) => match k.as_ref() {
                    TypeExpr::Named(n) => (n.clone(), (*v).clone()),
                    _ => return None,
                },
                _ => return None,
            };
            let mn = crate::emit::lean::map_struct_name(&kn, &vty);
            let rt = render_tv_val_expr(target, None, env)?;
            let rk = render_tv_val_expr(key, Some(&TypeExpr::Named(kn)), env)?;
            Some(format!("({mn}.contains_key {rt} {rk})"))
        }
        TvExpr::MapGet { target, key } => {
            let (kn, vty) = match env.infer_expr_type(target) {
                Some(TypeExpr::Map(k, v)) => match k.as_ref() {
                    TypeExpr::Named(n) => (n.clone(), (*v).clone()),
                    _ => return None,
                },
                _ => return None,
            };
            let mn = crate::emit::lean::map_struct_name(&kn, &vty);
            let rt = render_tv_val_expr(target, None, env)?;
            let rk = render_tv_val_expr(key, Some(&TypeExpr::Named(kn)), env)?;
            Some(format!("({mn}.get {rt} {rk})"))
        }
        TvExpr::OptionIsSome(x) => {
            let rx = render_tv_val_expr(x, None, env)?;
            Some(format!("(Option.isSome {rx})"))
        }
        TvExpr::OptionIsNone(x) => {
            let rx = render_tv_val_expr(x, None, env)?;
            Some(format!("(Option.isNone {rx})"))
        }
        TvExpr::StructLit {
            struct_name,
            fields,
        } => {
            let sfields = env.ir.structs.get(struct_name)?;
            let mut rendered = Vec::new();
            for sf in sfields {
                let (_, ex) = fields.iter().find(|(fnm, _)| fnm == &sf.name)?;
                let rv = render_tv_val_expr(ex, Some(&sf.ty), env)?;
                rendered.push(format!("{} := {rv}", lean_ident(&sf.name)));
            }
            Some(format!("({{ {} }} : {struct_name})", rendered.join(", ")))
        }
        TvExpr::FieldAccess { base, field } => {
            let rb = render_tv_val_expr(base, None, env)?;
            Some(format!("({rb}.{})", lean_ident(field)))
        }
        TvExpr::FnCall { name, args } => {
            let fdecl = env.ir.functions.get(name)?;
            let mut rargs = Vec::new();
            for (a, p) in args.iter().zip(fdecl.params.iter()) {
                rargs.push(format!("({})", render_tv_val_expr(a, Some(&p.ty), env)?));
            }
            Some(format!("({} {})", lean_ident(name), rargs.join(" ")))
        }
        TvExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let rc = render_tv_prop_expr(cond, env)?;
            let rt = render_tv_val_expr(then_expr, expected, env)?;
            let re = render_tv_val_expr(else_expr, expected, env)?;
            Some(format!("(if ({rc}) then {rt} else {re})"))
        }
        TvExpr::EnumAll(_) => None,
        TvExpr::Quantifier {
            is_forall,
            var,
            domain,
            body,
        } => {
            enum QDom {
                Enum(String),
                Set(String, String),
                Map(String, String, String),
            }
            let dom = match domain.as_ref() {
                TvExpr::EnumAll(en) => QDom::Enum(en.clone()),
                other => match env.infer_expr_type(other) {
                    Some(TypeExpr::Set(inner)) => match inner.as_ref() {
                        TypeExpr::Named(en) => {
                            let rt = render_tv_val_expr(other, None, env)?;
                            QDom::Set(en.clone(), rt)
                        }
                        _ => return None,
                    },
                    Some(TypeExpr::Map(k, v)) => match k.as_ref() {
                        TypeExpr::Named(kn) => {
                            let mn = crate::emit::lean::map_struct_name(kn, &v);
                            let rt = render_tv_val_expr(other, None, env)?;
                            QDom::Map(kn.clone(), mn, rt)
                        }
                        _ => return None,
                    },
                    _ => return None,
                },
            };
            let ename = match &dom {
                QDom::Enum(e) | QDom::Set(e, _) | QDom::Map(e, _, _) => e.as_str(),
            };
            let variants = env.ir.enums.get(ename)?;
            let mut terms = Vec::new();
            for v in variants {
                let mut qenv = env.clone_env();
                let lit = format!("{ename}.{v}");
                qenv.local_exprs.insert(var.clone(), lit.clone());
                qenv.local_types
                    .insert(var.clone(), TypeExpr::Named(ename.to_string()));
                let rb = render_tv_val_expr(body, Some(&TypeExpr::Bool), &qenv)?;
                let item = match &dom {
                    QDom::Enum(_) => rb,
                    QDom::Set(en, rt) => {
                        let mem = format!("({}.contains {rt} {lit})", env.set_prefix(en));
                        if *is_forall {
                            format!("((!({mem})) || ({rb}))")
                        } else {
                            format!("(({mem}) && ({rb}))")
                        }
                    }
                    QDom::Map(_, mn, rt) => {
                        let mem = format!("({mn}.contains_key {rt} {lit})");
                        if *is_forall {
                            format!("((!({mem})) || ({rb}))")
                        } else {
                            format!("(({mem}) && ({rb}))")
                        }
                    }
                };
                terms.push(item);
            }
            if terms.is_empty() {
                Some(if *is_forall { "true" } else { "false" }.to_string())
            } else {
                let op = if *is_forall { " && " } else { " || " };
                Some(format!("({})", terms.join(op)))
            }
        }
    }
}

fn render_tv_prop_expr(e: &TvExpr, env: &TvRenderEnv<'_>) -> Option<String> {
    match e {
        TvExpr::BoolLit(true) => Some("True".to_string()),
        TvExpr::BoolLit(false) => Some("False".to_string()),
        TvExpr::Not(x) => Some(format!("(¬ ({}))", render_tv_prop_expr(x, env)?)),
        TvExpr::BinOp { op, lhs, rhs } => match op {
            TvBinOp::And => Some(format!(
                "(({}) ∧ ({}))",
                render_tv_prop_expr(lhs, env)?,
                render_tv_prop_expr(rhs, env)?
            )),
            TvBinOp::Or => Some(format!(
                "(({}) ∨ ({}))",
                render_tv_prop_expr(lhs, env)?,
                render_tv_prop_expr(rhs, env)?
            )),
            TvBinOp::Eq | TvBinOp::Ne | TvBinOp::Lt | TvBinOp::Le | TvBinOp::Gt | TvBinOp::Ge => {
                let l_ty = env.infer_expr_type(lhs);
                let r_ty = env.infer_expr_type(rhs);
                let rl = render_tv_val_expr(lhs, r_ty.as_ref(), env)?;
                let rr = render_tv_val_expr(rhs, l_ty.as_ref(), env)?;
                let sym = match op {
                    TvBinOp::Eq => "=",
                    TvBinOp::Ne => "≠",
                    TvBinOp::Lt => "<",
                    TvBinOp::Le => "≤",
                    TvBinOp::Gt => ">",
                    TvBinOp::Ge => "≥",
                    _ => unreachable!(),
                };
                Some(format!("({rl} {sym} {rr})"))
            }
            _ => Some(format!("(({}) = true)", render_tv_val_expr(e, Some(&TypeExpr::Bool), env)?)),
        },
        _ => Some(format!(
            "(({}) = true)",
            render_tv_val_expr(e, Some(&TypeExpr::Bool), env)?
        )),
    }
}

type TvEmittedEffect = (String, Vec<(String, TvExpr)>);
type TvCpEmittedEffectsMap = BTreeMap<String, Vec<TvEmittedEffect>>;

/// Collect emitted `(effect_name, args)` before `SetFrame` directly from `extracted` AST!
fn collect_cp_emitted_effects_from_tv(extracted: &TvExtractedModel) -> TvCpEmittedEffectsMap {
    fn scan_stmts(stmts: &[TvStmt], out: &mut TvCpEmittedEffectsMap) {
        let mut pending: Vec<TvEmittedEffect> = Vec::new();
        for s in stmts {
            match s {
                TvStmt::EmitEffect { effect_name, args } => {
                    pending.push((effect_name.clone(), args.clone()));
                }
                TvStmt::SetFrame { frame: Some(fc) } => {
                    if !pending.is_empty() {
                        out.entry(fc.checkpoint_label.clone())
                            .or_insert_with(|| pending.clone());
                        pending.clear();
                    }
                }
                TvStmt::If {
                    then_stmts,
                    else_stmts,
                    ..
                } => {
                    scan_stmts(then_stmts, out);
                    scan_stmts(else_stmts, out);
                }
                _ => {}
            }
        }
    }

    let mut out = BTreeMap::new();
    for fa in &extracted.flow_arms {
        scan_stmts(&fa.stmts, &mut out);
    }
    for ra in &extracted.resume_arms {
        scan_stmts(&ra.stmts, &mut out);
    }
    for ia in &extracted.interrupt_arms {
        scan_stmts(&ia.stmts, &mut out);
    }
    for qa in &extracted.quorum_arms {
        scan_stmts(&qa.on_met_stmts, &mut out);
        scan_stmts(&qa.on_amb_stmts, &mut out);
        scan_stmts(&qa.on_fail_stmts, &mut out);
    }
    out
}

/// A symbolically evaluated Lean expression tree resulting from executing a list of `TvStmt`s!
#[derive(Clone)]
enum TvEvalTree {
    /// Rejects transition (fail-closed)
    Rejected(String),
    /// Succeeds with concrete `(state_expr, frame_expr)`
    Ok {
        state_expr: String,
        frame_expr: String,
    },
    /// Branches on a Prop condition lifted directly from `TvStmt::If`
    Branch {
        cond_prop: String,
        then_branch: Box<TvEvalTree>,
        else_branch: Box<TvEvalTree>,
    },
}

impl TvEvalTree {
    fn render(&self) -> String {
        match self {
            Self::Rejected(msg) => format!("TvStepResult.Rejected {msg:?}"),
            Self::Ok {
                state_expr,
                frame_expr,
            } => format!("TvStepResult.Ok {{ state := {state_expr}, frame := {frame_expr} }}"),
            Self::Branch {
                cond_prop,
                then_branch,
                else_branch,
            } => format!(
                "(if ({cond_prop}) then {} else {})",
                then_branch.render(),
                else_branch.render()
            ),
        }
    }
}

fn eval_tv_stmts(
    stmts: &[TvStmt],
    env: &mut TvRenderEnv<'_>,
    cur_frame: &mut String,
    emitted_effects: &mut Vec<(String, Vec<(String, TvExpr)>)>,
) -> TvEvalTree {
    for (idx, s) in stmts.iter().enumerate() {
        match s {
            TvStmt::Let { name, expr } => {
                let ty = env.infer_expr_type(expr);
                let Some(val) = render_tv_val_expr(expr, ty.as_ref(), env) else {
                    return TvEvalTree::Rejected("tv_unrecognized_let".to_string());
                };
                if let Some(t) = ty {
                    env.local_types.insert(name.clone(), t);
                }
                env.local_exprs.insert(name.clone(), val);
            }
            TvStmt::AssignField { field, expr } => {
                let fty = env.field_type(field).cloned();
                let Some(val) = render_tv_val_expr(expr, fty.as_ref(), env) else {
                    return TvEvalTree::Rejected(format!("tv_unrecognized_assign_{field}"));
                };
                env.field_exprs.insert(field.clone(), val);
            }
            TvStmt::SetInsert { field, elem } => {
                let (en, ety) = match env.field_type(field) {
                    Some(TypeExpr::Set(inner)) => match inner.as_ref() {
                        TypeExpr::Named(n) => (n.clone(), Some(inner.as_ref().clone())),
                        _ => return TvEvalTree::Rejected("tv_bad_set_insert".to_string()),
                    },
                    _ => return TvEvalTree::Rejected("tv_bad_set_insert".to_string()),
                };
                let Some(cur) = env.field_exprs.get(field).cloned() else {
                    return TvEvalTree::Rejected("tv_missing_set_field".to_string());
                };
                let Some(re) = render_tv_val_expr(elem, ety.as_ref(), env) else {
                    return TvEvalTree::Rejected("tv_unrecognized_set_elem".to_string());
                };
                env.field_exprs
                    .insert(field.clone(), format!("({}.insert {cur} {re})", env.set_prefix(&en)));
            }
            TvStmt::SetRemove { field, elem } => {
                let (en, ety) = match env.field_type(field) {
                    Some(TypeExpr::Set(inner)) => match inner.as_ref() {
                        TypeExpr::Named(n) => (n.clone(), Some(inner.as_ref().clone())),
                        _ => return TvEvalTree::Rejected("tv_bad_set_remove".to_string()),
                    },
                    _ => return TvEvalTree::Rejected("tv_bad_set_remove".to_string()),
                };
                let Some(cur) = env.field_exprs.get(field).cloned() else {
                    return TvEvalTree::Rejected("tv_missing_set_field".to_string());
                };
                let Some(re) = render_tv_val_expr(elem, ety.as_ref(), env) else {
                    return TvEvalTree::Rejected("tv_unrecognized_set_elem".to_string());
                };
                env.field_exprs
                    .insert(field.clone(), format!("({}.remove {cur} {re})", env.set_prefix(&en)));
            }
            TvStmt::MapInsert { field, key, val } => {
                let (kn, vty) = match env.field_type(field) {
                    Some(TypeExpr::Map(k, v)) => match k.as_ref() {
                        TypeExpr::Named(n) => (n.clone(), (*v).clone()),
                        _ => return TvEvalTree::Rejected("tv_bad_map_insert".to_string()),
                    },
                    _ => return TvEvalTree::Rejected("tv_bad_map_insert".to_string()),
                };
                let mn = crate::emit::lean::map_struct_name(&kn, &vty);
                let Some(cur) = env.field_exprs.get(field).cloned() else {
                    return TvEvalTree::Rejected("tv_missing_map_field".to_string());
                };
                let Some(rk) = render_tv_val_expr(key, Some(&TypeExpr::Named(kn)), env) else {
                    return TvEvalTree::Rejected("tv_unrecognized_map_key".to_string());
                };
                let Some(rv) = render_tv_val_expr(val, Some(&vty), env) else {
                    return TvEvalTree::Rejected("tv_unrecognized_map_val".to_string());
                };
                env.field_exprs
                    .insert(field.clone(), format!("({mn}.insert {cur} {rk} {rv})"));
            }
            TvStmt::EmitEffect { effect_name, args } => {
                emitted_effects.push((effect_name.clone(), args.clone()));
            }
            TvStmt::SetFrame { frame } => {
                *cur_frame = match frame {
                    None => "CheckpointFrame.Idle".to_string(),
                    Some(fc) => {
                        let Some((_, cp)) = env
                            .ir
                            .all_checkpoints()
                            .into_iter()
                            .find(|(_, c)| c.label == fc.checkpoint_label)
                        else {
                            return TvEvalTree::Rejected("tv_unknown_checkpoint".to_string());
                        };
                        let mut parts = vec![format!("CheckpointFrame.v{}_{}", env.ir.version, cp.label)];
                        for (lname, lty) in &cp.live_locals {
                            let Some((_, fex)) = fc.fields.iter().find(|(k, _)| k == lname) else {
                                return TvEvalTree::Rejected(format!("tv_missing_cap_{lname}"));
                            };
                            let Some(rv) = render_tv_val_expr(fex, Some(lty), env) else {
                                return TvEvalTree::Rejected(format!("tv_bad_cap_{lname}"));
                            };
                            parts.push(format!("({rv})"));
                        }
                        if let Some(qspec) = &cp.quorum {
                            for _ in 0..qspec.branches.len() {
                                parts.push("QStatus.Pending".to_string());
                            }
                        } else if let Some(edecl) = env.ir.effects.get(&cp.effect) {
                            // Bind pending effect args purely from `emitted_effects` extracted from target AST!
                            let emitted = emitted_effects.last();
                            for p in &edecl.params {
                                if let Some((_, eargs)) = emitted
                                    && let Some((_, aex)) = eargs.iter().find(|(k, _)| {
                                        k == &p.name
                                            || k == &format!(
                                                "{}{}",
                                                to_pascal_case(&cp.effect),
                                                to_pascal_case(&p.name)
                                            )
                                    })
                                    && let Some(rv) = render_tv_val_expr(aex, Some(&p.ty), env)
                                {
                                    parts.push(format!("({rv})"));
                                } else {
                                    return TvEvalTree::Rejected(format!(
                                        "tv_missing_effect_arg_{}",
                                        p.name
                                    ));
                                }
                            }
                        }
                        format!("({})", parts.join(" "))
                    }
                };
            }
            TvStmt::SetFinished => {
                *cur_frame = "CheckpointFrame.Idle".to_string();
                break;
            }
            TvStmt::Reject(msg) => {
                return TvEvalTree::Rejected(msg.clone());
            }
            TvStmt::If {
                cond,
                then_stmts,
                else_stmts,
            } => {
                let Some(cprop) = render_tv_prop_expr(cond, env) else {
                    return TvEvalTree::Rejected("tv_unrecognized_if_cond".to_string());
                };
                let rest = &stmts[idx + 1..];
                let mut then_all = then_stmts.clone();
                then_all.extend_from_slice(rest);
                let mut else_all = else_stmts.clone();
                else_all.extend_from_slice(rest);

                let mut env_t = env.clone_env();
                let mut fr_t = cur_frame.clone();
                let mut eff_t = emitted_effects.clone();
                let tb = eval_tv_stmts(&then_all, &mut env_t, &mut fr_t, &mut eff_t);

                let mut env_e = env.clone_env();
                let mut fr_e = cur_frame.clone();
                let mut eff_e = emitted_effects.clone();
                let eb = eval_tv_stmts(&else_all, &mut env_e, &mut fr_e, &mut eff_e);

                return TvEvalTree::Branch {
                    cond_prop: cprop,
                    then_branch: Box::new(tb),
                    else_branch: Box::new(eb),
                };
            }
        }
    }

    let state_fields: Vec<String> = env
        .ir
        .fields
        .iter()
        .map(|f| {
            let fnm = lean_ident(&f.name);
            let expr = env
                .field_exprs
                .get(&f.name)
                .cloned()
                .unwrap_or_else(|| format!("__cs.{fnm}"));
            format!("{fnm} := {expr}")
        })
        .collect();

    TvEvalTree::Ok {
        state_expr: format!("{{ {} }}", state_fields.join(", ")),
        frame_expr: cur_frame.clone(),
    }
}

// ---------------------------------------------------------------------------
// Mapping Abstract `Step` Constructors <-> Logical Target `TvInput`
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct TvInputSpec {
    input_name: String,
    input_binders: Vec<(String, String)>, // (name, lean_type)
    ctor_indices: Vec<usize>,             // 1 or more `Step` ctors (e.g., if-split branches!)
    kind: TvInputKind,
}

#[derive(Clone)]
enum TvInputKind {
    Flow {
        flow_name: String,
    },
    Resume {
        cp_label: String,
        outcome_tag: String, // "ok" | "rej" | "amb" | "amb_applied" | "stale" | "cancel"
        bind_var: Option<String>,
        bind_ty: Option<TypeExpr>,
    },
    Interrupt {
        cp_label: String,
        intr_name: String,
    },
    QuorumBranch {
        cp_label: String,
        branch_idx: usize,
        outcome_tag: String, // "ok" | "rej" | "amb" | "amb_applied"
    },
    LeaseClockDrift {
        field_name: String,
        enum_name: String,
        from_variant: String,
        to_variant: String,
    },
}

fn strip_branch_suffix(name: &str) -> String {
    // Strip `_p<N>` path suffix, and merge quorum outcome sub-ctors (`_met`, `_failamb`, `_failrej`, `_step`)
    // into one logical quorum input `cp_<label>_q<bi>_<tag>`!
    let mut cur = name;
    loop {
        if let Some(pos) = cur.rfind('_') {
            let tail = &cur[pos + 1..];
            if (tail.starts_with('b') || tail.starts_with('p'))
                && tail.len() >= 2
                && tail[1..].chars().all(|c| c.is_ascii_digit())
            {
                cur = &cur[..pos];
                continue;
            }
        }
        break;
    }
    for qtail in ["_met", "_failamb", "_failrej", "_step"] {
        if let Some(stripped) = cur.strip_suffix(qtail)
            && stripped.contains("_q")
        {
            return stripped.to_string();
        }
    }
    cur.to_string()
}

fn build_tv_inputs(ir: &IrModule, ctors: &[LeanCtorRecord]) -> Vec<TvInputSpec> {
    let mut grouped: Vec<TvInputSpec> = Vec::new();
    let mut by_key: BTreeMap<String, usize> = BTreeMap::new();

    for (ci, c) in ctors.iter().enumerate() {
        let base_key = strip_branch_suffix(&c.name);
        if let Some(&existing_idx) = by_key.get(&base_key) {
            grouped[existing_idx].ctor_indices.push(ci);
            continue;
        }

        // Determine logical target kind from ctor name & IR declarations (pure naming only!)
        let src_frame_vars: BTreeSet<&str> = c.src_frame_args.iter().map(String::as_str).collect();
        let input_binders: Vec<(String, String)> = c
            .binders
            .iter()
            .filter(|(n, _)| n != &c.src_state_var && !src_frame_vars.contains(n.as_str()))
            .cloned()
            .collect();

        let kind = classify_ctor_kind(ir, c, &base_key);
        let input_name = format!("In_{}", to_pascal_case(&base_key));
        let idx = grouped.len();
        by_key.insert(base_key, idx);
        grouped.push(TvInputSpec {
            input_name,
            input_binders,
            ctor_indices: vec![ci],
            kind,
        });
    }

    grouped
}

fn classify_ctor_kind(ir: &IrModule, c: &LeanCtorRecord, base_key: &str) -> TvInputKind {
    // 0. Lease `@clock` drift environment transitions: `clock_<field>_<from>_to_<to>_<frame>`
    if let Some(rest) = base_key.strip_prefix("clock_") {
        for sf in &ir.fields {
            if sf.lease
                && let TypeExpr::Named(en) = &sf.ty
                && let Some(after_field) = rest.strip_prefix(&format!("{}_", sf.name))
            {
                for (from_v, to_v) in [
                    ("Valid", "Uncertain"),
                    ("Valid", "Expired"),
                    ("Uncertain", "Expired"),
                ] {
                    if after_field.starts_with(&format!("{from_v}_to_{to_v}_")) {
                        return TvInputKind::LeaseClockDrift {
                            field_name: sf.name.clone(),
                            enum_name: en.clone(),
                            from_variant: from_v.to_string(),
                            to_variant: to_v.to_string(),
                        };
                    }
                }
            }
        }
    }
    // 1. Flow start: `flow_<name>`
    if let Some(rest) = base_key.strip_prefix("flow_") {
        for fl in &ir.flows {
            if rest == fl.name {
                return TvInputKind::Flow {
                    flow_name: fl.name.clone(),
                };
            }
        }
        return TvInputKind::Flow {
            flow_name: rest.to_string(),
        };
    }
    // 2. Checkpoint ctors: `cp_<cp>_...`
    if let Some(rest) = base_key.strip_prefix("cp_") {
        for (_, cp) in ir.all_checkpoints() {
            let pref = format!("{}_", cp.label);
            let Some(after) = rest.strip_prefix(&pref) else {
                continue;
            };
            // 2a. Interrupt: `cp_<cp>_intr_<iname>`
            if let Some(iname) = after.strip_prefix("intr_") {
                return TvInputKind::Interrupt {
                    cp_label: cp.label.clone(),
                    intr_name: iname.to_string(),
                };
            }
            // 2b. Quorum branch: `cp_<cp>_q<bi>_<tag>`
            if let Some(qrest) = after.strip_prefix('q')
                && let Some((bi_s, tag)) = qrest.split_once('_')
                && let Ok(bi) = bi_s.parse::<usize>()
            {
                return TvInputKind::QuorumBranch {
                    cp_label: cp.label.clone(),
                    branch_idx: bi,
                    outcome_tag: tag.to_string(),
                };
            }
            // 2c. Single checkpoint resume: `ok` | `ok_idemp` | `rej` | `amb0` | `amb1` | `stale` | `cancel1`
            let (bind_var, bind_ty) = match after {
                "ok" | "ok_idemp" | "stale" => cp
                    .bind
                    .as_ref()
                    .map(|(n, t)| (Some(n.clone()), Some(t.clone())))
                    .unwrap_or((None, None)),
                "rej" => cp
                    .rejected_bind
                    .as_ref()
                    .map(|(n, t)| (Some(n.clone()), Some(t.clone())))
                    .unwrap_or((None, None)),
                _ => (None, None),
            };
            return TvInputKind::Resume {
                cp_label: cp.label.clone(),
                outcome_tag: after.to_string(),
                bind_var,
                bind_ty,
            };
        }
    }
    TvInputKind::Flow {
        flow_name: c.name.clone(),
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_tv_exec_runtime(
    out: &mut String,
    ir: &IrModule,
    ctors: &[LeanCtorRecord],
    tv_inputs: &[TvInputSpec],
    extracted: &TvExtractedModel,
    cp_emitted_effects: &TvCpEmittedEffectsMap,
    effect_apply_map: &BTreeMap<String, &TvEffectApply>,
    bitmask_enums: &BTreeSet<String>,
) {
    let _ = writeln!(out, "inductive TvInput where");
    if tv_inputs.is_empty() {
        let _ = writeln!(out, "  | Noop");
    } else {
        for inp in tv_inputs {
            let bstr: String = inp
                .input_binders
                .iter()
                .map(|(n, ty)| format!(" ({n} : {ty})"))
                .collect();
            let _ = writeln!(out, "  | {}{bstr}", inp.input_name);
        }
    }
    let _ = writeln!(out, "  deriving DecidableEq, Repr\n");

    let _ = writeln!(
        out,
        "inductive TvStepResult (α : Type) where\n\
         \x20 | Ok (next : α)\n\
         \x20 | Rejected (reason : String)\n\
         \x20 deriving DecidableEq, Repr\n"
    );

    let _ = writeln!(
        out,
        "/-- Deterministic transition function lifted 100% from the parsed {} source AST. -/\n\
         def tvExecStep (cm : TvConcreteMachine) (inp : TvInput) : TvStepResult TvConcreteMachine :=",
        extracted.language.pascal_name()
    );

    if tv_inputs.is_empty() {
        let _ = writeln!(out, "  TvStepResult.Rejected \"no_transitions\"\n");
    } else {
        let _ = writeln!(out, "  match inp with");
        for inp in tv_inputs {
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
            let _ = writeln!(out, "  | TvInput.{}{pat_args} =>", inp.input_name);
            let arm_body = build_tv_exec_arm_body(
                ir,
                ctors,
                inp,
                extracted,
                cp_emitted_effects,
                effect_apply_map,
                bitmask_enums,
            );
            for ln in arm_body.lines() {
                let _ = writeln!(out, "      {ln}");
            }
        }
        let _ = writeln!(out);
    }

    let _ = writeln!(
        out,
        "def tvRunExec (cm : TvConcreteMachine) : List TvInput → TvConcreteMachine\n\
         \x20 | [] => cm\n\
         \x20 | inp :: rest =>\n\
         \x20   match tvExecStep cm inp with\n\
         \x20   | TvStepResult.Ok cm' => tvRunExec cm' rest\n\
         \x20   | TvStepResult.Rejected _ => tvRunExec cm rest\n"
    );
}

#[allow(clippy::too_many_arguments)]
fn build_tv_exec_arm_body(
    ir: &IrModule,
    ctors: &[LeanCtorRecord],
    inp: &TvInputSpec,
    extracted: &TvExtractedModel,
    cp_emitted_effects: &TvCpEmittedEffectsMap,
    effect_apply_map: &BTreeMap<String, &TvEffectApply>,
    bitmask_enums: &BTreeSet<String>,
) -> String {
    let first_c = &ctors[inp.ctor_indices[0]];
    let src_fpat = format_frame_ctor_expr(ir.version, &first_c.src_frame, &first_c.src_frame_args);

    match &inp.kind {
        TvInputKind::Flow { flow_name } => {
            let Some(farm) = extracted
                .flow_arms
                .iter()
                .find(|fa| &fa.flow_name == flow_name)
            else {
                return format!("TvStepResult.Rejected \"tv_missing_flow_{flow_name}\"");
            };
            let mut env = TvRenderEnv::for_concrete_state(ir, "__cs", bitmask_enums);
            if let Some(fl) = ir.flows.iter().find(|f| &f.name == flow_name) {
                for (p_idx, p) in fl.params.iter().enumerate() {
                    let lean_p = inp
                        .input_binders
                        .get(p_idx)
                        .map(|(bn, _)| bn.clone())
                        .unwrap_or_else(|| format!("__p_{}", p.name));
                    if let Some(tv_p) = farm.params.get(p_idx) {
                        env.local_exprs.insert(tv_p.clone(), lean_p.clone());
                        env.local_types.insert(tv_p.clone(), p.ty.clone());
                    }
                    env.local_exprs.insert(p.name.clone(), lean_p);
                    env.local_types.insert(p.name.clone(), p.ty.clone());
                }
            }

            let mut guard_props = Vec::new();
            for g in &farm.guards {
                let Some(gp) = render_tv_prop_expr(g, &env) else {
                    return format!("TvStepResult.Rejected \"tv_unrecognized_guard_{flow_name}\"");
                };
                guard_props.push(format!("({gp})"));
            }

            let mut cur_frame = "CheckpointFrame.Idle".to_string();
            let mut emitted = Vec::new();
            let tree = eval_tv_stmts(&farm.stmts, &mut env, &mut cur_frame, &mut emitted);
            let body_expr = if guard_props.is_empty() {
                tree.render()
            } else {
                format!(
                    "if ({}) then {} else TvStepResult.Rejected \"guard_failed\"",
                    guard_props.join(" ∧ "),
                    tree.render()
                )
            };

            if farm.requires_idle {
                if ir.all_checkpoints().is_empty() {
                    format!(
                        "match cm.frame with\n\
                         | CheckpointFrame.Idle =>\n\
                         \x20 let __cs := cm.state\n\
                         \x20 {body_expr}"
                    )
                } else {
                    format!(
                        "match cm.frame with\n\
                         | CheckpointFrame.Idle =>\n\
                         \x20 let __cs := cm.state\n\
                         \x20 {body_expr}\n\
                         | _ => TvStepResult.Rejected \"flow_in_progress\""
                    )
                }
            } else {
                // Target code FORGOT `if active_frame.is_some()` check!
                // Faithful TV: runs on ANY frame (even non-Idle), which causes Lean 4 to REJECT
                // `tv_execStep_sound` whenever any checkpoint exists!
                format!(
                    "let __cs := cm.state\n\
                     {body_expr}"
                )
            }
        }

        TvInputKind::Resume {
            cp_label,
            outcome_tag,
            bind_var,
            bind_ty,
        } => {
            let Some((_, cp)) = ir.all_checkpoints().into_iter().find(|(_, c)| &c.label == cp_label)
            else {
                return "TvStepResult.Rejected \"tv_unknown_cp\"".to_string();
            };

            // `cancel1`: remote side applied `InMemoryPort::execute` (`effect.apply`) and caller
            // crashed/cancelled before `Resume`, leaving the checkpoint frame parked.
            if outcome_tag == "cancel1" {
                let mut env = TvRenderEnv::for_concrete_state(ir, "__cs", bitmask_enums);
                for (ln, lty) in &cp.live_locals {
                    env.local_exprs.insert(ln.clone(), lean_ident(ln));
                    env.local_types.insert(ln.clone(), lty.clone());
                }
                let mut apply_stmts = Vec::new();
                if let Some(eapply) = effect_apply_map.get(&cp.effect) {
                    if let Some(edecl) = ir.effects.get(&cp.effect) {
                        for (ai, p) in edecl.params.iter().enumerate() {
                            let parg_ident = format!("parg_{ai}");
                            env.local_exprs.insert(p.name.clone(), parg_ident.clone());
                            env.local_types.insert(p.name.clone(), p.ty.clone());
                            if let Some(tp) = eapply.params.get(ai) {
                                env.local_exprs.insert(tp.clone(), parg_ident);
                                env.local_types.insert(tp.clone(), p.ty.clone());
                            }
                        }
                    }
                    apply_stmts.extend(eapply.apply_on_ok.iter().cloned());
                }
                let mut cur_frame = src_fpat.clone();
                let mut emitted = Vec::new();
                let tree = eval_tv_stmts(&apply_stmts, &mut env, &mut cur_frame, &mut emitted);
                let body_expr = tree.render();
                return format!(
                    "match cm.frame with\n\
                     | {src_fpat} =>\n\
                     \x20 let __cs := cm.state\n\
                     \x20 {body_expr}\n\
                     | _ => TvStepResult.Rejected \"wrong_frame\""
                );
            }

            let rarm = find_matching_resume_arm(&extracted.resume_arms, cp_label, outcome_tag, &cp.effect);
            let Some(rarm) = rarm else {
                return format!("TvStepResult.Rejected \"tv_missing_resume_{cp_label}_{outcome_tag}\"");
            };

            let mut env = TvRenderEnv::for_concrete_state(ir, "__cs", bitmask_enums);
            for (ln, lty) in &cp.live_locals {
                env.local_exprs.insert(ln.clone(), lean_ident(ln));
                env.local_types.insert(ln.clone(), lty.clone());
            }
            // Bind outcome variable using the exact Lean binder name from `inp.input_binders`
            // (or `parg_0` when `InMemoryPort::execute` echoes the first arg as `EffectOk(parg_0)`!).
            if let Some(bv) = bind_var {
                let lean_bv = inp
                    .input_binders
                    .first()
                    .map(|(bn, _)| bn.clone())
                    .unwrap_or_else(|| "parg_0".to_string());
                if let Some(bty) = bind_ty {
                    env.local_types.insert(bv.clone(), bty.clone());
                }
                env.local_exprs.insert(bv.clone(), lean_bv.clone());
                match &rarm.outcome {
                    TvOutcomeKind::EffectOk {
                        bind_var: Some(tb), ..
                    }
                    | TvOutcomeKind::StaleRead { bind_var: Some(tb) }
                    | TvOutcomeKind::Rejected {
                        code_var: Some(tb), ..
                    } => {
                        env.local_exprs.insert(tb.clone(), lean_bv);
                        if let Some(bty) = bind_ty {
                            env.local_types.insert(tb.clone(), bty.clone());
                        }
                    }
                    _ => {}
                }
            }

            // Prepend parsed `InMemoryPort::execute` effect-apply mutations on `ok` or `amb1`!
            let mut combined_stmts: Vec<TvStmt> = Vec::new();
            if (outcome_tag == "ok" || outcome_tag == "amb1")
                && let Some(eapply) = effect_apply_map.get(&cp.effect)
            {
                if let Some(edecl) = ir.effects.get(&cp.effect) {
                    for (ai, p) in edecl.params.iter().enumerate() {
                        let parg_ident = format!("parg_{ai}");
                        env.local_exprs.insert(p.name.clone(), parg_ident.clone());
                        env.local_types.insert(p.name.clone(), p.ty.clone());
                        if let Some(tp) = eapply.params.get(ai) {
                            env.local_exprs.insert(tp.clone(), parg_ident);
                            env.local_types.insert(tp.clone(), p.ty.clone());
                        }
                    }
                }
                combined_stmts.extend(eapply.apply_on_ok.iter().cloned());
            }
            combined_stmts.extend(rarm.stmts.iter().cloned());

            let mut cur_frame = "CheckpointFrame.Idle".to_string();
            let mut emitted = Vec::new();
            let tree = eval_tv_stmts(&combined_stmts, &mut env, &mut cur_frame, &mut emitted);
            let body_expr = tree.render();
            format!(
                "match cm.frame with\n\
                 | {src_fpat} =>\n\
                 \x20 let __cs := cm.state\n\
                 \x20 {body_expr}\n\
                 | _ => TvStepResult.Rejected \"wrong_frame\""
            )
        }

        TvInputKind::Interrupt {
            cp_label,
            intr_name,
        } => {
            let Some((_, cp)) = ir.all_checkpoints().into_iter().find(|(_, c)| &c.label == cp_label)
            else {
                return "TvStepResult.Rejected \"tv_unknown_cp\"".to_string();
            };
            let Some(iarm) = extracted.interrupt_arms.iter().find(|ia| {
                &ia.checkpoint_label == cp_label
                    && matches!(&ia.outcome, TvOutcomeKind::Interrupt { name } if name == intr_name)
            }) else {
                return format!("TvStepResult.Rejected \"tv_missing_intr_{cp_label}_{intr_name}\"");
            };

            let mut env = TvRenderEnv::for_concrete_state(ir, "__cs", bitmask_enums);
            for (ln, lty) in &cp.live_locals {
                env.local_exprs.insert(ln.clone(), lean_ident(ln));
                env.local_types.insert(ln.clone(), lty.clone());
            }
            let mut cur_frame = "CheckpointFrame.Idle".to_string();
            let mut emitted = Vec::new();
            let tree = eval_tv_stmts(&iarm.stmts, &mut env, &mut cur_frame, &mut emitted);
            let body_expr = tree.render();
            format!(
                "match cm.frame with\n\
                 | {src_fpat} =>\n\
                 \x20 let __cs := cm.state\n\
                 \x20 {body_expr}\n\
                 | _ => TvStepResult.Rejected \"wrong_frame\""
            )
        }

        TvInputKind::QuorumBranch {
            cp_label,
            branch_idx,
            outcome_tag,
        } => {
            let Some((_, cp)) = ir.all_checkpoints().into_iter().find(|(_, c)| &c.label == cp_label)
            else {
                return "TvStepResult.Rejected \"tv_unknown_cp\"".to_string();
            };
            let Some(qspec) = &cp.quorum else {
                return "TvStepResult.Rejected \"tv_not_quorum\"".to_string();
            };
            let Some(qa) = extracted
                .quorum_arms
                .iter()
                .find(|q| &q.checkpoint_label == cp_label)
            else {
                return format!("TvStepResult.Rejected \"tv_missing_quorum_{cp_label}\"");
            };
            if !qa.checks_bounds || !qa.checks_dup_bit || *branch_idx >= qa.branch_count {
                return format!("TvStepResult.Rejected \"tv_quorum_bounds_failed_{cp_label}\"");
            }

            let n_branches = qspec.branches.len();
            let mut env = TvRenderEnv::for_concrete_state(ir, "__cs", bitmask_enums);
            for (ln, lty) in &cp.live_locals {
                env.local_exprs.insert(ln.clone(), lean_ident(ln));
                env.local_types.insert(ln.clone(), lty.clone());
            }

            // Apply branch `branch_idx`'s extracted `InMemoryPort::execute` effect-apply on `ok` / `amb1` / `cancel1`!
            if (outcome_tag == "ok" || outcome_tag == "amb1" || outcome_tag == "cancel1")
                && let Some(emitted_list) = cp_emitted_effects.get(cp_label)
                && let Some((eff_name, eargs)) = emitted_list.get(*branch_idx)
                && let Some(eapply) = effect_apply_map.get(eff_name)
            {
                let mut apply_env = env.clone_env();
                if let Some(edecl) = ir.effects.get(eff_name) {
                    for (ai, p) in edecl.params.iter().enumerate() {
                        if let Some((_, aex)) = eargs.iter().find(|(k, _)| {
                            k == &p.name
                                || k == &format!(
                                    "{}{}",
                                    to_pascal_case(eff_name),
                                    to_pascal_case(&p.name)
                                )
                        }) && let Some(rv) = render_tv_val_expr(aex, Some(&p.ty), &env)
                        {
                            apply_env.local_exprs.insert(p.name.clone(), rv.clone());
                            apply_env.local_types.insert(p.name.clone(), p.ty.clone());
                            if let Some(tp) = eapply.params.get(ai) {
                                apply_env.local_exprs.insert(tp.clone(), rv);
                                apply_env.local_types.insert(tp.clone(), p.ty.clone());
                            }
                        }
                    }
                }
                let mut dummy_fr = "CheckpointFrame.Idle".to_string();
                let mut dummy_em = Vec::new();
                let _ = eval_tv_stmts(&eapply.apply_on_ok, &mut apply_env, &mut dummy_fr, &mut dummy_em);
                env.field_exprs = apply_env.field_exprs;
            }

            if outcome_tag == "cancel1" {
                let stay_state_fields: Vec<String> = ir
                    .fields
                    .iter()
                    .map(|f| {
                        let fnm = lean_ident(&f.name);
                        let ex = env
                            .field_exprs
                            .get(&f.name)
                            .cloned()
                            .unwrap_or_else(|| format!("__cs.{fnm}"));
                        format!("{fnm} := {ex}")
                    })
                    .collect();
                let body = format!(
                    "if (q_{branch_idx} = QStatus.Pending) then\n\
                     \x20 TvStepResult.Ok {{ state := {{ {} }}, frame := {src_fpat} }}\n\
                     else TvStepResult.Rejected \"branch_not_pending\"",
                    stay_state_fields.join(", ")
                );
                return format!(
                    "match cm.frame with\n\
                     | {src_fpat} =>\n\
                     \x20 let __cs := cm.state\n\
                     \x20 {body}\n\
                     | _ => TvStepResult.Rejected \"wrong_frame\""
                );
            }

            let new_status = match outcome_tag.as_str() {
                "ok" => "QStatus.Ok",
                "rej" => "QStatus.Rejected",
                _ => "QStatus.Ambiguous",
            };
            let q_expr = |j: usize| -> String {
                if j == *branch_idx {
                    new_status.to_string()
                } else {
                    format!("q_{j}")
                }
            };
            let ok_cnt_expr = (0..n_branches)
                .map(|j| format!("(if {} == QStatus.Ok then 1 else 0)", q_expr(j)))
                .collect::<Vec<_>>()
                .join(" + ");
            let pend_cnt_expr = (0..n_branches)
                .map(|j| format!("(if {} == QStatus.Pending then 1 else 0)", q_expr(j)))
                .collect::<Vec<_>>()
                .join(" + ");
            let amb_cnt_expr = (0..n_branches)
                .map(|j| format!("(if {} == QStatus.Ambiguous then 1 else 0)", q_expr(j)))
                .collect::<Vec<_>>()
                .join(" + ");

            let mut env_met = env.clone_env();
            let mut fr_met = "CheckpointFrame.Idle".to_string();
            let mut em_met = Vec::new();
            let met_tree = eval_tv_stmts(&qa.on_met_stmts, &mut env_met, &mut fr_met, &mut em_met);

            let mut env_amb = env.clone_env();
            let mut fr_amb = "CheckpointFrame.Idle".to_string();
            let mut em_amb = Vec::new();
            let amb_tree = eval_tv_stmts(&qa.on_amb_stmts, &mut env_amb, &mut fr_amb, &mut em_amb);

            let mut env_fail = env.clone_env();
            let mut fr_fail = "CheckpointFrame.Idle".to_string();
            let mut em_fail = Vec::new();
            let fail_tree = eval_tv_stmts(&qa.on_fail_stmts, &mut env_fail, &mut fr_fail, &mut em_fail);

            let stay_state_fields: Vec<String> = ir
                .fields
                .iter()
                .map(|f| {
                    let fnm = lean_ident(&f.name);
                    let ex = env
                        .field_exprs
                        .get(&f.name)
                        .cloned()
                        .unwrap_or_else(|| format!("__cs.{fnm}"));
                    format!("{fnm} := {ex}")
                })
                .collect();
            let mut stay_frame_parts = vec![format!("CheckpointFrame.v{}_{}", ir.version, cp.label)];
            for (ln, _) in &cp.live_locals {
                stay_frame_parts.push(lean_ident(ln));
            }
            for j in 0..n_branches {
                stay_frame_parts.push(q_expr(j));
            }
            let stay_ok = format!(
                "TvStepResult.Ok {{ state := {{ {} }}, frame := ({}) }}",
                stay_state_fields.join(", "),
                stay_frame_parts.join(" ")
            );

            // Use the ACTUAL extracted `qa.required_k`!
            let k_req = qa.required_k;
            let body = format!(
                "if (q_{branch_idx} = QStatus.Pending) then\n\
                 \x20 if (({ok_cnt_expr}) ≥ {k_req}) then\n\
                 \x20   {}\n\
                 \x20 else if (({ok_cnt_expr}) + ({pend_cnt_expr}) < {k_req}) then\n\
                 \x20   if (({amb_cnt_expr}) > 0) then\n\
                 \x20     {}\n\
                 \x20   else\n\
                 \x20     {}\n\
                 \x20 else\n\
                 \x20   {stay_ok}\n\
                 else TvStepResult.Rejected \"branch_not_pending\"",
                met_tree.render(),
                amb_tree.render(),
                fail_tree.render(),
            );

            format!(
                "match cm.frame with\n\
                 | {src_fpat} =>\n\
                 \x20 let __cs := cm.state\n\
                 \x20 {body}\n\
                 | _ => TvStepResult.Rejected \"wrong_frame\""
            )
        }

        TvInputKind::LeaseClockDrift {
            field_name,
            enum_name,
            from_variant,
            to_variant,
        } => {
            if !extracted.initial_fields.contains_key(field_name) {
                return format!("TvStepResult.Rejected \"tv_missing_lease_field_{field_name}\"");
            }
            let fid = lean_ident(field_name);
            let body = format!(
                "if (__cs.{fid} = {enum_name}.{from_variant}) then\n\
                 \x20 TvStepResult.Ok {{ state := {{ __cs with {fid} := {enum_name}.{to_variant} }}, frame := {src_fpat} }}\n\
                 else TvStepResult.Rejected \"lease_clock_guard_failed\""
            );
            if ir.all_checkpoints().is_empty() {
                format!(
                    "match cm.frame with\n\
                     | {src_fpat} =>\n\
                     \x20 let __cs := cm.state\n\
                     \x20 {body}"
                )
            } else {
                format!(
                    "match cm.frame with\n\
                     | {src_fpat} =>\n\
                     \x20 let __cs := cm.state\n\
                     \x20 {body}\n\
                     | _ => TvStepResult.Rejected \"wrong_frame\""
                )
            }
        }
    }
}

fn find_matching_resume_arm<'a>(
    arms: &'a [TvResumeArm],
    cp_label: &str,
    outcome_tag: &str,
    effect_name: &str,
) -> Option<&'a TvResumeArm> {
    if outcome_tag == "stale" {
        if let Some(arm) = arms.iter().find(|ra| {
            ra.checkpoint_label == cp_label
                && matches!(&ra.outcome, TvOutcomeKind::StaleRead { .. })
        }) {
            return Some(arm);
        }
        // In all 4 emitted runtimes, a `readonly stale_allowed` effect delivers stale
        // values over the same `EffectOk` continuation arm as a fresh read.
        return arms.iter().find(|ra| {
            ra.checkpoint_label == cp_label
                && matches!(&ra.outcome, TvOutcomeKind::EffectOk { effect_name: en, .. } if en == effect_name)
        });
    }
    arms.iter().find(|ra| {
        if ra.checkpoint_label != cp_label {
            return false;
        }
        match outcome_tag {
            "ok" | "ok_idemp" => matches!(&ra.outcome, TvOutcomeKind::EffectOk { effect_name: en, .. } if en == effect_name),
            "rej" => matches!(
                &ra.outcome,
                TvOutcomeKind::Rejected { effect_name: None, .. }
                    | TvOutcomeKind::Rejected { effect_name: Some(_), .. }
            ),
            "amb" | "amb0" | "amb1" | "amb_applied" => matches!(&ra.outcome, TvOutcomeKind::Ambiguous),
            "cancel" | "cancel1" => matches!(&ra.outcome, TvOutcomeKind::Cancel),
            _ => false,
        }
    })
}

// ---------------------------------------------------------------------------
// Lean 4 Translation Validation Proofs (Zero-sorryAx Strong Bisimulation!)
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn emit_tv_bisimulation_proofs(
    out: &mut String,
    ir: &IrModule,
    ctors: &[LeanCtorRecord],
    tv_inputs: &[TvInputSpec],
    extracted: &TvExtractedModel,
    bitmask_enums: &BTreeSet<String>,
    simp_helpers: &[String],
    emit_inv_thm: bool,
) {
    let bm_wf_lemmas: Vec<String> = bitmask_enums
        .iter()
        .flat_map(|en| {
            let bm = format!("TvBitmaskSet_{en}");
            vec![
                format!("{bm}.wf_empty"),
                format!("{bm}.wf_insert"),
                format!("{bm}.wf_remove"),
                format!("{bm}.wf_concretize"),
            ]
        })
        .collect();
    let bm_abs_lemmas: Vec<String> = bitmask_enums
        .iter()
        .flat_map(|en| {
            let bm = format!("TvBitmaskSet_{en}");
            vec![
                format!("{bm}.abs_empty"),
                format!("{bm}.abs_insert"),
                format!("{bm}.abs_remove"),
                format!("{bm}.abs_contains"),
                format!("{bm}.abs_len"),
                format!("{bm}.abs_concretize"),
            ]
        })
        .collect();

    let mut all_simp: Vec<String> = vec![
        "TvRefines".to_string(),
        "tvWfMachine".to_string(),
        "tvWfState".to_string(),
        "tvWfFrame".to_string(),
        "tvAbsMachine".to_string(),
        "tvAbsState".to_string(),
        "tvConcretizeMachine".to_string(),
        "tvConcretizeState".to_string(),
        "initialMachine".to_string(),
        "initialState".to_string(),
        "Option.isSome_iff_ne_none".to_string(),
        "Option.isSome_eq_false_iff".to_string(),
        "Option.isNone_iff_eq_none".to_string(),
    ];
    all_simp.extend(bm_wf_lemmas.iter().cloned());
    all_simp.extend(bm_abs_lemmas.iter().cloned());
    all_simp.extend(simp_helpers.iter().cloned());
    let simp_csv = all_simp.join(", ");

    // Helper: wf_concretize & abs_concretize on Machine
    let _ = writeln!(
        out,
        "@[simp] theorem tv_concretize_refines (m : Machine) (hwff : tvWfFrame m.frame) : TvRefines (tvConcretizeMachine m) m := by\n\
         \x20 cases m with | mk s f0 =>\n\
         \x20 cases s\n\
         \x20 dsimp only at hwff\n\
         \x20 simp [-tvWfFrame, TvRefines, tvWfMachine, tvWfState, tvAbsMachine, tvAbsState, tvConcretizeMachine, tvConcretizeState, {bm_wf_csv}{bm_abs_csv}hwff]\n",
        bm_wf_csv = if bm_wf_lemmas.is_empty() {
            String::new()
        } else {
            format!("{}, ", bm_wf_lemmas.join(", "))
        },
        bm_abs_csv = if bm_abs_lemmas.is_empty() {
            String::new()
        } else {
            format!("{}, ", bm_abs_lemmas.join(", "))
        },
    );

    // 1. `tv_init_refines`: Parsed target `initial()` refines `initialMachine`!
    let _ = writeln!(
        out,
        "/-- Theorem 1 (TV Initial Refinement): the parsed {} initial state refines `initialMachine`. -/\n\
         theorem tv_init_refines :\n\
         \x20   ∃ cm0, tvInitialMachine = some cm0 ∧ TvRefines cm0 initialMachine := by\n\
         \x20 refine ⟨_, rfl, ?_⟩\n\
         \x20 simp [tvInitialMachine, tvInitialState, {simp_csv}]\n",
        extracted.language.pascal_name()
    );

    // 2. `tv_invariants_exact`: Parsed target `checkInvariants` agrees iff with `SafetyInv`!
    if emit_inv_thm {
        let inv_fns: Vec<String> = ir
            .invariants
            .iter()
            .map(|i| i.id.to_lowercase())
            .collect();
        let inv_csv = inv_fns.join(", ");
        let _ = writeln!(
            out,
            "/-- Theorem 2 (TV Runtime Monitor Equivalence): parsed {} `checkInvariants` matches `SafetyInv`. -/\n\
             theorem tv_invariants_exact (cs : TvConcreteState) (_hwf : tvWfState cs) :\n\
             \x20   (tvCheckInvariants cs = true) ↔ SafetyInv {{ state := tvAbsState cs, frame := CheckpointFrame.Idle }} := by\n\
             \x20 cases cs\n\
             \x20 simp only [tvCheckInvariants, SafetyInv, {inv_csv}, {simp_csv},\n\
             \x20            Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',\n\
             \x20            decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne]\n\
             \x20 try (constructor <;> intro h <;> grind)\n",
            extracted.language.pascal_name()
        );
    }

    // 3. Per-input soundness helper lemmas + `tv_execStep_sound`
    let mut sound_lemmas = Vec::new();
    for (ii, inp) in tv_inputs.iter().enumerate() {
        let lname = format!("tv_sound_{ii}");
        sound_lemmas.push((ii, lname.clone()));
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
        let binders_decl: String = inp
            .input_binders
            .iter()
            .map(|(n, ty)| format!(" ({n} : {ty})"))
            .collect();

        let _ = writeln!(
            out,
            "private theorem {lname} (cm cm' : TvConcreteMachine) (m : Machine){binders_decl}\n\
             \x20   (href : TvRefines cm m)\n\
             \x20   (hex : tvExecStep cm (TvInput.{}{pat_args}) = TvStepResult.Ok cm') :\n\
             \x20   tvWfMachine cm' ∧ Step m (tvAbsMachine cm') := by",
            inp.input_name
        );
        let _ = writeln!(out, "  rcases href with ⟨hwf, rfl⟩");
        let _ = writeln!(out, "  rcases cm with ⟨__cs, __fr⟩");
        let _ = writeln!(out, "  dsimp only [tvExecStep] at hex");
        let bm_abs_line = if bm_abs_lemmas.is_empty() {
            String::new()
        } else {
            format!("try (simp only [{}])\n", bm_abs_lemmas.join(", "))
        };
        let try_ctors: Vec<String> = inp
            .ctor_indices
            .iter()
            .map(|&ci| {
                let c = &ctors[ci];
                format!(
                    "(apply Step.{}; all_goals (try assumption); all_goals (try omega); all_goals (try simp_all [{simp_csv}]); all_goals (try omega); all_goals (try grind))",
                    c.name
                )
            })
            .collect();
        let dispatch_line = if try_ctors.len() == 1 {
            try_ctors[0].clone()
        } else {
            format!("solve | {}", try_ctors.join(" | "))
        };
        let emit_leaf = |out: &mut String, pad: &str, with_quorum_exfalso: bool| {
            let _ = writeln!(out, "{pad}all_goals solve");
            let _ = writeln!(out, "{pad}| cases hex");
            let _ = writeln!(out, "{pad}| cases hex");
            let _ = writeln!(out, "{pad}  refine ⟨by (try simp_all [{simp_csv}]; first | done | omega | grind), ?_⟩");
            let _ = writeln!(out, "{pad}  dsimp only [tvAbsMachine, tvAbsState]");
            if !bm_abs_line.is_empty() {
                let _ = write!(out, "{pad}  {bm_abs_line}");
            }
            let _ = writeln!(out, "{pad}  {dispatch_line}");
            if with_quorum_exfalso {
                let _ = writeln!(out, "{pad}| exfalso");
                let _ = writeln!(out, "{pad}  try subst_vars");
                let _ = writeln!(out, "{pad}  simp only [TvRefines, tvWfMachine, tvWfState, tvWfFrame, beq_iff_eq, reduceCtorEq, ↓reduceIte] at *");
                let _ = writeln!(out, "{pad}  first | omega | grind");
            }
        };

        if let TvInputKind::QuorumBranch {
            cp_label,
            branch_idx,
            outcome_tag,
        } = &inp.kind
        {
            let q_ctx = ir
                .all_checkpoints()
                .into_iter()
                .find(|(_, cp)| &cp.label == cp_label)
                .and_then(|(_, cp)| {
                    let n = cp.quorum.as_ref()?.branches.len();
                    let qa = extracted
                        .quorum_arms
                        .iter()
                        .find(|q| &q.checkpoint_label == cp_label)?;
                    if !qa.checks_bounds || !qa.checks_dup_bit || *branch_idx >= qa.branch_count {
                        return None;
                    }
                    Some((n, qa.required_k))
                });
            if let Some((n_branches, k_req)) = q_ctx {
                let first_c = &ctors[inp.ctor_indices[0]];
                let src_fpat_full =
                    format_frame_ctor_expr(ir.version, &first_c.src_frame, &first_c.src_frame_args);
                let src_fpat = src_fpat_full
                    .strip_prefix("CheckpointFrame.")
                    .unwrap_or(&src_fpat_full);
                let _ = writeln!(out, "  cases __fr with");
                let _ = writeln!(out, "  | {src_fpat} =>");
                if outcome_tag == "cancel1" {
                    let _ = writeln!(out, "    try (dsimp only at hex)");
                    let _ = writeln!(out, "    by_cases hq_p : (q_{branch_idx} = QStatus.Pending)");
                    let _ = writeln!(out, "    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq_p)] at hex");
                    emit_leaf(out, "      ", true);
                    let _ = writeln!(out, "    · rw [ite_eq_right_of_eq_false _ _ (eq_false hq_p)] at hex; cases hex");
                } else {
                    let new_status = match outcome_tag.as_str() {
                        "ok" => "QStatus.Ok",
                        "rej" => "QStatus.Rejected",
                        _ => "QStatus.Ambiguous",
                    };
                    let q_expr = |j: usize| -> String {
                        if j == *branch_idx {
                            new_status.to_string()
                        } else {
                            format!("q_{j}")
                        }
                    };
                    let ok_cnt_expr = (0..n_branches)
                        .map(|j| format!("(if {} == QStatus.Ok then 1 else 0)", q_expr(j)))
                        .collect::<Vec<_>>()
                        .join(" + ");
                    let pend_cnt_expr = (0..n_branches)
                        .map(|j| format!("(if {} == QStatus.Pending then 1 else 0)", q_expr(j)))
                        .collect::<Vec<_>>()
                        .join(" + ");
                    let amb_cnt_expr = (0..n_branches)
                        .map(|j| format!("(if {} == QStatus.Ambiguous then 1 else 0)", q_expr(j)))
                        .collect::<Vec<_>>()
                        .join(" + ");
                    let _ = writeln!(out, "    try (dsimp only at hex)");
                    let _ = writeln!(out, "    by_cases hq_p : (q_{branch_idx} = QStatus.Pending)");
                    let _ = writeln!(out, "    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq_p)] at hex");
                    let _ = writeln!(out, "      by_cases hq_met : (({ok_cnt_expr}) ≥ {k_req})");
                    let _ = writeln!(out, "      · rw [ite_eq_left_of_eq_true _ _ (eq_true hq_met)] at hex; repeat (any_goals split at hex)");
                    emit_leaf(out, "        ", true);
                    let _ = writeln!(out, "      · rw [ite_eq_right_of_eq_false _ _ (eq_false hq_met)] at hex");
                    let _ = writeln!(out, "        by_cases hq_dead : (({ok_cnt_expr}) + ({pend_cnt_expr}) < {k_req})");
                    let _ = writeln!(out, "        · rw [ite_eq_left_of_eq_true _ _ (eq_true hq_dead)] at hex");
                    let _ = writeln!(out, "          by_cases hq_amb : (({amb_cnt_expr}) > 0)");
                    let _ = writeln!(out, "          · rw [ite_eq_left_of_eq_true _ _ (eq_true hq_amb)] at hex; repeat (any_goals split at hex)");
                    emit_leaf(out, "            ", true);
                    let _ = writeln!(out, "          · rw [ite_eq_right_of_eq_false _ _ (eq_false hq_amb)] at hex; repeat (any_goals split at hex)");
                    emit_leaf(out, "            ", true);
                    let _ = writeln!(out, "        · rw [ite_eq_right_of_eq_false _ _ (eq_false hq_dead)] at hex");
                    emit_leaf(out, "          ", true);
                    let _ = writeln!(out, "    · rw [ite_eq_right_of_eq_false _ _ (eq_false hq_p)] at hex; cases hex");
                }
                let _ = writeln!(out, "  | _ => cases hex\n");
            } else {
                let _ = writeln!(out, "  cases __fr with");
                let _ = writeln!(out, "  | _ =>");
                let _ = writeln!(out, "    try (dsimp only at hex)");
                emit_leaf(out, "    ", false);
                let _ = writeln!(out);
            }
        } else {
            let _ = writeln!(out, "  cases __fr with");
            let _ = writeln!(out, "  | _ =>");
            let _ = writeln!(out, "    try (dsimp only at hex)");
            let _ = writeln!(out, "    repeat (any_goals split at hex)");
            emit_leaf(out, "    ", false);
            let _ = writeln!(out);
        }
    }

    let _ = writeln!(
        out,
        "/-- Theorem 3 (TV Soundness / Backward Simulation): every Ok step of the parsed {} code is a valid `Step`. -/\n\
         theorem tv_execStep_sound (cm cm' : TvConcreteMachine) (inp : TvInput) (m : Machine)\n\
         \x20   (href : TvRefines cm m)\n\
         \x20   (hex : tvExecStep cm inp = TvStepResult.Ok cm') :\n\
         \x20   tvWfMachine cm' ∧ Step m (tvAbsMachine cm') := by",
        extracted.language.pascal_name()
    );
    if tv_inputs.is_empty() {
        let _ = writeln!(out, "  cases inp; simp [tvExecStep] at hex\n");
    } else {
        let _ = writeln!(out, "  cases inp with");
        for (ii, lname) in &sound_lemmas {
            let inp = &tv_inputs[*ii];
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
            let _ = writeln!(
                out,
                "  | {}{pat_args} => exact {lname} cm cm' m{pat_args} href hex",
                inp.input_name
            );
        }
        let _ = writeln!(out);
    }

    // 4. `tv_execStep_complete` (Forward Simulation / Completeness of parsed target code!)
    let _ = writeln!(
        out,
        "/-- Theorem 4 (TV Completeness / Forward Simulation): every abstract `Step` is matched by the parsed {} code. -/\n\
         theorem tv_execStep_complete (cm : TvConcreteMachine) (m m' : Machine)\n\
         \x20   (href : TvRefines cm m) (hstep : Step m m') :\n\
         \x20   ∃ inp cm', tvExecStep cm inp = TvStepResult.Ok cm' ∧ TvRefines cm' m' := by",
        extracted.language.pascal_name()
    );
    let _ = writeln!(out, "  rcases href with ⟨hwf, rfl⟩");
    let _ = writeln!(out, "  rcases cm with ⟨__cs, __fr⟩");
    let _ = writeln!(out, "  cases hstep with");

    // Reverse lookup: ctor_idx -> &TvInputSpec
    let mut ctor_to_inp: BTreeMap<usize, &TvInputSpec> = BTreeMap::new();
    for inp in tv_inputs {
        for &ci in &inp.ctor_indices {
            ctor_to_inp.insert(ci, inp);
        }
    }

    for (ci, c) in ctors.iter().enumerate() {
        let Some(inp) = ctor_to_inp.get(&ci) else {
            continue;
        };
        let mut pat_binders: Vec<String> = Vec::new();
        for (n, _) in &c.binders {
            if n == &c.src_state_var {
                pat_binders.push("_".to_string());
            } else {
                pat_binders.push(n.clone());
            }
        }
        for pi in 0..c.premises.len() {
            pat_binders.push(format!("hprem_{pi}"));
        }
        let inp_args: String = inp
            .input_binders
            .iter()
            .map(|(n, _)| format!(" {n}"))
            .collect();
        let pat_str = if pat_binders.is_empty() {
            String::new()
        } else {
            format!(" {}", pat_binders.join(" "))
        };
        let _ = writeln!(out, "  | {}{pat_str} =>", c.name);
        let _ = writeln!(
            out,
            "    refine ⟨TvInput.{}{inp_args}, ?_⟩",
            inp.input_name
        );
        let _ = writeln!(out, "    dsimp only [tvExecStep]");
        if let TvInputKind::QuorumBranch {
            cp_label,
            branch_idx,
            outcome_tag,
        } = &inp.kind
        {
            let q_ctx = ir
                .all_checkpoints()
                .into_iter()
                .find(|(_, cp)| &cp.label == cp_label)
                .and_then(|(_, cp)| {
                    let n = cp.quorum.as_ref()?.branches.len();
                    let qa = extracted
                        .quorum_arms
                        .iter()
                        .find(|q| &q.checkpoint_label == cp_label)?;
                    Some((n, qa.required_k))
                });
            if let Some((n_branches, k_req)) = q_ctx {
                if outcome_tag == "cancel1" {
                    let _ = writeln!(
                        out,
                        "    rw [ite_eq_left_of_eq_true _ _ (eq_true hprem_0)]\n\
                         \x20   refine ⟨_, rfl, ?_⟩; simp_all [{simp_csv}]"
                    );
                } else {
                    let new_status = match outcome_tag.as_str() {
                        "ok" => "QStatus.Ok",
                        "rej" => "QStatus.Rejected",
                        _ => "QStatus.Ambiguous",
                    };
                    let q_expr = |j: usize| -> String {
                        if j == *branch_idx {
                            new_status.to_string()
                        } else {
                            format!("q_{j}")
                        }
                    };
                    let ok_cnt_expr = (0..n_branches)
                        .map(|j| format!("(if {} == QStatus.Ok then 1 else 0)", q_expr(j)))
                        .collect::<Vec<_>>()
                        .join(" + ");
                    let pend_cnt_expr = (0..n_branches)
                        .map(|j| format!("(if {} == QStatus.Pending then 1 else 0)", q_expr(j)))
                        .collect::<Vec<_>>()
                        .join(" + ");
                    let amb_cnt_expr = (0..n_branches)
                        .map(|j| format!("(if {} == QStatus.Ambiguous then 1 else 0)", q_expr(j)))
                        .collect::<Vec<_>>()
                        .join(" + ");
                    let _ = writeln!(out, "    rw [ite_eq_left_of_eq_true _ _ (eq_true hprem_0)]");
                    let arith_tac = "by first | omega | (try simp_all; try omega; try grind)";
                    if c.name.contains("_met_") {
                        let _ = writeln!(
                            out,
                            "    rw [ite_eq_left_of_eq_true _ _ (eq_true (show ({ok_cnt_expr}) ≥ {k_req} {arith_tac}))]"
                        );
                    } else if c.name.contains("_failamb_") {
                        let _ = writeln!(
                            out,
                            "    rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬(({ok_cnt_expr}) ≥ {k_req}) {arith_tac}))]\n\
                             \x20   rw [ite_eq_left_of_eq_true _ _ (eq_true (show ({ok_cnt_expr}) + ({pend_cnt_expr}) < {k_req} {arith_tac}))]\n\
                             \x20   rw [ite_eq_left_of_eq_true _ _ (eq_true (show ({amb_cnt_expr}) > 0 {arith_tac}))]"
                        );
                    } else if c.name.contains("_failrej_") {
                        let _ = writeln!(
                            out,
                            "    rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬(({ok_cnt_expr}) ≥ {k_req}) {arith_tac}))]\n\
                             \x20   rw [ite_eq_left_of_eq_true _ _ (eq_true (show ({ok_cnt_expr}) + ({pend_cnt_expr}) < {k_req} {arith_tac}))]\n\
                             \x20   rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬(({amb_cnt_expr}) > 0) {arith_tac}))]"
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "    rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬(({ok_cnt_expr}) ≥ {k_req}) {arith_tac}))]\n\
                             \x20   rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬(({ok_cnt_expr}) + ({pend_cnt_expr}) < {k_req}) {arith_tac}))]"
                        );
                    }
                    let _ = writeln!(
                        out,
                        "    repeat (any_goals split)\n\
                         \x20   all_goals solve\n\
                         \x20   | (refine ⟨_, rfl, ?_⟩; (try simp_all [{simp_csv}]); (try omega); (try grind))\n\
                         \x20   | (exfalso; (try simp only [{simp_csv}] at *); (try omega); (try grind))"
                    );
                }
            } else {
                let _ = writeln!(
                    out,
                    "    refine ⟨_, rfl, ?_⟩; (try simp_all [{simp_csv}]); (try omega); (try grind)"
                );
            }
        } else {
            let _ = writeln!(
                out,
                "    repeat (any_goals split)\n\
                 \x20   all_goals solve\n\
                 \x20   | (refine ⟨_, rfl, ?_⟩; (try simp_all [{simp_csv}]); (try omega); (try grind))\n\
                 \x20   | (exfalso; (try simp only [{simp_csv}] at *); (try omega); (try grind))"
            );
        }
    }
    let _ = writeln!(out);

    // 5. `tv_compiled_exec_safety` (End-to-End Safety Transfer to ACTUAL parsed target code!)
    let _ = writeln!(
        out,
        "private theorem tv_runExec_preserves (inputs : List TvInput) :\n\
         \x20   ∀ cm m, TvRefines cm m → Reachable m →\n\
         \x20     let cm' := tvRunExec cm inputs\n\
         \x20     tvWfMachine cm' ∧ Reachable (tvAbsMachine cm') := by\n\
         \x20 induction inputs with\n\
         \x20 | nil =>\n\
         \x20   intro cm m href hreach\n\
         \x20   rcases href with ⟨hwf, rfl⟩\n\
         \x20   exact ⟨hwf, hreach⟩\n\
         \x20 | cons inp rest ih =>\n\
         \x20   intro cm m href hreach\n\
         \x20   dsimp only [tvRunExec]\n\
         \x20   cases hstep : tvExecStep cm inp with\n\
         \x20   | Ok cm1 =>\n\
         \x20     have ⟨hwf1, hst⟩ := tv_execStep_sound cm cm1 inp m href hstep\n\
         \x20     exact ih cm1 (tvAbsMachine cm1) ⟨hwf1, rfl⟩ (Reachable.step hreach hst)\n\
         \x20   | Rejected _ =>\n\
         \x20     exact ih cm m href hreach\n\n\
         /-- Theorem 5 (End-to-End Real-Source Translation-Validation Safety Transfer):\n\
         \x20   For ANY arbitrary input stream `inputs : List TvInput`, executing the ACTUAL parsed\n\
         \x20   {} target code preserves `wf` and EVERY unbounded safety invariant `SafetyInv`! -/\n\
         theorem tv_compiled_exec_safety (inputs : List TvInput) :\n\
         \x20   ∃ cm0, tvInitialMachine = some cm0 ∧\n\
         \x20     let cm := tvRunExec cm0 inputs\n\
         \x20     tvWfMachine cm ∧ SafetyInv (tvAbsMachine cm) := by\n\
         \x20 rcases tv_init_refines with ⟨cm0, hinit, href0⟩\n\
         \x20 refine ⟨cm0, hinit, ?_⟩\n\
         \x20 have ⟨hwf, hreach⟩ := tv_runExec_preserves inputs cm0 initialMachine href0 Reachable.init\n\
         \x20 exact ⟨hwf, unbounded_safety _ hreach⟩\n",
        extracted.language.pascal_name()
    );
}
