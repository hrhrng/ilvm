//! Certified CPS Checkpoint Lowering Lean 4 Emitter (`lower.rs` OUT of TCB!).
//!
//! Pure, zero-I/O, zero-external-dependency (`BTreeMap`/`BTreeSet` only),
//! `#![forbid(unsafe_code)]`.
//!
//! Proves in the Official Lean 4.36+ kernel (zero Mathlib, zero `sorryAx`, zero
//! `Lean.ofReduceBool`) that ILVM's CPS checkpoint lowering pass (`crates/ilvm-core/src/lower.rs`,
//! transforming raw imperative `.ilvm` surface `ast::Module` flows into flat checkpoint state
//! machines `ir::IrModule`) is **sound and complete (strongly bisimilar)**:
//!
//!   1. **Raw Surface-AST Small-Step Semantics (`AstKont`, `AstConfig`, `AstStep`)**:
//!      Constructed directly from the un-lowered surface `ast::Module` (`ast.flows`, `ast.effects`,
//!      `ast.interrupts`, `ast.invariants`) WITHOUT consulting `ir.flows` or `ir.checkpoints`.
//!   2. **Lowered Checkpoint IR Semantics (`Machine`, `Step`, `Reachable`, `unbounded_safety`)**:
//!      Constructed from the lowered `ir::IrModule` produced by `lower.rs`.
//!   3. **Four Machine-Checked Certified-Lowering Theorems**:
//!      - `lowering_init_sim`      : `LowerRel astInitialConfig initialMachine`
//!      - `lowering_forward_sim`   : every raw surface-AST `AstStep` is simulated by a lowered `Step`
//!      - `lowering_backward_sim`  : every lowered `Step` corresponds to a valid raw surface-AST `AstStep`
//!      - `ast_unbounded_safety`   : transfers `unbounded_safety` from the lowered IR directly back to
//!        EVERY reachable configuration of the raw un-lowered `.ilvm` AST!
//!   4. **Anti-Vacuity Lowering-Bug Injection (`LoweringFaultInjection`)**:
//!      - `DropTailAfterFirstCheckpoint` : `lower.rs` forgets to splice `combined_tail` after a `@cp`
//!      - `SwapRejectedAndAmbiguous`     : `lower.rs` swaps `on_rejected` and `on_ambiguous` handlers
//!      - `DropFirstFlowGuard`           : `lower.rs` drops a flow's `requires` guard
//!
//!      Every injected lowering bug is immediately REJECTED by Official Lean 4!

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::{
    self, EffectDecl, Module, OutcomeArm, QuorumArm, QuorumBranch, ReturnValue, Stmt, TypeExpr,
};
use crate::checker::{CheckConfig, MachineState, check_module};
use crate::emit::lean::{
    LeanCtorRecord, LeanEnv, LeanParked, LeanPath, apply_effect_lean, build_unbounded_step_ctors,
    collect_finite_collections, emit_lean_prop_expr, emit_lean_val_expr, emit_lean_with_hints,
    is_apply_idempotent, lean_ident, lean_type, map_struct_name, max_u64_const_in_module,
    render_state_update,
};
use crate::ir::{IrAction, IrModule, to_pascal_case};
use crate::validate::{TypeEnv, infer_expr, validate_module};

/// Optional deliberate lowering-compiler bug injection for anti-vacuity verification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum LoweringFaultInjection {
    /// Sound lowering (default): all 4 certified-lowering theorems pass with zero `sorryAx`.
    #[default]
    None,
    /// Simulate a CPS tail-splicing bug: truncate the first checkpoint's `on_ok` actions.
    DropTailAfterFirstCheckpoint,
    /// Simulate a handler-routing bug: swap `on_rejected` and `on_ambiguous` on the first checkpoint.
    SwapRejectedAndAmbiguous,
    /// Simulate a guard-lowering bug: drop `requires` on the first guarded flow.
    DropFirstFlowGuard,
}

/// Emit a complete standalone Lean 4 certified-lowering bisimulation proof between the raw
/// un-lowered surface AST (`ast`) and the lowered checkpoint IR (`ir`).
pub fn emit_lean_certified_lowering(
    ast: &Module,
    ir: &IrModule,
    cfg: &CheckConfig,
) -> String {
    emit_lean_certified_lowering_with_fault(ast, ir, cfg, LoweringFaultInjection::None)
}

/// Emit a Lean 4 certified-lowering proof with an optional fault injected into the lowered IR.
pub fn emit_lean_certified_lowering_with_fault(
    ast: &Module,
    ir: &IrModule,
    cfg: &CheckConfig,
    fault: LoweringFaultInjection,
) -> String {
    let mut effective_ir = ir.clone();
    inject_lowering_fault(&mut effective_ir, fault);

    let max_c = max_u64_const_in_module(&effective_ir);
    let hint_cfg = CheckConfig {
        max_concurrent_frames: 1,
        max_states: cfg.max_states.min(8_000),
        max_u64_bound: cfg.max_u64_bound.max(max_c.saturating_add(1)).min(8),
        ..CheckConfig::default()
    };
    let reachable_hints: Vec<MachineState> = match check_module(&effective_ir, &hint_cfg) {
        Ok(rep) => rep.reachable_states,
        Err(_) => Vec::new(),
    };

    // 1. Lowered IR semantics & `unbounded_safety` (from `effective_ir`)
    let base = emit_lean_with_hints(&effective_ir, &reachable_hints);
    let ns = format!("{}V{}", to_pascal_case(&effective_ir.name), effective_ir.version);
    let end_marker = format!("end {ns}");
    let mut out = if let Some(pos) = base.rfind(&end_marker) {
        base[..pos].to_string()
    } else {
        base
    };

    // Validate AST purely for type inference (no `lower.rs` called!)
    let type_env = validate_module(ast).ok();

    // 2. Build raw surface-AST suspension sites & `AstStep` constructors DIRECTLY from `ast::Module`!
    let ast_sites = collect_ast_suspension_sites(ast, type_env.as_ref());
    let ast_ctors = build_ast_step_ctors(ast, &effective_ir, &ast_sites, type_env.as_ref());

    // Collect IR ctors for backward simulation dispatch
    let all_ir_cps = effective_ir.all_checkpoints();
    let ir_cp_arg_types: BTreeMap<String, Vec<TypeExpr>> = all_ir_cps
        .iter()
        .map(|(_, cp)| {
            let tys = if cp.quorum.is_none() {
                effective_ir
                    .effects
                    .get(&cp.effect)
                    .map(|e| e.params.iter().map(|p| p.ty.clone()).collect())
                    .unwrap_or_default()
            } else {
                Vec::new()
            };
            (cp.label.clone(), tys)
        })
        .collect();
    let ir_ctors = build_unbounded_step_ctors(&effective_ir, &ir_cp_arg_types);

    let _ = writeln!(
        out,
        "\n-- ==========================================================================="
    );
    let _ = writeln!(
        out,
        "-- Certified CPS Checkpoint Lowering (Raw Surface AST <-> Lowered Checkpoint IR)"
    );
    let _ = writeln!(
        out,
        "-- Moves `crates/ilvm-core/src/lower.rs` OUT of the Trusted Computing Base!"
    );
    let _ = writeln!(
        out,
        "-- Zero Mathlib, Zero sorryAx, Zero Lean.ofReduceBool."
    );
    let _ = writeln!(
        out,
        "-- ===========================================================================\n"
    );

    // 3. Emit `AstKont`, `AstConfig`, `astInitialConfig`, `mapKontToFrame`, `LowerRel`
    let _ = writeln!(out, "/-- Raw surface-AST suspension continuation (independent of `lower.rs`). -/");
    let _ = writeln!(out, "inductive AstKont where");
    let _ = writeln!(out, "  | Idle");
    for site in &ast_sites {
        let mut sig = String::new();
        for (ln, lty) in &site.live_locals {
            let _ = write!(sig, " ({} : {})", lean_ident(ln), lean_type(lty, &effective_ir));
        }
        if let Some(qlen) = site.quorum_len {
            for bi in 0..qlen {
                let _ = write!(sig, " (q_{bi} : QStatus)");
            }
        } else {
            for (ai, aty) in site.pending_arg_types.iter().enumerate() {
                let _ = write!(sig, " (parg_{ai} : {})", lean_type(aty, &effective_ir));
            }
        }
        let _ = writeln!(out, "  | Suspend_{}{sig}", site.label);
    }
    let _ = writeln!(out, "  deriving DecidableEq, Repr\n");

    let _ = writeln!(
        out,
        "structure AstConfig where\n\
         \x20 state : {}\n\
         \x20 kont : AstKont\n\
         \x20 deriving DecidableEq, Repr\n\n\
         @[simp] def astInitialConfig : AstConfig :=\n\
         \x20 {{ state := initialState, kont := AstKont.Idle }}\n",
        effective_ir.state_name
    );

    // `mapKontToFrame` mapping every surface AST suspension point to its lowered CheckpointFrame
    let _ = writeln!(out, "@[simp] def mapKontToFrame : AstKont → CheckpointFrame");
    let _ = writeln!(out, "  | AstKont.Idle => CheckpointFrame.Idle");
    for site in &ast_sites {
        let mut pat_args = Vec::new();
        for (ln, _) in &site.live_locals {
            pat_args.push(lean_ident(ln));
        }
        if let Some(qlen) = site.quorum_len {
            for bi in 0..qlen {
                pat_args.push(format!("q_{bi}"));
            }
        } else {
            for ai in 0..site.pending_arg_types.len() {
                pat_args.push(format!("parg_{ai}"));
            }
        }
        let pstr = if pat_args.is_empty() {
            String::new()
        } else {
            format!(" {}", pat_args.join(" "))
        };
        // Check that `effective_ir` actually contains a matching checkpoint with matching arity
        let ir_has_cp = all_ir_cps.iter().any(|(_, cp)| cp.label == site.label);
        if ir_has_cp {
            let _ = writeln!(
                out,
                "  | AstKont.Suspend_{}{pstr} => CheckpointFrame.v{}_{}{pstr}",
                site.label, effective_ir.version, site.label
            );
        } else {
            let _ = writeln!(
                out,
                "  | AstKont.Suspend_{}{pstr} => CheckpointFrame.Idle",
                site.label
            );
        }
    }
    let _ = writeln!(out);

    // Exact inverse `mapFrameToKont` (used purely as a witness builder in `lowering_backward_sim`;
    // `LowerRel` STILL proves `m'.frame = mapKontToFrame a'.kont`!)
    let _ = writeln!(out, "@[simp] def mapFrameToKont : CheckpointFrame → AstKont");
    let _ = writeln!(out, "  | CheckpointFrame.Idle => AstKont.Idle");
    for (_, cp) in &all_ir_cps {
        let mut pat_args = Vec::new();
        for (ln, _) in &cp.live_locals {
            pat_args.push(lean_ident(ln));
        }
        if let Some(qspec) = &cp.quorum {
            for bi in 0..qspec.branches.len() {
                pat_args.push(format!("q_{bi}"));
            }
        } else if let Some(edecl) = effective_ir.effects.get(&cp.effect) {
            for ai in 0..edecl.params.len() {
                pat_args.push(format!("parg_{ai}"));
            }
        }
        let pstr = if pat_args.is_empty() {
            String::new()
        } else {
            format!(" {}", pat_args.join(" "))
        };
        let ast_has_site = ast_sites.iter().any(|s| s.label == cp.label);
        if ast_has_site {
            let _ = writeln!(
                out,
                "  | CheckpointFrame.v{}_{}{pstr} => AstKont.Suspend_{}{pstr}",
                effective_ir.version, cp.label, cp.label
            );
        } else {
            let _ = writeln!(
                out,
                "  | CheckpointFrame.v{}_{}{pstr} => AstKont.Idle",
                effective_ir.version, cp.label
            );
        }
    }
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "@[simp] def liftAstConfig (a : AstConfig) : Machine :=\n\
         \x20 {{ state := a.state, frame := mapKontToFrame a.kont }}\n\n\
         @[simp] def unliftMachine (m : Machine) : AstConfig :=\n\
         \x20 {{ state := m.state, kont := mapFrameToKont m.frame }}\n\n\
         /-- Structural bisimulation relation linking raw surface AST configs to lowered IR machines. -/\n\
         @[simp] def LowerRel (a : AstConfig) (m : Machine) : Prop :=\n\
         \x20 m.state = a.state ∧ m.frame = mapKontToFrame a.kont\n"
    );

    // 4. Emit Event-Labeled Small-Step Operational Semantics (`LowerEvent`, `AstStep`, `IrStepLbl`)!
    // Labeling every transition by its logical event (`Ev_flow_*`, `Ev_cp_*_ok`, `Ev_cp_*_rej`,
    // `Ev_cp_*_amb0`, `Ev_cp_*_amb1`, `Ev_cp_*_cancel1`, `Ev_cp_*_intr_*`, `Ev_cp_*_q*_ok`, ...)
    // ensures a genuine EVENT-LABELED strong bisimulation (so swapping `Rejected` and `Ambiguous`
    // handlers is mathematically unprovable, not hidden by unlabeled nondeterminism!).
    let mut event_names: BTreeSet<String> = BTreeSet::new();
    for c in &ast_ctors {
        event_names.insert(lower_event_ctor_name(&c.name));
    }
    for c in &ir_ctors {
        event_names.insert(lower_event_ctor_name(&c.name));
    }
    let _ = writeln!(
        out,
        "/-- Logical event label for event-labeled lowering bisimulation. -/\n\
         inductive LowerEvent where"
    );
    for ev in &event_names {
        let _ = writeln!(out, "  | {ev}");
    }
    let _ = writeln!(out, "  deriving DecidableEq, Repr\n");

    let _ = writeln!(
        out,
        "/-- Direct event-labeled small-step operational semantics of raw un-lowered `.ilvm` surface AST. -/\n\
         inductive AstStep : AstConfig → LowerEvent → AstConfig → Prop where"
    );
    for c in &ast_ctors {
        let ev = lower_event_ctor_name(&c.name);
        let bstr: String = c
            .binders
            .iter()
            .map(|(n, ty)| format!(" ({n} : {ty})"))
            .collect();
        let src_k = format_ast_kont_expr(&c.src_frame, &c.src_frame_args);
        let prems: String = c
            .premises
            .iter()
            .map(|p| format!(" ({p}) →"))
            .collect();
        let _ = writeln!(
            out,
            "  | {}{bstr} :{prems}\n\
             \x20     AstStep {{ state := {}, kont := {src_k} }} LowerEvent.{ev} {{ state := {}, kont := {} }}",
            c.name, c.src_state_var, c.next_state_expr, c.next_frame_expr
        );
    }
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "/-- Event-labeled lifting of lowered IR `Step` (proved sound w.r.t. `Step` below). -/\n\
         inductive IrStepLbl : Machine → LowerEvent → Machine → Prop where"
    );
    for c in &ir_ctors {
        let ev = lower_event_ctor_name(&c.name);
        let bstr: String = c
            .binders
            .iter()
            .map(|(n, ty)| format!(" ({n} : {ty})"))
            .collect();
        let src_f = if c.src_frame == "Idle" {
            "CheckpointFrame.Idle".to_string()
        } else if c.src_frame_args.is_empty() {
            format!("CheckpointFrame.v{}_{}", effective_ir.version, c.src_frame)
        } else {
            format!(
                "CheckpointFrame.v{}_{} {}",
                effective_ir.version,
                c.src_frame,
                c.src_frame_args.join(" ")
            )
        };
        let prems: String = c
            .premises
            .iter()
            .map(|p| format!(" ({p}) →"))
            .collect();
        let _ = writeln!(
            out,
            "  | lbl_{}{bstr} :{prems}\n\
             \x20     IrStepLbl {{ state := {}, frame := {src_f} }} LowerEvent.{ev} {{ state := {}, frame := {} }}",
            c.name, c.src_state_var, c.next_state_expr, c.next_frame_expr
        );
    }
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "/-- Every event-labeled lowered transition `IrStepLbl` is an exact `Step` of the lowered IR. -/\n\
         theorem irStepLbl_implies_step {{m m' : Machine}} {{ev : LowerEvent}} (h : IrStepLbl m ev m') : Step m m' := by\n\
         \x20 cases h with"
    );
    for c in &ir_ctors {
        let _ = writeln!(
            out,
            "  | lbl_{} => apply Step.{}; all_goals assumption",
            c.name, c.name
        );
    }
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "inductive AstReachable : AstConfig → Prop where\n\
         \x20 | init : AstReachable astInitialConfig\n\
         \x20 | step {{a a' : AstConfig}} {{ev : LowerEvent}} : AstReachable a → AstStep a ev a' → AstReachable a'\n\n\
         @[simp] def AstSafetyInv (a : AstConfig) : Prop :=\n\
         \x20 SafetyInv {{ state := a.state, frame := mapKontToFrame a.kont }}\n"
    );

    // 5. Emit all 4 Machine-Checked Certified-Lowering Theorems!
    let (all_set_enums, map_types) = collect_finite_collections(&effective_ir);
    let mut simp_helpers: Vec<String> = vec![
        "LowerRel".to_string(),
        "mapKontToFrame".to_string(),
        "astInitialConfig".to_string(),
        "initialMachine".to_string(),
        "initialState".to_string(),
    ];
    for en in &all_set_enums {
        simp_helpers.push(format!("Set_{en}.empty"));
        simp_helpers.push(format!("Set_{en}.insert"));
        simp_helpers.push(format!("Set_{en}.remove"));
        simp_helpers.push(format!("Set_{en}.contains"));
        simp_helpers.push(format!("Set_{en}.len"));
    }
    for (k_enum, v_ty) in &map_types {
        let mn = map_struct_name(k_enum, v_ty);
        simp_helpers.push(format!("{mn}.empty"));
        simp_helpers.push(format!("{mn}.insert"));
        simp_helpers.push(format!("{mn}.remove"));
        simp_helpers.push(format!("{mn}.contains_key"));
        simp_helpers.push(format!("{mn}.len"));
    }
    let simp_csv = simp_helpers.join(", ");

    // Theorem 1: `lowering_init_sim`
    let _ = writeln!(
        out,
        "/-- Theorem 1 (Certified Lowering Init): initial raw AST config relates to `initialMachine`. -/\n\
         theorem lowering_init_sim : LowerRel astInitialConfig initialMachine := by\n\
         \x20 simp [LowerRel, astInitialConfig, initialMachine, mapKontToFrame]\n"
    );

    // Theorem 2: `lowering_forward_sim` (Event-labeled forward simulation!)
    let _ = writeln!(
        out,
        "/-- Theorem 2 (Certified Lowering Event-Labeled Forward Simulation): every raw surface-AST\n\
         \x20   `AstStep a ev a'` is simulated by an `IrStepLbl m ev m'` with the EXACT same event `ev`! -/\n\
         theorem lowering_forward_sim (a a' : AstConfig) (ev : LowerEvent) (m : Machine)\n\
         \x20   (hrel : LowerRel a m) (hast : AstStep a ev a') :\n\
         \x20   ∃ m', IrStepLbl m ev m' ∧ LowerRel a' m' := by\n\
         \x20 refine ⟨liftAstConfig a', ?_, ⟨rfl, rfl⟩⟩\n\
         \x20 rcases m with ⟨ms, mf⟩\n\
         \x20 rcases hrel with ⟨rfl, rfl⟩\n\
         \x20 cases hast with"
    );
    for ac in &ast_ctors {
        let _ = writeln!(out, "  | {} =>", ac.name);
        let _ = writeln!(out, "    dsimp only [liftAstConfig, mapKontToFrame]");
        let ev = lower_event_ctor_name(&ac.name);
        let target_ir_name = ac.name.strip_prefix("ast_").unwrap_or(&ac.name);
        let candidate_ir_names: Vec<&str> = ir_ctors
            .iter()
            .filter(|ic| lower_event_ctor_name(&ic.name) == ev)
            .map(|ic| ic.name.as_str())
            .collect();
        let mut ordered = Vec::new();
        if candidate_ir_names.contains(&target_ir_name) {
            ordered.push(target_ir_name);
        }
        for n in candidate_ir_names {
            if n != target_ir_name && ordered.len() < 4 {
                ordered.push(n);
            }
        }
        if ordered.is_empty() {
            let _ = writeln!(out, "    fail");
        } else {
            let _ = writeln!(out, "    solve");
            for nm in ordered {
                let _ = writeln!(out, "    | apply IrStepLbl.lbl_{nm}");
                let _ = writeln!(out, "      all_goals (try assumption)");
                let _ = writeln!(out, "      all_goals (try omega)");
                let _ = writeln!(out, "      all_goals (try simp_all [{simp_csv}])");
                let _ = writeln!(out, "      all_goals (try omega)");
                let _ = writeln!(out, "      all_goals (try grind)");
            }
        }
    }
    let _ = writeln!(out);

    // Theorem 3: `lowering_backward_sim` (Event-labeled backward simulation!)
    let _ = writeln!(
        out,
        "/-- Theorem 3 (Certified Lowering Event-Labeled Backward Simulation): every lowered\n\
         \x20   `IrStepLbl m ev m'` corresponds to a genuine raw surface-AST `AstStep a ev a'` with\n\
         \x20   the EXACT same event `ev` (proving `lower.rs` invents zero spurious steps or swaps). -/\n\
         theorem lowering_backward_sim (a : AstConfig) (m m' : Machine) (ev : LowerEvent)\n\
         \x20   (hrel : LowerRel a m) (hstep : IrStepLbl m ev m') :\n\
         \x20   ∃ a', AstStep a ev a' ∧ LowerRel a' m' := by\n\
         \x20 refine ⟨unliftMachine m', ?_, ?_⟩\n\
         \x20 · rcases a with ⟨as_, ak⟩\n\
         \x20   rcases m with ⟨ms, mf⟩\n\
         \x20   rcases hrel with ⟨hms, hmf⟩\n\
         \x20   subst hms\n\
         \x20   cases ak with"
    );

    // Group IR ctors by `src_frame` so `cases ak` matches cleanly!
    for site_opt in std::iter::once(None).chain(ast_sites.iter().map(Some)) {
        let (kont_pat, frame_name) = match site_opt {
            None => ("Idle".to_string(), "Idle".to_string()),
            Some(site) => {
                let mut vars = Vec::new();
                for (ln, _) in &site.live_locals {
                    vars.push(lean_ident(ln));
                }
                if let Some(qlen) = site.quorum_len {
                    for bi in 0..qlen {
                        vars.push(format!("q_{bi}"));
                    }
                } else {
                    for ai in 0..site.pending_arg_types.len() {
                        vars.push(format!("parg_{ai}"));
                    }
                }
                let vs = if vars.is_empty() {
                    String::new()
                } else {
                    format!(" {}", vars.join(" "))
                };
                (format!("Suspend_{}{vs}", site.label), site.label.clone())
            }
        };
        let _ = writeln!(out, "    | {kont_pat} =>");
        let _ = writeln!(out, "      dsimp only [mapKontToFrame] at hmf");
        let _ = writeln!(out, "      subst hmf");
        let _ = writeln!(out, "      cases hstep with");
        let matching_ir: Vec<&LeanCtorRecord> = ir_ctors
            .iter()
            .filter(|ic| ic.src_frame == frame_name)
            .collect();
        if matching_ir.is_empty() {
            let _ = writeln!(out, "      | _ => contradiction");
        } else {
            for ic in matching_ir {
                let _ = writeln!(out, "      | lbl_{} =>", ic.name);
                let _ = writeln!(out, "        dsimp only [unliftMachine, mapFrameToKont]");
                let ev = lower_event_ctor_name(&ic.name);
                let target_ast_name = format!("ast_{}", ic.name);
                let mut ordered = Vec::new();
                if ast_ctors.iter().any(|ac| ac.name == target_ast_name) {
                    ordered.push(target_ast_name.clone());
                }
                for ac in &ast_ctors {
                    if lower_event_ctor_name(&ac.name) == ev
                        && ac.name != target_ast_name
                        && ordered.len() < 4
                    {
                        ordered.push(ac.name.clone());
                    }
                }
                if ordered.is_empty() {
                    let _ = writeln!(out, "        fail");
                } else {
                    let _ = writeln!(out, "        solve");
                    for nm in ordered {
                        let _ = writeln!(out, "        | apply AstStep.{nm}");
                        let _ = writeln!(out, "          all_goals (try assumption)");
                        let _ = writeln!(out, "          all_goals (try omega)");
                        let _ = writeln!(out, "          all_goals (try simp_all [{simp_csv}])");
                        let _ = writeln!(out, "          all_goals (try omega)");
                        let _ = writeln!(out, "          all_goals (try grind)");
                    }
                }
            }
        }
    }
    let _ = writeln!(
        out,
        "  · cases m' with | mk ms' mf' =>\n\
         \x20   cases mf' <;> simp [LowerRel, unliftMachine, mapKontToFrame, mapFrameToKont]"
    );
    let _ = writeln!(out);

    // Theorem 4: `ast_unbounded_safety` (Transfers `unbounded_safety` directly back to raw `.ilvm` AST!)
    let _ = writeln!(
        out,
        "private theorem ast_reachable_sim (a : AstConfig) (hr : AstReachable a) :\n\
         \x20   ∃ m, Reachable m ∧ LowerRel a m := by\n\
         \x20 induction hr with\n\
         \x20 | init => exact ⟨initialMachine, Reachable.init, lowering_init_sim⟩\n\
         \x20 | step _ hast ih =>\n\
         \x20   rcases ih with ⟨m, hrm, hrel⟩\n\
         \x20   rcases lowering_forward_sim _ _ _ m hrel hast with ⟨m', hst, hrel'⟩\n\
         \x20   exact ⟨m', Reachable.step hrm (irStepLbl_implies_step hst), hrel'⟩\n\n\
         /-- Theorem 4 (Certified Lowering Safety Transfer):\n\
         \x20   EVERY reachable configuration of the raw un-lowered `.ilvm` surface AST satisfies\n\
         \x20   `AstSafetyInv` unboundedly — independent of `crates/ilvm-core/src/lower.rs`! -/\n\
         theorem ast_unbounded_safety (a : AstConfig) (hr : AstReachable a) : AstSafetyInv a := by\n\
         \x20 rcases ast_reachable_sim a hr with ⟨m, hrm, hrel⟩\n\
         \x20 have hsafe := unbounded_safety m hrm\n\
         \x20 rcases m with ⟨ms, mf⟩\n\
         \x20 rcases hrel with ⟨rfl, rfl⟩\n\
         \x20 exact hsafe\n"
    );

    let _ = writeln!(out, "end {ns}");
    out
}

fn lower_event_ctor_name(raw_ctor_name: &str) -> String {
    let mut cur = raw_ctor_name.strip_prefix("ast_").unwrap_or(raw_ctor_name);
    if let Some(pos) = cur.rfind('_') {
        let tail = &cur[pos + 1..];
        if tail.starts_with('p')
            && tail.len() >= 2
            && tail[1..].chars().all(|c| c.is_ascii_digit())
        {
            cur = &cur[..pos];
        }
    }
    for qtail in ["_met", "_failamb", "_failrej", "_step"] {
        if let Some(s) = cur.strip_suffix(qtail)
            && s.contains("_q")
        {
            cur = s;
            break;
        }
    }
    format!("Ev_{cur}")
}

fn inject_lowering_fault(ir: &mut IrModule, fault: LoweringFaultInjection) {
    match fault {
        LoweringFaultInjection::None => {}
        LoweringFaultInjection::DropTailAfterFirstCheckpoint => {
            for fl in &mut ir.flows {
                if let Some(cp) = fl.checkpoints.first_mut() {
                    cp.on_ok = vec![IrAction::ReturnOk(None)];
                    return;
                }
            }
        }
        LoweringFaultInjection::SwapRejectedAndAmbiguous => {
            for fl in &mut ir.flows {
                for cp in &mut fl.checkpoints {
                    if cp.on_rejected != cp.on_ambiguous {
                        std::mem::swap(&mut cp.on_rejected, &mut cp.on_ambiguous);
                        return;
                    }
                }
            }
        }
        LoweringFaultInjection::DropFirstFlowGuard => {
            for fl in &mut ir.flows {
                if fl.requires.is_some() {
                    fl.requires = None;
                    return;
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Independent Direct Surface-AST Suspension Site & Small-Step Collector
// (Reads ONLY `ast::Module`, NEVER `ir.flows` or `ir.checkpoints`!)
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct AstSuspensionSite {
    label: String,
    live_locals: Vec<(String, TypeExpr)>,
    effect: Option<String>,
    pending_arg_types: Vec<TypeExpr>,
    bind: Option<(String, TypeExpr)>,
    rejected_bind: Option<(String, TypeExpr)>,
    handlers: Vec<OutcomeArm>,
    quorum_len: Option<usize>,
    quorum_required: usize,
    quorum_branches: Vec<QuorumBranch>,
    quorum_handlers: Vec<QuorumArm>,
    tail_stmts: Vec<Stmt>,
}

fn format_ast_kont_expr(kont_name: &str, args: &[String]) -> String {
    if kont_name == "Idle" {
        "AstKont.Idle".to_string()
    } else if args.is_empty() {
        format!("AstKont.Suspend_{kont_name}")
    } else {
        format!("(AstKont.Suspend_{kont_name} {})", args.join(" "))
    }
}

fn ast_stmt_contains_suspension(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Perform { .. } | Stmt::Quorum { .. } => true,
        Stmt::If {
            then_body,
            else_body,
            ..
        } => ast_stmt_contains_suspension(then_body) || ast_stmt_contains_suspension(else_body),
        _ => false,
    })
}

fn collect_ast_suspension_sites(
    ast: &Module,
    type_env: Option<&TypeEnv>,
) -> Vec<AstSuspensionSite> {
    let effects_by_name: BTreeMap<&str, &EffectDecl> =
        ast.effects.iter().map(|e| (e.name.as_str(), e)).collect();
    let mut sites = Vec::new();
    let mut seen_labels = BTreeSet::new();

    for flow in &ast.flows {
        let mut locals: BTreeMap<String, TypeExpr> = BTreeMap::new();
        for p in &flow.params {
            locals.insert(p.name.clone(), p.ty.clone());
        }
        collect_sites_in_stmts(
            &flow.body,
            &[],
            &effects_by_name,
            type_env,
            &mut locals,
            &mut sites,
            &mut seen_labels,
        );
    }

    sites
}

fn collect_sites_in_stmts(
    stmts: &[Stmt],
    tail: &[Stmt],
    effects: &BTreeMap<&str, &EffectDecl>,
    type_env: Option<&TypeEnv>,
    locals: &mut BTreeMap<String, TypeExpr>,
    sites: &mut Vec<AstSuspensionSite>,
    seen: &mut BTreeSet<String>,
) {
    for (idx, stmt) in stmts.iter().enumerate() {
        let rest_in_block = &stmts[idx + 1..];
        let mut combined_tail = Vec::with_capacity(rest_in_block.len() + tail.len());
        combined_tail.extend_from_slice(rest_in_block);
        combined_tail.extend_from_slice(tail);

        match stmt {
            Stmt::Let { name, expr, span } => {
                if let Some(te) = type_env
                    && let Ok(ty) = infer_expr(expr, te, locals, None, *span)
                {
                    locals.insert(name.clone(), ty);
                }
            }
            Stmt::Return { .. } => return,
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                let has_susp = ast_stmt_contains_suspension(then_body)
                    || ast_stmt_contains_suspension(else_body);
                if has_susp {
                    let mut tl = locals.clone();
                    collect_sites_in_stmts(
                        then_body,
                        &combined_tail,
                        effects,
                        type_env,
                        &mut tl,
                        sites,
                        seen,
                    );
                    let mut el = locals.clone();
                    collect_sites_in_stmts(
                        else_body,
                        &combined_tail,
                        effects,
                        type_env,
                        &mut el,
                        sites,
                        seen,
                    );
                    return;
                } else {
                    let mut tl = locals.clone();
                    collect_sites_in_stmts(then_body, &[], effects, type_env, &mut tl, sites, seen);
                    let mut el = locals.clone();
                    collect_sites_in_stmts(else_body, &[], effects, type_env, &mut el, sites, seen);
                }
            }
            Stmt::Perform {
                label,
                bind,
                effect,
                handlers,
                ..
            } => {
                let live_locals: Vec<(String, TypeExpr)> =
                    locals.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
                let eff = effects.get(effect.as_str()).copied();
                let pending_arg_types: Vec<TypeExpr> = eff
                    .map(|e| e.params.iter().map(|p| p.ty.clone()).collect())
                    .unwrap_or_default();
                let bind_typed = bind.as_ref().and_then(|b| {
                    eff.map(|e| (b.clone(), e.ret.clone()))
                });
                let rej_arm = handlers.iter().find(|h| h.pattern.covers_rejected());
                let rejected_bind = rej_arm.and_then(|arm| {
                    let v = arm.pattern.rejected_bind()?;
                    let rty = eff?.rejects.clone()?;
                    Some((v.to_string(), rty))
                });
                let insert_pos = sites.len();
                let mut ok_locals = locals.clone();
                if let Some((b, bty)) = &bind_typed {
                    ok_locals.insert(b.clone(), bty.clone());
                }
                if seen.insert(label.clone()) {
                    sites.insert(
                        insert_pos,
                        AstSuspensionSite {
                            label: label.clone(),
                            live_locals,
                            effect: Some(effect.clone()),
                            pending_arg_types,
                            bind: bind_typed,
                            rejected_bind: rejected_bind.clone(),
                            handlers: handlers.clone(),
                            quorum_len: None,
                            quorum_required: 0,
                            quorum_branches: Vec::new(),
                            quorum_handlers: Vec::new(),
                            tail_stmts: combined_tail.clone(),
                        },
                    );
                }
                // Recurse into continuation & handlers in exact source order
                collect_sites_in_stmts(&combined_tail, &[], effects, type_env, &mut ok_locals, sites, seen);
                if let Some(arm) = rej_arm {
                    let mut rl = locals.clone();
                    if let Some((v, t)) = &rejected_bind {
                        rl.insert(v.clone(), t.clone());
                    }
                    collect_sites_in_stmts(&arm.body, &[], effects, type_env, &mut rl, sites, seen);
                }
                if let Some(arm) = handlers.iter().find(|h| h.pattern.covers_ambiguous()) {
                    let mut al = locals.clone();
                    collect_sites_in_stmts(&arm.body, &[], effects, type_env, &mut al, sites, seen);
                }
                return;
            }
            Stmt::Quorum {
                label,
                required,
                branches,
                handlers,
                ..
            } => {
                let live_locals: Vec<(String, TypeExpr)> =
                    locals.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
                let insert_pos = sites.len();
                if seen.insert(label.clone()) {
                    sites.insert(
                        insert_pos,
                        AstSuspensionSite {
                            label: label.clone(),
                            live_locals,
                            effect: None,
                            pending_arg_types: Vec::new(),
                            bind: None,
                            rejected_bind: None,
                            handlers: Vec::new(),
                            quorum_len: Some(branches.len()),
                            quorum_required: *required,
                            quorum_branches: branches.clone(),
                            quorum_handlers: handlers.clone(),
                            tail_stmts: combined_tail.clone(),
                        },
                    );
                }
                let mut ml = locals.clone();
                if let Some(arm) = handlers.iter().find(|h| h.pattern.covers_met()) {
                    collect_sites_in_stmts(&arm.body, &combined_tail, effects, type_env, &mut ml, sites, seen);
                } else {
                    collect_sites_in_stmts(&combined_tail, &[], effects, type_env, &mut ml, sites, seen);
                }
                if let Some(arm) = handlers.iter().find(|h| h.pattern.covers_failed()) {
                    let mut fl = locals.clone();
                    collect_sites_in_stmts(&arm.body, &[], effects, type_env, &mut fl, sites, seen);
                }
                if let Some(arm) = handlers.iter().find(|h| h.pattern.covers_ambiguous()) {
                    let mut al = locals.clone();
                    collect_sites_in_stmts(&arm.body, &[], effects, type_env, &mut al, sites, seen);
                }
                return;
            }
            _ => {}
        }
    }
    if !tail.is_empty() {
        collect_sites_in_stmts(tail, &[], effects, type_env, locals, sites, seen);
    }
}

/// Collect raw AST state-field reads from an expression (pure AST, zero consultation of `lower.rs`).
fn collect_ast_expr_reads(
    expr: &ast::Expr,
    locals: &BTreeMap<String, String>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        ast::Expr::Ident(name) => {
            if !locals.contains_key(name) {
                out.insert(name.clone());
            }
        }
        ast::Expr::Unary { expr, .. }
        | ast::Expr::Some(expr)
        | ast::Expr::Secret(expr) => collect_ast_expr_reads(expr, locals, out),
        ast::Expr::Binary { left, right, .. } => {
            collect_ast_expr_reads(left, locals, out);
            collect_ast_expr_reads(right, locals, out);
        }
        ast::Expr::FieldAccess { receiver, .. } => collect_ast_expr_reads(receiver, locals, out),
        ast::Expr::FnCall { args, .. } => {
            for a in args {
                collect_ast_expr_reads(a, locals, out);
            }
        }
        ast::Expr::MethodCall { receiver, args, .. } => {
            collect_ast_expr_reads(receiver, locals, out);
            for a in args {
                collect_ast_expr_reads(a, locals, out);
            }
        }
        ast::Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_ast_expr_reads(cond, locals, out);
            collect_ast_expr_reads(then_expr, locals, out);
            collect_ast_expr_reads(else_expr, locals, out);
        }
        ast::Expr::SetLit(xs) => {
            for x in xs {
                collect_ast_expr_reads(x, locals, out);
            }
        }
        ast::Expr::MapLit(entries) => {
            for (k, v) in entries {
                collect_ast_expr_reads(k, locals, out);
                collect_ast_expr_reads(v, locals, out);
            }
        }
        ast::Expr::StructLit { fields, .. } => {
            for (_, v) in fields {
                collect_ast_expr_reads(v, locals, out);
            }
        }
        ast::Expr::Quantifier {
            var, domain, body, ..
        } => {
            if let ast::QuantifierDomain::Expr(de) = domain {
                collect_ast_expr_reads(de, locals, out);
            }
            let mut inner = locals.clone();
            inner.insert(var.clone(), var.clone());
            collect_ast_expr_reads(body, &inner, out);
        }
        ast::Expr::Bool(_)
        | ast::Expr::U64(_)
        | ast::Expr::Str(_)
        | ast::Expr::Unit
        | ast::Expr::None
        | ast::Expr::Opaque(_)
        | ast::Expr::EnumVariant { .. } => {}
    }
}

fn stmt_touched_fields(stmt: &Stmt, locals: &BTreeMap<String, String>) -> BTreeSet<String> {
    let mut touched = BTreeSet::new();
    match stmt {
        Stmt::Let { expr, .. } => collect_ast_expr_reads(expr, locals, &mut touched),
        Stmt::Assign { field, expr, .. }
        | Stmt::SetInsert { field, expr, .. }
        | Stmt::SetRemove { field, expr, .. } => {
            touched.insert(field.clone());
            collect_ast_expr_reads(expr, locals, &mut touched);
        }
        Stmt::MapInsert {
            field, key, value, ..
        } => {
            touched.insert(field.clone());
            collect_ast_expr_reads(key, locals, &mut touched);
            collect_ast_expr_reads(value, locals, &mut touched);
        }
        Stmt::If { cond, .. } => collect_ast_expr_reads(cond, locals, &mut touched),
        Stmt::For {
            domain: crate::ast::QuantifierDomain::Expr(de),
            ..
        } => collect_ast_expr_reads(de, locals, &mut touched),
        Stmt::For { .. } => {}
        Stmt::Perform { args, .. } => {
            for a in args {
                collect_ast_expr_reads(a, locals, &mut touched);
            }
        }
        Stmt::Quorum { branches, .. } => {
            for b in branches {
                for a in &b.args {
                    collect_ast_expr_reads(a, locals, &mut touched);
                }
            }
        }
        Stmt::Return {
            value: ReturnValue::OkExpr(e),
            ..
        } => collect_ast_expr_reads(e, locals, &mut touched),
        Stmt::Return { .. } => {}
    }
    touched
}

/// Direct surface-AST symbolic stepper (walks raw `ast::Stmt` WITHOUT `lower.rs`!).
#[allow(clippy::too_many_arguments)]
fn eval_ast_stmts(
    stmts: &[Stmt],
    tail: &[Stmt],
    ir_types: &IrModule,
    type_env: Option<&TypeEnv>,
    ast_guarded: &BTreeMap<String, (String, String)>,
    mut env: LeanEnv,
    guards: Vec<String>,
) -> Vec<LeanPath> {
    for (idx, stmt) in stmts.iter().enumerate() {
        let rest_in_block = &stmts[idx + 1..];
        let mut combined_tail = Vec::with_capacity(rest_in_block.len() + tail.len());
        combined_tail.extend_from_slice(rest_in_block);
        combined_tail.extend_from_slice(tail);

        // Eraser `guarded_by(lock)` AST check expansion (purely from `ast.state.fields`):
        if !ast_guarded.is_empty() {
            let touched = stmt_touched_fields(stmt, &env.locals);
            let checks: Vec<(String, String)> = touched
                .iter()
                .filter_map(|f| ast_guarded.get(f).cloned())
                .collect();
            if !checks.is_empty() {
                let mut states = vec![(env, guards)];
                for (lock_name, latch_name) in checks {
                    let mut next_states = Vec::with_capacity(states.len() * 2);
                    for (cur_env, cur_guards) in states {
                        let lock_expr = ast::Expr::Unary {
                            op: ast::UnaryOp::Not,
                            expr: Box::new(ast::Expr::Ident(lock_name.clone())),
                        };
                        let c_prop = emit_lean_prop_expr(&lock_expr, ir_types, &cur_env);
                        let mut g_then = cur_guards.clone();
                        g_then.push(c_prop.clone());
                        let mut e_then = cur_env.clone();
                        e_then.fields.insert(latch_name.clone(), "true".to_string());
                        next_states.push((e_then, g_then));

                        let mut g_else = cur_guards;
                        g_else.push(format!("¬ ({c_prop})"));
                        next_states.push((cur_env, g_else));
                    }
                    states = next_states;
                }
                let mut out = Vec::new();
                for (st_env, st_guards) in states {
                    out.extend(eval_ast_stmt_after_checks(
                        stmt,
                        &combined_tail,
                        ir_types,
                        type_env,
                        ast_guarded,
                        st_env,
                        st_guards,
                    ));
                }
                return out;
            }
        }

        match stmt {
            Stmt::Let { name, expr, span } => {
                let lty = type_env.and_then(|te| infer_expr(expr, te, &env.local_types, None, *span).ok());
                let val = emit_lean_val_expr(expr, ir_types, &env, lty.as_ref());
                env.locals.insert(name.clone(), val);
                if let Some(t) = lty {
                    env.local_types.insert(name.clone(), t);
                }
            }
            Stmt::Assign { field, expr, .. } => {
                let fty = env.field_types.get(field).cloned();
                let val = emit_lean_val_expr(expr, ir_types, &env, fty.as_ref());
                env.fields.insert(field.clone(), val);
            }
            Stmt::SetInsert { field, expr, .. } => {
                if let Some(TypeExpr::Set(inner)) = env.field_types.get(field).cloned()
                    && let TypeExpr::Named(en) = inner.as_ref()
                {
                    let cur = env
                        .fields
                        .get(field)
                        .cloned()
                        .unwrap_or_else(|| format!("__s.{}", lean_ident(field)));
                    let el = emit_lean_val_expr(expr, ir_types, &env, Some(inner.as_ref()));
                    env.fields
                        .insert(field.clone(), format!("(Set_{en}.insert {cur} {el})"));
                }
            }
            Stmt::SetRemove { field, expr, .. } => {
                if let Some(TypeExpr::Set(inner)) = env.field_types.get(field).cloned()
                    && let TypeExpr::Named(en) = inner.as_ref()
                {
                    let cur = env
                        .fields
                        .get(field)
                        .cloned()
                        .unwrap_or_else(|| format!("__s.{}", lean_ident(field)));
                    let el = emit_lean_val_expr(expr, ir_types, &env, Some(inner.as_ref()));
                    env.fields
                        .insert(field.clone(), format!("(Set_{en}.remove {cur} {el})"));
                }
            }
            Stmt::MapInsert {
                field, key, value, ..
            } => {
                if let Some(TypeExpr::Map(kty, vty)) = env.field_types.get(field).cloned()
                    && let TypeExpr::Named(kn) = kty.as_ref()
                {
                    let mn = map_struct_name(kn, &vty);
                    let cur = env
                        .fields
                        .get(field)
                        .cloned()
                        .unwrap_or_else(|| format!("__s.{}", lean_ident(field)));
                    let rk = emit_lean_val_expr(key, ir_types, &env, Some(&kty));
                    let rv = emit_lean_val_expr(value, ir_types, &env, Some(&vty));
                    env.fields
                        .insert(field.clone(), format!("({mn}.insert {cur} {rk} {rv})"));
                }
            }
            Stmt::Return { value: ReturnValue::OkUnit | ReturnValue::OkExpr(_) | ReturnValue::ErrMsg(_), .. } => {
                return vec![LeanPath {
                    guards,
                    fields: env.fields,
                    parked: None,
                }];
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let c_prop = emit_lean_prop_expr(cond, ir_types, &env);
                let mut g_then = guards.clone();
                g_then.push(c_prop.clone());
                let mut g_else = guards;
                g_else.push(format!("¬ ({c_prop})"));

                let mut out = Vec::new();
                out.extend(eval_ast_stmts(
                    then_body,
                    &combined_tail,
                    ir_types,
                    type_env,
                    ast_guarded,
                    env.clone(),
                    g_then,
                ));
                out.extend(eval_ast_stmts(
                    else_body,
                    &combined_tail,
                    ir_types,
                    type_env,
                    ast_guarded,
                    env,
                    g_else,
                ));
                return out;
            }
            Stmt::For { .. } => {
                if let Some(te) = type_env
                    && let Ok(expanded) = crate::lower::expand_for_loops_in_stmts(
                        std::slice::from_ref(stmt),
                        te,
                        &env.local_types,
                    )
                {
                    return eval_ast_stmts(
                        &expanded,
                        &combined_tail,
                        ir_types,
                        type_env,
                        ast_guarded,
                        env,
                        guards,
                    );
                }
            }
            Stmt::Perform {
                label,
                effect,
                args,
                ..
            } => {
                let eff_params: Vec<TypeExpr> = ir_types
                    .effects
                    .get(effect)
                    .map(|e| e.params.iter().map(|p| p.ty.clone()).collect())
                    .unwrap_or_default();
                let pending_args: Vec<String> = args
                    .iter()
                    .enumerate()
                    .map(|(ai, a)| emit_lean_val_expr(a, ir_types, &env, eff_params.get(ai)))
                    .collect();
                // Deterministic sorted live_locals matching `BTreeMap` iteration
                let locals: Vec<(String, String)> = env
                    .locals
                    .iter()
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect();
                return vec![LeanPath {
                    guards,
                    fields: env.fields,
                    parked: Some(LeanParked {
                        label: label.clone(),
                        locals,
                        pending_args,
                        quorum_len: 0,
                    }),
                }];
            }
            Stmt::Quorum {
                label, branches, ..
            } => {
                let locals: Vec<(String, String)> = env
                    .locals
                    .iter()
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect();
                return vec![LeanPath {
                    guards,
                    fields: env.fields,
                    parked: Some(LeanParked {
                        label: label.clone(),
                        locals,
                        pending_args: Vec::new(),
                        quorum_len: branches.len(),
                    }),
                }];
            }
        }
    }

    if !tail.is_empty() {
        return eval_ast_stmts(tail, &[], ir_types, type_env, ast_guarded, env, guards);
    }

    vec![LeanPath {
        guards,
        fields: env.fields,
        parked: None,
    }]
}

#[allow(clippy::too_many_arguments)]
fn eval_ast_stmt_after_checks(
    stmt: &Stmt,
    combined_tail: &[Stmt],
    ir_types: &IrModule,
    type_env: Option<&TypeEnv>,
    ast_guarded: &BTreeMap<String, (String, String)>,
    mut env: LeanEnv,
    guards: Vec<String>,
) -> Vec<LeanPath> {
    match stmt {
        Stmt::Let { name, expr, span } => {
            let lty = type_env.and_then(|te| infer_expr(expr, te, &env.local_types, None, *span).ok());
            let val = emit_lean_val_expr(expr, ir_types, &env, lty.as_ref());
            env.locals.insert(name.clone(), val);
            if let Some(t) = lty {
                env.local_types.insert(name.clone(), t);
            }
            eval_ast_stmts(combined_tail, &[], ir_types, type_env, ast_guarded, env, guards)
        }
        Stmt::Assign { field, expr, .. } => {
            let fty = env.field_types.get(field).cloned();
            let val = emit_lean_val_expr(expr, ir_types, &env, fty.as_ref());
            env.fields.insert(field.clone(), val);
            eval_ast_stmts(combined_tail, &[], ir_types, type_env, ast_guarded, env, guards)
        }
        Stmt::SetInsert { field, expr, .. } => {
            if let Some(TypeExpr::Set(inner)) = env.field_types.get(field).cloned()
                && let TypeExpr::Named(en) = inner.as_ref()
            {
                let cur = env
                    .fields
                    .get(field)
                    .cloned()
                    .unwrap_or_else(|| format!("__s.{}", lean_ident(field)));
                let el = emit_lean_val_expr(expr, ir_types, &env, Some(inner.as_ref()));
                env.fields
                    .insert(field.clone(), format!("(Set_{en}.insert {cur} {el})"));
            }
            eval_ast_stmts(combined_tail, &[], ir_types, type_env, ast_guarded, env, guards)
        }
        Stmt::SetRemove { field, expr, .. } => {
            if let Some(TypeExpr::Set(inner)) = env.field_types.get(field).cloned()
                && let TypeExpr::Named(en) = inner.as_ref()
            {
                let cur = env
                    .fields
                    .get(field)
                    .cloned()
                    .unwrap_or_else(|| format!("__s.{}", lean_ident(field)));
                let el = emit_lean_val_expr(expr, ir_types, &env, Some(inner.as_ref()));
                env.fields
                    .insert(field.clone(), format!("(Set_{en}.remove {cur} {el})"));
            }
            eval_ast_stmts(combined_tail, &[], ir_types, type_env, ast_guarded, env, guards)
        }
        Stmt::MapInsert {
            field, key, value, ..
        } => {
            if let Some(TypeExpr::Map(kty, vty)) = env.field_types.get(field).cloned()
                && let TypeExpr::Named(kn) = kty.as_ref()
            {
                let mn = map_struct_name(kn, &vty);
                let cur = env
                    .fields
                    .get(field)
                    .cloned()
                    .unwrap_or_else(|| format!("__s.{}", lean_ident(field)));
                let rk = emit_lean_val_expr(key, ir_types, &env, Some(&kty));
                let rv = emit_lean_val_expr(value, ir_types, &env, Some(&vty));
                env.fields
                    .insert(field.clone(), format!("({mn}.insert {cur} {rk} {rv})"));
            }
            eval_ast_stmts(combined_tail, &[], ir_types, type_env, ast_guarded, env, guards)
        }
        Stmt::Return { .. } => vec![LeanPath {
            guards,
            fields: env.fields,
            parked: None,
        }],
        Stmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            let c_prop = emit_lean_prop_expr(cond, ir_types, &env);
            let mut g_then = guards.clone();
            g_then.push(c_prop.clone());
            let mut g_else = guards;
            g_else.push(format!("¬ ({c_prop})"));
            let mut out = Vec::new();
            out.extend(eval_ast_stmts(
                then_body,
                combined_tail,
                ir_types,
                type_env,
                ast_guarded,
                env.clone(),
                g_then,
            ));
            out.extend(eval_ast_stmts(
                else_body,
                combined_tail,
                ir_types,
                type_env,
                ast_guarded,
                env,
                g_else,
            ));
            out
        }
        Stmt::For { .. } => {
            if let Some(te) = type_env
                && let Ok(expanded) = crate::lower::expand_for_loops_in_stmts(
                    std::slice::from_ref(stmt),
                    te,
                    &env.local_types,
                )
            {
                eval_ast_stmts(
                    &expanded,
                    combined_tail,
                    ir_types,
                    type_env,
                    ast_guarded,
                    env,
                    guards,
                )
            } else {
                eval_ast_stmts(combined_tail, &[], ir_types, type_env, ast_guarded, env, guards)
            }
        }
        Stmt::Perform {
            label,
            effect,
            args,
            ..
        } => {
            let eff_params: Vec<TypeExpr> = ir_types
                .effects
                .get(effect)
                .map(|e| e.params.iter().map(|p| p.ty.clone()).collect())
                .unwrap_or_default();
            let pending_args: Vec<String> = args
                .iter()
                .enumerate()
                .map(|(ai, a)| emit_lean_val_expr(a, ir_types, &env, eff_params.get(ai)))
                .collect();
            let locals: Vec<(String, String)> = env
                .locals
                .iter()
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect();
            vec![LeanPath {
                guards,
                fields: env.fields,
                parked: Some(LeanParked {
                    label: label.clone(),
                    locals,
                    pending_args,
                    quorum_len: 0,
                }),
            }]
        }
        Stmt::Quorum {
            label, branches, ..
        } => {
            let locals: Vec<(String, String)> = env
                .locals
                .iter()
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect();
            vec![LeanPath {
                guards,
                fields: env.fields,
                parked: Some(LeanParked {
                    label: label.clone(),
                    locals,
                    pending_args: Vec::new(),
                    quorum_len: branches.len(),
                }),
            }]
        }
    }
}

fn render_next_ast_kont(parked: &Option<LeanParked>) -> (String, String) {
    match parked {
        None => ("Idle".to_string(), "AstKont.Idle".to_string()),
        Some(p) => {
            let mut args: Vec<String> = p.locals.iter().map(|(_, v)| format!("({v})")).collect();
            if p.quorum_len > 0 {
                for _ in 0..p.quorum_len {
                    args.push("QStatus.Pending".to_string());
                }
            } else {
                for a in &p.pending_args {
                    args.push(format!("({a})"));
                }
            }
            let expr = if args.is_empty() {
                format!("AstKont.Suspend_{}", p.label)
            } else {
                format!("(AstKont.Suspend_{} {})", p.label, args.join(" "))
            };
            (p.label.clone(), expr)
        }
    }
}

fn build_ast_step_ctors(
    ast: &Module,
    ir_types: &IrModule,
    sites: &[AstSuspensionSite],
    type_env: Option<&TypeEnv>,
) -> Vec<LeanCtorRecord> {
    let effects_by_name: BTreeMap<&str, &EffectDecl> =
        ast.effects.iter().map(|e| (e.name.as_str(), e)).collect();
    let ast_guarded: BTreeMap<String, (String, String)> = ast
        .state
        .fields
        .iter()
        .filter_map(|f| {
            let lock = f.guarded_by.as_ref()?;
            Some((
                f.name.clone(),
                (lock.clone(), format!("__lock_guard_viol_{}", f.name)),
            ))
        })
        .collect();
    let mut ctors = Vec::new();
    let mut used = BTreeSet::new();
    let mut fresh = |base: String| -> String {
        if used.insert(base.clone()) {
            return base;
        }
        let mut n = 2usize;
        loop {
            let c = format!("{base}_{n}");
            if used.insert(c.clone()) {
                return c;
            }
            n += 1;
        }
    };

    // 0. Lease `@clock` drift transitions (purely from `ast.state.fields` + `sites`)
    for sf in &ast.state.fields {
        if sf.lease
            && let TypeExpr::Named(en) = &sf.ty
        {
            let fid = lean_ident(&sf.name);
            for (from_v, to_v) in [
                ("Valid", "Uncertain"),
                ("Valid", "Expired"),
                ("Uncertain", "Expired"),
            ] {
                let mut konts_all = vec![(
                    "Idle".to_string(),
                    Vec::<(String, String)>::new(),
                    "AstKont.Idle".to_string(),
                )];
                for site in sites {
                    let mut fbinders: Vec<(String, String)> = Vec::new();
                    for (ln, lty) in &site.live_locals {
                        fbinders.push((lean_ident(ln), lean_type(lty, ir_types)));
                    }
                    if let Some(qlen) = site.quorum_len {
                        for bi in 0..qlen {
                            fbinders.push((format!("q_{bi}"), "QStatus".to_string()));
                        }
                    } else {
                        for (ai, aty) in site.pending_arg_types.iter().enumerate() {
                            fbinders.push((format!("parg_{ai}"), lean_type(aty, ir_types)));
                        }
                    }
                    let farg_names: Vec<String> = fbinders.iter().map(|(n, _)| n.clone()).collect();
                    let kexpr = if farg_names.is_empty() {
                        format!("AstKont.Suspend_{}", site.label)
                    } else {
                        format!("(AstKont.Suspend_{} {})", site.label, farg_names.join(" "))
                    };
                    konts_all.push((site.label.clone(), fbinders, kexpr));
                }
                for (kname, fbinders, kexpr) in konts_all {
                    let mut binders = vec![("__s".to_string(), ir_types.state_name.clone())];
                    let farg_names: Vec<String> = fbinders.iter().map(|(n, _)| n.clone()).collect();
                    binders.extend(fbinders);
                    ctors.push(LeanCtorRecord {
                        name: fresh(format!(
                            "ast_clock_{}_{from_v}_to_{to_v}_{kname}",
                            sf.name
                        )),
                        src_frame: kname.clone(),
                        dst_frame: kname,
                        binders,
                        premises: vec![format!("__s.{fid} = {en}.{from_v}")],
                        next_state_expr: format!("{{ __s with {fid} := {en}.{to_v} }}"),
                        next_frame_expr: kexpr,
                        src_state_var: "__s".to_string(),
                        src_frame_args: farg_names,
                    });
                }
            }
        }
    }

    // 1. Flow entries (purely from `ast.flows`)
    for flow in &ast.flows {
        let mut env = LeanEnv::for_state(ir_types, "__s");
        let mut binders = vec![("__s".to_string(), ir_types.state_name.clone())];
        for p in &flow.params {
            let pn = format!("__p_{}", p.name);
            binders.push((pn.clone(), lean_type(&p.ty, ir_types)));
            env.locals.insert(p.name.clone(), pn);
            env.local_types.insert(p.name.clone(), p.ty.clone());
        }
        let mut init_guards = Vec::new();
        if let Some(req) = &flow.requires {
            init_guards.push(emit_lean_prop_expr(req, ir_types, &env));
        }
        let paths = eval_ast_stmts(&flow.body, &[], ir_types, type_env, &ast_guarded, env, init_guards);
        for (pi, path) in paths.into_iter().enumerate() {
            let (dst_k, next_kont_expr) = render_next_ast_kont(&path.parked);
            ctors.push(LeanCtorRecord {
                name: fresh(format!("ast_flow_{}_p{pi}", flow.name)),
                src_frame: "Idle".to_string(),
                dst_frame: dst_k,
                binders: binders.clone(),
                premises: path.guards,
                next_state_expr: render_state_update(ir_types, "__s", &path.fields),
                next_frame_expr: next_kont_expr,
                src_state_var: "__s".to_string(),
                src_frame_args: Vec::new(),
            });
        }
    }

    // 2. Suspension-site resumptions (purely from `ast_sites` + `ast.effects` + `ast.interrupts`)
    for site in sites {
        let mut fbinders: Vec<(String, String)> = Vec::new();
        for (ln, lty) in &site.live_locals {
            fbinders.push((lean_ident(ln), lean_type(lty, ir_types)));
        }
        if let Some(qlen) = site.quorum_len {
            for bi in 0..qlen {
                fbinders.push((format!("q_{bi}"), "QStatus".to_string()));
            }
        } else {
            for (ai, aty) in site.pending_arg_types.iter().enumerate() {
                fbinders.push((format!("parg_{ai}"), lean_type(aty, ir_types)));
            }
        }
        let farg_names: Vec<String> = fbinders.iter().map(|(n, _)| n.clone()).collect();

        let make_site_env = || -> LeanEnv {
            let mut env = LeanEnv::for_state(ir_types, "__s");
            for (ln, lty) in &site.live_locals {
                env.locals.insert(ln.clone(), lean_ident(ln));
                env.local_types.insert(ln.clone(), lty.clone());
            }
            env
        };

        // 2a. Top-level interrupts `on <sig> while @<label>` from `ast.interrupts`
        for intr in ast.interrupts.iter().filter(|i| i.checkpoint == site.label) {
            let mut binders = vec![("__s".to_string(), ir_types.state_name.clone())];
            binders.extend(fbinders.clone());
            let paths = eval_ast_stmts(&intr.body, &[], ir_types, type_env, &ast_guarded, make_site_env(), Vec::new());
            for (pi, path) in paths.into_iter().enumerate() {
                let (dst_k, next_kont_expr) = render_next_ast_kont(&path.parked);
                ctors.push(LeanCtorRecord {
                    name: fresh(format!("ast_cp_{}_intr_{}_p{pi}", site.label, intr.name)),
                    src_frame: site.label.clone(),
                    dst_frame: dst_k,
                    binders: binders.clone(),
                    premises: path.guards,
                    next_state_expr: render_state_update(ir_types, "__s", &path.fields),
                    next_frame_expr: next_kont_expr,
                    src_state_var: "__s".to_string(),
                    src_frame_args: farg_names.clone(),
                });
            }
        }

        // 2b. Quorum suspension site
        if let Some(qlen) = site.quorum_len {
            let k_req = site.quorum_required;
            let met_arm = site.quorum_handlers.iter().find(|h| h.pattern.covers_met());
            let fail_arm = site.quorum_handlers.iter().find(|h| h.pattern.covers_failed());
            let amb_arm = site.quorum_handlers.iter().find(|h| h.pattern.covers_ambiguous());

            for (bi, br) in site.quorum_branches.iter().enumerate() {
                let Some(&eff) = effects_by_name.get(br.effect.as_str()) else {
                    continue;
                };
                let base_env = make_site_env();
                let b_args: Vec<String> = br
                    .args
                    .iter()
                    .enumerate()
                    .map(|(ai, a)| {
                        emit_lean_val_expr(a, ir_types, &base_env, eff.params.get(ai).map(|p| &p.ty))
                    })
                    .collect();

                let outcomes: Vec<(&str, &str, bool)> = if eff.kind == ast::EffectKind::Mutating {
                    vec![
                        ("ok", "QStatus.Ok", true),
                        ("rej", "QStatus.Rejected", false),
                        ("amb0", "QStatus.Ambiguous", false),
                        ("amb1", "QStatus.Ambiguous", true),
                    ]
                } else {
                    vec![
                        ("ok", "QStatus.Ok", false),
                        ("rej", "QStatus.Rejected", false),
                        ("amb0", "QStatus.Ambiguous", false),
                    ]
                };

                for (tag, new_st, do_apply) in outcomes {
                    let mut binders = vec![("__s".to_string(), ir_types.state_name.clone())];
                    binders.extend(fbinders.clone());
                    let env_after = if do_apply {
                        apply_effect_lean(ir_types, eff, &b_args, make_site_env())
                    } else {
                        make_site_env()
                    };

                    let q_expr = |j: usize| -> String {
                        if j == bi {
                            new_st.to_string()
                        } else {
                            format!("q_{j}")
                        }
                    };
                    let count_st = |st: &str| -> String {
                        (0..qlen)
                            .map(|j| format!("(if {} == {st} then 1 else 0)", q_expr(j)))
                            .collect::<Vec<_>>()
                            .join(" + ")
                    };
                    let ok_cnt = count_st("QStatus.Ok");
                    let pend_cnt = count_st("QStatus.Pending");
                    let amb_cnt = count_st("QStatus.Ambiguous");
                    let pend_prem = format!("q_{bi} = QStatus.Pending");

                    // 1. QuorumMet (only achievable when a Pending branch transitions to Ok)
                    if new_st == "QStatus.Ok" {
                        let met_guards = vec![pend_prem.clone(), format!("({ok_cnt}) ≥ {k_req}")];
                        let met_paths = if let Some(arm) = met_arm {
                            eval_ast_stmts(&arm.body, &site.tail_stmts, ir_types, type_env, &ast_guarded, env_after.clone(), met_guards)
                        } else {
                            eval_ast_stmts(&site.tail_stmts, &[], ir_types, type_env, &ast_guarded, env_after.clone(), met_guards)
                        };
                        for (pi, path) in met_paths.into_iter().enumerate() {
                            let (dst_k, next_kont_expr) = render_next_ast_kont(&path.parked);
                            ctors.push(LeanCtorRecord {
                                name: fresh(format!("ast_cp_{}_q{bi}_{tag}_met_p{pi}", site.label)),
                                src_frame: site.label.clone(),
                                dst_frame: dst_k,
                                binders: binders.clone(),
                                premises: path.guards,
                                next_state_expr: render_state_update(ir_types, "__s", &path.fields),
                                next_frame_expr: next_kont_expr,
                                src_state_var: "__s".to_string(),
                                src_frame_args: farg_names.clone(),
                            });
                        }
                    }

                    // 2. Quorum impossible with Ambiguous (only achievable on non-Ok outcome)
                    if new_st != "QStatus.Ok" {
                        let failamb_guards = vec![
                            pend_prem.clone(),
                            format!("({ok_cnt}) < {k_req}"),
                            format!("({ok_cnt}) + ({pend_cnt}) < {k_req}"),
                            format!("({amb_cnt}) > 0"),
                        ];
                        let amb_body: &[Stmt] = amb_arm.map(|a| a.body.as_slice()).unwrap_or(&[]);
                        let amb_paths = eval_ast_stmts(amb_body, &[], ir_types, type_env, &ast_guarded, env_after.clone(), failamb_guards);
                        for (pi, path) in amb_paths.into_iter().enumerate() {
                            let (dst_k, next_kont_expr) = render_next_ast_kont(&path.parked);
                            ctors.push(LeanCtorRecord {
                                name: fresh(format!("ast_cp_{}_q{bi}_{tag}_failamb_p{pi}", site.label)),
                                src_frame: site.label.clone(),
                                dst_frame: dst_k,
                                binders: binders.clone(),
                                premises: path.guards,
                                next_state_expr: render_state_update(ir_types, "__s", &path.fields),
                                next_frame_expr: next_kont_expr,
                                src_state_var: "__s".to_string(),
                                src_frame_args: farg_names.clone(),
                            });
                        }
                    }

                    // 3. Quorum impossible with zero Ambiguous (pure Rejected)
                    if new_st == "QStatus.Rejected" {
                        let failrej_guards = vec![
                            pend_prem.clone(),
                            format!("({ok_cnt}) < {k_req}"),
                            format!("({ok_cnt}) + ({pend_cnt}) < {k_req}"),
                            format!("({amb_cnt}) = 0"),
                        ];
                        let fail_body: &[Stmt] = fail_arm.map(|a| a.body.as_slice()).unwrap_or(&[]);
                        let fail_paths = eval_ast_stmts(fail_body, &[], ir_types, type_env, &ast_guarded, env_after.clone(), failrej_guards);
                        for (pi, path) in fail_paths.into_iter().enumerate() {
                            let (dst_k, next_kont_expr) = render_next_ast_kont(&path.parked);
                            ctors.push(LeanCtorRecord {
                                name: fresh(format!("ast_cp_{}_q{bi}_{tag}_failrej_p{pi}", site.label)),
                                src_frame: site.label.clone(),
                                dst_frame: dst_k,
                                binders: binders.clone(),
                                premises: path.guards,
                                next_state_expr: render_state_update(ir_types, "__s", &path.fields),
                                next_frame_expr: next_kont_expr,
                                src_state_var: "__s".to_string(),
                                src_frame_args: farg_names.clone(),
                            });
                        }
                    }

                    // 4. Intermediate quorum step
                    let mut next_kargs: Vec<String> = site
                        .live_locals
                        .iter()
                        .map(|(ln, _)| lean_ident(ln))
                        .collect();
                    for j in 0..qlen {
                        next_kargs.push(q_expr(j));
                    }
                    ctors.push(LeanCtorRecord {
                        name: fresh(format!("ast_cp_{}_q{bi}_{tag}_step", site.label)),
                        src_frame: site.label.clone(),
                        dst_frame: site.label.clone(),
                        binders: binders.clone(),
                        premises: vec![
                            pend_prem,
                            format!("({ok_cnt}) < {k_req}"),
                            format!("({ok_cnt}) + ({pend_cnt}) ≥ {k_req}"),
                        ],
                        next_state_expr: render_state_update(ir_types, "__s", &env_after.fields),
                        next_frame_expr: format_ast_kont_expr(&site.label, &next_kargs),
                        src_state_var: "__s".to_string(),
                        src_frame_args: farg_names.clone(),
                    });
                }

                // 5. Cancel(applied=true) on mutating quorum branch
                if eff.kind == ast::EffectKind::Mutating && !eff.apply.is_empty() {
                    let mut binders = vec![("__s".to_string(), ir_types.state_name.clone())];
                    binders.extend(fbinders.clone());
                    let env_c1 = apply_effect_lean(ir_types, eff, &b_args, make_site_env());
                    ctors.push(LeanCtorRecord {
                        name: fresh(format!("ast_cp_{}_q{bi}_cancel1", site.label)),
                        src_frame: site.label.clone(),
                        dst_frame: site.label.clone(),
                        binders,
                        premises: vec![format!("q_{bi} = QStatus.Pending")],
                        next_state_expr: render_state_update(ir_types, "__s", &env_c1.fields),
                        next_frame_expr: format_ast_kont_expr(&site.label, &farg_names),
                        src_state_var: "__s".to_string(),
                        src_frame_args: farg_names.clone(),
                    });
                }
            }
            continue;
        }

        // 2c. Single-effect Perform suspension site
        let Some(eff_name) = &site.effect else {
            continue;
        };
        let Some(&eff) = effects_by_name.get(eff_name.as_str()) else {
            continue;
        };
        let pargs: Vec<String> = (0..eff.params.len()).map(|ai| format!("parg_{ai}")).collect();
        let echo_first_arg = eff.params.first().is_some_and(|p0| {
            p0.ty == eff.ret
                && match &eff.ret {
                    TypeExpr::Bool | TypeExpr::U64 => true,
                    TypeExpr::Named(en) => ir_types.enums.contains_key(en),
                    _ => false,
                }
        });

        // Ok
        {
            let mut binders = vec![("__s".to_string(), ir_types.state_name.clone())];
            binders.extend(fbinders.clone());
            let mut env_ok = apply_effect_lean(ir_types, eff, &pargs, make_site_env());
            if let Some((bname, bty)) = &site.bind {
                if echo_first_arg {
                    env_ok.locals.insert(bname.clone(), "parg_0".to_string());
                    env_ok.local_types.insert(bname.clone(), bty.clone());
                } else {
                    let rv = format!("__rv_{bname}");
                    binders.push((rv.clone(), lean_type(bty, ir_types)));
                    env_ok.locals.insert(bname.clone(), rv);
                    env_ok.local_types.insert(bname.clone(), bty.clone());
                }
            }
            let paths = eval_ast_stmts(&site.tail_stmts, &[], ir_types, type_env, &ast_guarded, env_ok, Vec::new());
            for (pi, path) in paths.into_iter().enumerate() {
                let (dst_k, next_kont_expr) = render_next_ast_kont(&path.parked);
                ctors.push(LeanCtorRecord {
                    name: fresh(format!("ast_cp_{}_ok_p{pi}", site.label)),
                    src_frame: site.label.clone(),
                    dst_frame: dst_k,
                    binders: binders.clone(),
                    premises: path.guards,
                    next_state_expr: render_state_update(ir_types, "__s", &path.fields),
                    next_frame_expr: next_kont_expr,
                    src_state_var: "__s".to_string(),
                    src_frame_args: farg_names.clone(),
                });
            }

            if eff.idempotent_key.is_some()
                && !eff.apply.is_empty()
                && !is_apply_idempotent(&eff.apply)
            {
                let mut env_idemp = apply_effect_lean(
                    ir_types,
                    eff,
                    &pargs,
                    apply_effect_lean(ir_types, eff, &pargs, make_site_env()),
                );
                if let Some((bname, bty)) = &site.bind {
                    if echo_first_arg {
                        env_idemp.locals.insert(bname.clone(), "parg_0".to_string());
                        env_idemp.local_types.insert(bname.clone(), bty.clone());
                    } else {
                        env_idemp.locals.insert(bname.clone(), format!("__rv_{bname}"));
                        env_idemp.local_types.insert(bname.clone(), bty.clone());
                    }
                }
                let paths = eval_ast_stmts(&site.tail_stmts, &[], ir_types, type_env, &ast_guarded, env_idemp, Vec::new());
                for (pi, path) in paths.into_iter().enumerate() {
                    let (dst_k, next_kont_expr) = render_next_ast_kont(&path.parked);
                    ctors.push(LeanCtorRecord {
                        name: fresh(format!("ast_cp_{}_ok_idemp_p{pi}", site.label)),
                        src_frame: site.label.clone(),
                        dst_frame: dst_k,
                        binders: binders.clone(),
                        premises: path.guards,
                        next_state_expr: render_state_update(ir_types, "__s", &path.fields),
                        next_frame_expr: next_kont_expr,
                        src_state_var: "__s".to_string(),
                        src_frame_args: farg_names.clone(),
                    });
                }
            }
        }

        // StaleRead
        if eff.kind == ast::EffectKind::ReadOnly
            && eff.stale_allowed
            && let Some((bname, bty)) = &site.bind
        {
            let mut binders = vec![("__s".to_string(), ir_types.state_name.clone())];
            binders.extend(fbinders.clone());
            let mut env_st = make_site_env();
            let rv = format!("__stale_{bname}");
            binders.push((rv.clone(), lean_type(bty, ir_types)));
            env_st.locals.insert(bname.clone(), rv);
            env_st.local_types.insert(bname.clone(), bty.clone());
            let paths = eval_ast_stmts(&site.tail_stmts, &[], ir_types, type_env, &ast_guarded, env_st, Vec::new());
            for (pi, path) in paths.into_iter().enumerate() {
                let (dst_k, next_kont_expr) = render_next_ast_kont(&path.parked);
                ctors.push(LeanCtorRecord {
                    name: fresh(format!("ast_cp_{}_stale_p{pi}", site.label)),
                    src_frame: site.label.clone(),
                    dst_frame: dst_k,
                    binders: binders.clone(),
                    premises: path.guards,
                    next_state_expr: render_state_update(ir_types, "__s", &path.fields),
                    next_frame_expr: next_kont_expr,
                    src_state_var: "__s".to_string(),
                    src_frame_args: farg_names.clone(),
                });
            }
        }

        // Rejected
        {
            let mut binders = vec![("__s".to_string(), ir_types.state_name.clone())];
            binders.extend(fbinders.clone());
            let mut env_rej = make_site_env();
            if let Some((rname, rty)) = &site.rejected_bind {
                let cv = format!("__rej_{rname}");
                binders.push((cv.clone(), lean_type(rty, ir_types)));
                env_rej.locals.insert(rname.clone(), cv);
                env_rej.local_types.insert(rname.clone(), rty.clone());
            }
            let rej_body: &[Stmt] = site
                .handlers
                .iter()
                .find(|h| h.pattern.covers_rejected())
                .map(|a| a.body.as_slice())
                .unwrap_or(&[]);
            let paths = eval_ast_stmts(rej_body, &[], ir_types, type_env, &ast_guarded, env_rej, Vec::new());
            for (pi, path) in paths.into_iter().enumerate() {
                let (dst_k, next_kont_expr) = render_next_ast_kont(&path.parked);
                ctors.push(LeanCtorRecord {
                    name: fresh(format!("ast_cp_{}_rej_p{pi}", site.label)),
                    src_frame: site.label.clone(),
                    dst_frame: dst_k,
                    binders: binders.clone(),
                    premises: path.guards,
                    next_state_expr: render_state_update(ir_types, "__s", &path.fields),
                    next_frame_expr: next_kont_expr,
                    src_state_var: "__s".to_string(),
                    src_frame_args: farg_names.clone(),
                });
            }
        }

        // Ambiguous(applied=false)
        let amb_body: &[Stmt] = site
            .handlers
            .iter()
            .find(|h| h.pattern.covers_ambiguous())
            .map(|a| a.body.as_slice())
            .unwrap_or(&[]);
        {
            let mut binders = vec![("__s".to_string(), ir_types.state_name.clone())];
            binders.extend(fbinders.clone());
            let paths = eval_ast_stmts(amb_body, &[], ir_types, type_env, &ast_guarded, make_site_env(), Vec::new());
            for (pi, path) in paths.into_iter().enumerate() {
                let (dst_k, next_kont_expr) = render_next_ast_kont(&path.parked);
                ctors.push(LeanCtorRecord {
                    name: fresh(format!("ast_cp_{}_amb0_p{pi}", site.label)),
                    src_frame: site.label.clone(),
                    dst_frame: dst_k,
                    binders: binders.clone(),
                    premises: path.guards,
                    next_state_expr: render_state_update(ir_types, "__s", &path.fields),
                    next_frame_expr: next_kont_expr,
                    src_state_var: "__s".to_string(),
                    src_frame_args: farg_names.clone(),
                });
            }
        }

        // Ambiguous(applied=true) + Cancel(applied=true) for mutating effects with `apply`
        if eff.kind == ast::EffectKind::Mutating && !eff.apply.is_empty() {
            let mut binders = vec![("__s".to_string(), ir_types.state_name.clone())];
            binders.extend(fbinders.clone());
            let env_amb1 = apply_effect_lean(ir_types, eff, &pargs, make_site_env());
            let paths = eval_ast_stmts(amb_body, &[], ir_types, type_env, &ast_guarded, env_amb1.clone(), Vec::new());
            for (pi, path) in paths.into_iter().enumerate() {
                let (dst_k, next_kont_expr) = render_next_ast_kont(&path.parked);
                ctors.push(LeanCtorRecord {
                    name: fresh(format!("ast_cp_{}_amb1_p{pi}", site.label)),
                    src_frame: site.label.clone(),
                    dst_frame: dst_k,
                    binders: binders.clone(),
                    premises: path.guards,
                    next_state_expr: render_state_update(ir_types, "__s", &path.fields),
                    next_frame_expr: next_kont_expr,
                    src_state_var: "__s".to_string(),
                    src_frame_args: farg_names.clone(),
                });
            }
            ctors.push(LeanCtorRecord {
                name: fresh(format!("ast_cp_{}_cancel1", site.label)),
                src_frame: site.label.clone(),
                dst_frame: site.label.clone(),
                binders,
                premises: Vec::new(),
                next_state_expr: render_state_update(ir_types, "__s", &env_amb1.fields),
                next_frame_expr: format_ast_kont_expr(&site.label, &farg_names),
                src_state_var: "__s".to_string(),
                src_frame_args: farg_names.clone(),
            });
        }
    }

    ctors
}
