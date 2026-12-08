//! Unbounded Lean 4 (`v4.36+`) Formal Verification Emitter & Inductive Proof Synthesizer.
//!
//! Pure, zero-I/O, zero-external-dependency (`BTreeMap`/`BTreeSet` only), `#![forbid(unsafe_code)]`.
//!
//! Emits a standalone, zero-Mathlib Lean 4 file verifiable directly by the official `lean` kernel:
//! - True unbounded `Nat` (for `u64`, zero `max_u64` cutoff), unbounded `String`, and Wolper
//!   data-independent `opaque` types
//! - Extensional finite-record representations for `set<Enum>` and `map<Enum, V>` (O(1) `insert`/
//!   `remove`/`contains`/`len`, zero list-permutation lemmas)
//! - Complete unbounded transition relation `inductive Step : Machine → Machine → Prop` covering:
//!   flows, flow params, `let`, nested `if/else`, early returns, checkpoints (`Ok` / `StaleRead` /
//!   `Rejected` / typed `Rejected(code)` / `Ambiguous(applied=false|true)` / `Cancel(applied=true)`),
//!   structured concurrency `quorum(k of n)`, `on sig while @cp` interrupts, and `@clock` lease drift
//! - Inductive reachability `inductive Reachable : Machine → Prop`
//! - Auto-synthesized unbounded inductive invariant `IndInv` (abstracting unbounded `Nat`/`String`/
//!   `Option<Unbounded>` into exact unbounded intervals & shapes, checked from scratch by Lean 4's
//!   trusted kernel — never trusting ILVM's BFS!)
//! - Zero-`sorry` machine-checked theorems:
//!     * `initial_satisfies_<inv>` (backward-compatible `decide` obligations)
//!     * `init_ind : IndInv initialMachine`
//!     * `ind_implies_safety : ∀ m, IndInv m → SafetyInv m`
//!     * `step_preserves_ind : ∀ m m', IndInv m → Step m m' → IndInv m'`
//!     * `unbounded_safety : ∀ m, Reachable m → SafetyInv m`
//!     * `unbounded_calm_monotonic` (for provably monotonic `Nat` fields)

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::{
    BinOp, EffectDecl, EffectKind, Expr, QuantifierDomain, QuantifierKind, Stmt, TypeExpr, UnaryOp,
};
use crate::checker::{CheckConfig, MachineState, QuorumBranchStatus, Value, check_module};
use crate::ir::{IrAction, IrCheckpoint, IrModule, to_pascal_case};

/// Emit a complete standalone Lean 4 file with unbounded `Step` semantics and auto-synthesized
/// zero-`sorry` inductive safety proof (using default bounded BFS solely as an untrusted invariant
/// hint; the official Lean 4 kernel verifies the unbounded proof independently).
pub fn emit_lean(ir: &IrModule) -> String {
    emit_lean_with_config(ir, &CheckConfig::default())
}

/// Emit a complete standalone Lean 4 file parameterized by `CheckConfig` for invariant hinting.
/// Automatically handles both single-frame (`max_concurrent_frames == 1`) and unbounded multi-frame
/// interleaving concurrency (`max_concurrent_frames >= 2`).
pub fn emit_lean_with_config(ir: &IrModule, cfg: &CheckConfig) -> String {
    let max_c = max_u64_const_in_module(ir);
    let k = cfg.max_concurrent_frames.max(1);
    let hint_cfg = CheckConfig {
        max_concurrent_frames: k,
        max_states: cfg.max_states.min(8_000),
        max_u64_bound: cfg.max_u64_bound.max(max_c.saturating_add(1)).min(8),
        ..CheckConfig::default()
    };
    let reachable_hints: Vec<MachineState> = match check_module(ir, &hint_cfg) {
        Ok(rep) if rep.is_ok() && !rep.truncated => rep.reachable_states,
        Ok(rep) => rep.reachable_states,
        Err(_) => Vec::new(),
    };
    if k > 1 {
        emit_lean_concurrent_with_hints(ir, k, &reachable_hints)
    } else {
        emit_lean_with_hints(ir, &reachable_hints)
    }
}

/// Emit standalone Lean 4 unbounded multi-frame interleaving concurrency proof (`k >= 2` slots).
/// For `k <= 1`, delegates to `emit_lean_with_hints`.
pub fn emit_lean_concurrent_with_hints(
    ir: &IrModule,
    max_concurrent_frames: usize,
    reachable_hints: &[MachineState],
) -> String {
    let k = max_concurrent_frames.max(1);
    if k == 1 {
        return emit_lean_with_hints(ir, reachable_hints);
    }
    emit_lean_multi_slot(ir, k, reachable_hints)
}

pub(crate) fn max_u64_const_in_module(ir: &IrModule) -> u64 {
    let mut m = 0u64;
    let mut scan_e = |e: &Expr| {
        let mut stack = vec![e];
        while let Some(cur) = stack.pop() {
            match cur {
                Expr::U64(c) => {
                    if *c <= 16 && *c > m {
                        m = *c;
                    }
                }
                Expr::Binary { left, right, .. } => {
                    stack.push(left);
                    stack.push(right);
                }
                Expr::Unary { expr, .. } | Expr::Some(expr) | Expr::Secret(expr) => {
                    stack.push(expr);
                }
                Expr::IfExpr {
                    cond,
                    then_expr,
                    else_expr,
                } => {
                    stack.push(cond);
                    stack.push(then_expr);
                    stack.push(else_expr);
                }
                Expr::Quantifier { body, .. } => stack.push(body),
                Expr::FnCall { args, .. } | Expr::MethodCall { args, .. } => {
                    for a in args {
                        stack.push(a);
                    }
                }
                _ => {}
            }
        }
    };
    for inv in &ir.invariants {
        scan_e(&inv.expr);
    }
    for flow in &ir.flows {
        if let Some(req) = &flow.requires {
            scan_e(req);
        }
    }
    m
}

#[derive(Clone)]
pub(crate) struct LeanPath {
    pub(crate) guards: Vec<String>,
    pub(crate) fields: BTreeMap<String, String>,
    pub(crate) parked: Option<LeanParked>,
}

#[derive(Clone)]
pub(crate) struct LeanParked {
    pub(crate) label: String,
    pub(crate) locals: Vec<(String, String)>,
    pub(crate) pending_args: Vec<String>,
    pub(crate) quorum_len: usize,
}

#[derive(Clone)]
pub(crate) struct LeanEnv {
    pub(crate) fields: BTreeMap<String, String>,
    pub(crate) locals: BTreeMap<String, String>,
    pub(crate) field_types: BTreeMap<String, TypeExpr>,
    pub(crate) local_types: BTreeMap<String, TypeExpr>,
}

impl LeanEnv {
    pub(crate) fn for_state(ir: &IrModule, state_expr: &str) -> Self {
        let mut fields = BTreeMap::new();
        let mut field_types = BTreeMap::new();
        for f in &ir.fields {
            fields.insert(f.name.clone(), format!("{state_expr}.{}", lean_ident(&f.name)));
            field_types.insert(f.name.clone(), f.ty.clone());
        }
        Self {
            fields,
            locals: BTreeMap::new(),
            field_types,
            local_types: BTreeMap::new(),
        }
    }
}

pub(crate) struct LeanCtorRecord {
    pub(crate) name: String,
    pub(crate) src_frame: String,
    pub(crate) dst_frame: String,
    pub(crate) binders: Vec<(String, String)>,
    pub(crate) premises: Vec<String>,
    pub(crate) next_state_expr: String,
    pub(crate) next_frame_expr: String,
    pub(crate) src_state_var: String,
    pub(crate) src_frame_args: Vec<String>,
}

/// Emit standalone Lean 4 specification + unbounded `Step` + zero-`sorry` inductive proof.
pub fn emit_lean_with_hints(ir: &IrModule, reachable_hints: &[MachineState]) -> String {
    let mut out = String::new();
    let ns = to_pascal_case(&ir.name);
    let state_ty = &ir.state_name;
    let all_cps = ir.all_checkpoints();
    let has_quorum = all_cps.iter().any(|(_, cp)| cp.quorum.is_some());

    let _ = writeln!(
        out,
        "-- @generated by ILVM (Intent-Level Virtual Machine) — module `{}` v{}",
        ir.name, ir.version
    );
    let _ = writeln!(
        out,
        "-- Unbounded Lean 4 formal model (Nat/String/Opaque without max_u64 cutoff) & zero-sorry inductive safety proof."
    );
    let _ = writeln!(out, "set_option maxHeartbeats 1200000");
    let _ = writeln!(out, "set_option maxRecDepth 4000");
    let _ = writeln!(out, "set_option linter.unusedVariables false");
    let _ = writeln!(out, "set_option linter.unusedSimpArgs false");
    let _ = writeln!(out, "namespace {ns}V{}", ir.version);
    let _ = writeln!(out);

    // 1. Opaque types (Wolper Data Independence; preserves `abbrev <Name> := Unit`)
    for oname in &ir.opaques {
        let _ = writeln!(out, "abbrev {oname} := Unit");
    }
    if !ir.opaques.is_empty() {
        let _ = writeln!(out);
    }

    // 2. Enum types
    for (ename, variants) in &ir.enums {
        let _ = writeln!(out, "inductive {ename} where");
        for v in variants {
            let _ = writeln!(out, "  | {v}");
        }
        let _ = writeln!(out, "  deriving DecidableEq, Repr");
        let _ = writeln!(out);
    }

    // 3. Struct types
    for (sname, sfields) in &ir.structs {
        let _ = writeln!(out, "structure {sname} where");
        for sf in sfields {
            let _ = writeln!(out, "  {} : {}", lean_ident(&sf.name), lean_type(&sf.ty, ir));
        }
        let _ = writeln!(out, "  deriving DecidableEq, Repr");
        let _ = writeln!(out);
    }

    // 4. Extensional finite-record Set<Enum> & Map<Enum, V> helper structures
    let (set_enums, map_types) = collect_finite_collections(ir);
    for ename in &set_enums {
        emit_lean_set_struct(&mut out, ename, &ir.enums[ename]);
    }
    for (k_enum, v_ty) in &map_types {
        emit_lean_map_struct(&mut out, k_enum, &ir.enums[k_enum], v_ty, ir);
    }

    // 5. Pure helper functions
    for func in ir.functions.values() {
        let params: Vec<String> = func
            .params
            .iter()
            .map(|p| format!("({} : {})", lean_ident(&p.name), lean_type(&p.ty, ir)))
            .collect();
        let mut fenv = LeanEnv {
            fields: BTreeMap::new(),
            locals: BTreeMap::new(),
            field_types: BTreeMap::new(),
            local_types: BTreeMap::new(),
        };
        for p in &func.params {
            fenv.locals.insert(p.name.clone(), lean_ident(&p.name));
            fenv.local_types.insert(p.name.clone(), p.ty.clone());
        }
        let body = emit_lean_val_expr(&func.body, ir, &fenv, Some(&func.ret));
        let _ = writeln!(
            out,
            "@[simp] def {} {} : {} :=",
            lean_ident(&func.name),
            params.join(" "),
            lean_type(&func.ret, ir)
        );
        let _ = writeln!(out, "  {body}");
        let _ = writeln!(out);
    }

    // 6. State structure & initialState
    let _ = writeln!(out, "structure {state_ty} where");
    for f in &ir.fields {
        let _ = writeln!(out, "  {} : {}", lean_ident(&f.name), lean_type(&f.ty, ir));
    }
    let _ = writeln!(out, "  deriving DecidableEq, Repr");
    let _ = writeln!(out);

    let init_env = LeanEnv {
        fields: BTreeMap::new(),
        locals: BTreeMap::new(),
        field_types: ir
            .fields
            .iter()
            .map(|f| (f.name.clone(), f.ty.clone()))
            .collect(),
        local_types: BTreeMap::new(),
    };
    let _ = writeln!(out, "@[simp] def initialState : {state_ty} := {{");
    for f in &ir.fields {
        let init = emit_lean_val_expr(&f.init, ir, &init_env, Some(&f.ty));
        let _ = writeln!(out, "  {} := {init}", lean_ident(&f.name));
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    // 7. Quorum branch status & CheckpointFrame inductive type
    if has_quorum {
        let _ = writeln!(out, "inductive QStatus where");
        let _ = writeln!(out, "  | Pending");
        let _ = writeln!(out, "  | Ok");
        let _ = writeln!(out, "  | Rejected");
        let _ = writeln!(out, "  | Ambiguous");
        let _ = writeln!(out, "  deriving DecidableEq, Repr");
        let _ = writeln!(out);
    }

    // Track pending arg types per non-quorum checkpoint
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

    let _ = writeln!(out, "inductive CheckpointFrame where");
    let _ = writeln!(out, "  | Idle");
    for (_, cp) in &all_cps {
        let mut sig = String::new();
        for (lname, lty) in &cp.live_locals {
            let _ = write!(sig, " ({} : {})", lean_ident(lname), lean_type(lty, ir));
        }
        if let Some(qspec) = &cp.quorum {
            for bi in 0..qspec.branches.len() {
                let _ = write!(sig, " (q_{bi} : QStatus)");
            }
        } else if let Some(atys) = cp_arg_types.get(&cp.label) {
            for (ai, aty) in atys.iter().enumerate() {
                let _ = write!(sig, " (parg_{ai} : {})", lean_type(aty, ir));
            }
        }
        let _ = writeln!(out, "  | v{}_{}{sig}", ir.version, cp.label);
    }
    let _ = writeln!(out, "  deriving DecidableEq, Repr");
    let _ = writeln!(out);

    let _ = writeln!(out, "structure Machine where");
    let _ = writeln!(out, "  state : {state_ty}");
    let _ = writeln!(out, "  frame : CheckpointFrame");
    let _ = writeln!(out, "  deriving DecidableEq, Repr");
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "@[simp] def initialMachine : Machine := {{ state := initialState, frame := CheckpointFrame.Idle }}"
    );
    let _ = writeln!(out);

    // 8. Backward-compatible executable Bool invariants & initial_satisfies_<inv> theorems
    let s_env = LeanEnv::for_state(ir, "__s");
    for inv in &ir.invariants {
        let _ = writeln!(out, "/-- {}: {} -/", inv.id, inv.description);
        let cond_b = emit_lean_val_expr(&inv.expr, ir, &s_env, Some(&TypeExpr::Bool));
        let fn_name = inv.id.to_lowercase();
        let _ = writeln!(out, "@[simp] def {fn_name} (__s : {state_ty}) : Bool :=");
        let _ = writeln!(out, "  {cond_b}");
        let _ = writeln!(out);
    }
    for inv in &ir.invariants {
        let fn_name = inv.id.to_lowercase();
        let _ = writeln!(
            out,
            "theorem initial_satisfies_{fn_name} : {fn_name} initialState = true := by decide"
        );
    }
    let _ = writeln!(out);

    // 9. Prop-level SafetyInv (native Lean Prop equalities & Nat inequalities for `omega`/`grind`)
    let _ = writeln!(out, "@[simp] def SafetyInv (__m : Machine) : Prop :=");
    if ir.invariants.is_empty() {
        let _ = writeln!(out, "  True");
    } else {
        let m_env = LeanEnv::for_state(ir, "__m.state");
        let parts: Vec<String> = ir
            .invariants
            .iter()
            .map(|inv| format!("({})", emit_lean_prop_expr(&inv.expr, ir, &m_env)))
            .collect();
        let _ = writeln!(out, "  {}", parts.join(" ∧\n  "));
    }
    let _ = writeln!(out);

    // 10. Collect all Unbounded `Step` transition constructors
    let ctors = build_unbounded_step_ctors(ir, &cp_arg_types);

    let _ = writeln!(
        out,
        "/-- Complete UNBOUNDED operational transition relation (no max_u64 cutoff). -/"
    );
    let _ = writeln!(out, "inductive Step : Machine → Machine → Prop where");
    if ctors.is_empty() {
        let _ = writeln!(out, "  | noop : False → Step initialMachine initialMachine");
    } else {
        for c in &ctors {
            let mut bstrs = Vec::new();
            for (bn, bt) in &c.binders {
                bstrs.push(format!("({bn} : {bt})"));
            }
            let _ = write!(out, "  | {}", c.name);
            if !bstrs.is_empty() {
                let _ = write!(out, " {}", bstrs.join(" "));
            }
            let _ = writeln!(out, " :");
            for prem in &c.premises {
                let _ = writeln!(out, "      ({prem}) →");
            }
            let _ = writeln!(
                out,
                "      Step {{ state := {}, frame := {} }} {{ state := {}, frame := {} }}",
                c.src_state_var,
                format_frame_ctor_expr(ir.version, &c.src_frame, &c.src_frame_args),
                c.next_state_expr,
                c.next_frame_expr
            );
        }
    }
    let _ = writeln!(out);

    let _ = writeln!(out, "inductive Reachable : Machine → Prop where");
    let _ = writeln!(out, "  | init : Reachable initialMachine");
    let _ = writeln!(
        out,
        "  | step : ∀ {{m m'}}, Reachable m → Step m m' → Reachable m'"
    );
    let _ = writeln!(out);

    // 11. Unbounded Inductive Invariant Synthesis (grouped per CheckpointFrame)
    let u64_rel_pairs = collect_relational_u64_pairs(ir);
    let rel_fields: BTreeSet<String> = u64_rel_pairs
        .iter()
        .flat_map(|(a, b)| [a.clone(), b.clone()])
        .collect();
    let u64_thresh = collect_safety_relevant_u64_thresholds(ir, &rel_fields);
    let shapes_by_frame =
        synthesize_ind_shapes_by_frame(ir, reachable_hints, &u64_thresh, &u64_rel_pairs, &cp_arg_types);

    // Emit per-frame predicate `IndInv_<frame>`
    let frame_variants: Vec<(String, Vec<(String, String)>)> = {
        let mut fv = vec![("Idle".to_string(), Vec::new())];
        for (_, cp) in &all_cps {
            let mut fargs = Vec::new();
            for (lname, lty) in &cp.live_locals {
                fargs.push((lean_ident(lname), lean_type(lty, ir)));
            }
            if let Some(qspec) = &cp.quorum {
                for bi in 0..qspec.branches.len() {
                    fargs.push((format!("q_{bi}"), "QStatus".to_string()));
                }
            } else if let Some(atys) = cp_arg_types.get(&cp.label) {
                for (ai, aty) in atys.iter().enumerate() {
                    fargs.push((format!("parg_{ai}"), lean_type(aty, ir)));
                }
            }
            fv.push((cp.label.clone(), fargs));
        }
        fv
    };

    for (fname, fargs) in &frame_variants {
        let def_name = format!("IndInv_{fname}");
        let mut sig = format!("(__s : {state_ty})");
        for (an, at) in fargs {
            let _ = write!(sig, " ({an} : {at})");
        }
        let _ = writeln!(out, "def {def_name} {sig} : Prop :=");
        match shapes_by_frame.get(fname) {
            Some(shapes) if !shapes.is_empty() => {
                let disj: Vec<String> = shapes
                    .iter()
                    .map(|conjs| {
                        if conjs.is_empty() {
                            "True".to_string()
                        } else {
                            format!("({})", conjs.join(" ∧ "))
                        }
                    })
                    .collect();
                let _ = writeln!(out, "  {}", emit_balanced_or(&disj));
            }
            _ => {
                let _ = writeln!(out, "  False");
            }
        }
        let _ = writeln!(out);
    }

    let _ = writeln!(out, "def IndInv (__m : Machine) : Prop :=");
    let _ = writeln!(out, "  match __m.frame with");
    for (fname, fargs) in &frame_variants {
        let arg_names: Vec<&str> = fargs.iter().map(|(n, _)| n.as_str()).collect();
        let pat = format_frame_ctor_expr(ir.version, fname, &arg_names.iter().map(|s| s.to_string()).collect::<Vec<_>>());
        let call_args = if arg_names.is_empty() {
            String::new()
        } else {
            format!(" {}", arg_names.join(" "))
        };
        let _ = writeln!(out, "  | {pat} => IndInv_{fname} __m.state{call_args}");
    }
    let _ = writeln!(out);

    // Helper simp list for finite set/map/fn ops
    let mut simp_helpers: Vec<String> = vec![
        "-Option.isSome_eq_false_iff".to_string(),
        "-Option.isNone_eq_false_iff".to_string(),
    ];
    for ename in &set_enums {
        simp_helpers.push(format!("Set_{ename}.empty"));
        simp_helpers.push(format!("Set_{ename}.insert"));
        simp_helpers.push(format!("Set_{ename}.remove"));
        simp_helpers.push(format!("Set_{ename}.contains"));
        simp_helpers.push(format!("Set_{ename}.len"));
    }
    for (k_enum, v_ty) in &map_types {
        let mn = map_struct_name(k_enum, v_ty);
        simp_helpers.push(format!("{mn}.empty"));
        simp_helpers.push(format!("{mn}.insert"));
        simp_helpers.push(format!("{mn}.remove"));
        simp_helpers.push(format!("{mn}.contains_key"));
        simp_helpers.push(format!("{mn}.len"));
    }
    for func in ir.functions.values() {
        simp_helpers.push(lean_ident(&func.name));
    }
    let simp_list = if simp_helpers.is_empty() {
        String::new()
    } else {
        format!(", {}", simp_helpers.join(", "))
    };

    // 12. Theorem 1: init_ind
    let _ = writeln!(out, "theorem init_ind : IndInv initialMachine := by");
    let _ = writeln!(
        out,
        "  simp [IndInv, IndInv_Idle, initialMachine, initialState{simp_list}]"
    );
    let _ = writeln!(out);

    // 13. Theorem 2: ind_implies_safety (split cleanly per frame!)
    let _ = writeln!(
        out,
        "theorem ind_implies_safety : ∀ m, IndInv m → SafetyInv m := by"
    );
    let _ = writeln!(out, "  intro ⟨__s, __fr⟩ hinv");
    let _ = writeln!(out, "  cases __fr with");
    for (fname, fargs) in &frame_variants {
        let anames: Vec<String> = fargs.iter().map(|(n, _)| n.clone()).collect();
        let pat_name = if fname == "Idle" {
            "Idle".to_string()
        } else {
            format!("v{}_{fname}", ir.version)
        };
        let bind_str = if anames.is_empty() {
            String::new()
        } else {
            format!(" {}", anames.join(" "))
        };
        let _ = writeln!(out, "  | {pat_name}{bind_str} =>");
        let has_shapes = shapes_by_frame
            .get(fname)
            .is_some_and(|s| !s.is_empty());
        if !has_shapes {
            let _ = writeln!(out, "      simp [IndInv, IndInv_{fname}] at hinv");
        } else {
            let _ = writeln!(out, "      dsimp only [IndInv, IndInv_{fname}] at hinv");
            let _ = writeln!(out, "      repeat (any_goals rcases hinv with hinv | hinv)");
            let _ = writeln!(
                out,
                "      all_goals (simp_all [SafetyInv{simp_list}]; first | done | omega | grind)"
            );
        }
    }
    let _ = writeln!(out);

    // 14. Per-constructor preservation lemmas (linear complexity, zero exponential blowup!)
    for c in &ctors {
        let src_has_shapes = shapes_by_frame
            .get(&c.src_frame)
            .is_some_and(|s| !s.is_empty());
        let mut sig_parts = Vec::new();
        for (bn, bt) in &c.binders {
            sig_parts.push(format!("({bn} : {bt})"));
        }
        let src_call_args = if c.src_frame_args.is_empty() {
            String::new()
        } else {
            format!(" {}", c.src_frame_args.join(" "))
        };
        sig_parts.push(format!(
            "(hinv : IndInv_{} {}{src_call_args})",
            c.src_frame, c.src_state_var
        ));
        for (pi, prem) in c.premises.iter().enumerate() {
            sig_parts.push(format!("(hp_{pi} : {prem})"));
        }
        let _ = writeln!(
            out,
            "private theorem pres_{} {} : IndInv {{ state := {}, frame := {} }} := by",
            c.name,
            sig_parts.join(" "),
            c.next_state_expr,
            c.next_frame_expr
        );
        if !src_has_shapes {
            let _ = writeln!(out, "  exact False.elim hinv");
        } else {
            let _ = writeln!(out, "  dsimp only [IndInv_{}] at hinv", c.src_frame);
            for (bn, bt) in &c.binders {
                if (bn.starts_with("__p_") || bn.starts_with("__rv_"))
                    && (bt == "Bool" || ir.enums.contains_key(bt))
                {
                    let _ = writeln!(out, "  all_goals cases {bn}");
                }
            }
            let _ = writeln!(out, "  repeat (any_goals rcases hinv with hinv | hinv)");
            let _ = writeln!(
                out,
                "  all_goals first | (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff]; done) | omega | (simp_all [IndInv, IndInv_{}{simp_list}]; first | done | omega | grind)",
                c.dst_frame
            );
        }
        let _ = writeln!(out);
    }

    // 15. Theorem 3: step_preserves_ind
    let _ = writeln!(
        out,
        "theorem step_preserves_ind : ∀ m m', IndInv m → Step m m' → IndInv m' := by"
    );
    let _ = writeln!(out, "  intro m m' hinv hstep");
    if ctors.is_empty() {
        let _ = writeln!(out, "  cases hstep with | noop hf => exact False.elim hf");
    } else {
        let _ = writeln!(out, "  cases hstep with");
        for c in &ctors {
            let mut pat_args: Vec<String> = c.binders.iter().map(|(n, _)| n.clone()).collect();
            for pi in 0..c.premises.len() {
                pat_args.push(format!("hp_{pi}"));
            }
            let pat_str = if pat_args.is_empty() {
                String::new()
            } else {
                format!(" {}", pat_args.join(" "))
            };
            let mut call_args: Vec<String> = c.binders.iter().map(|(n, _)| n.clone()).collect();
            call_args.push("hinv".to_string());
            for pi in 0..c.premises.len() {
                call_args.push(format!("hp_{pi}"));
            }
            let _ = writeln!(
                out,
                "  | {}{pat_str} => exact pres_{} {}",
                c.name,
                c.name,
                call_args.join(" ")
            );
        }
    }
    let _ = writeln!(out);

    // 16. Theorem 4: UNBOUNDED SAFETY (zero `sorry`, zero `max_u64` cutoff!)
    let _ = writeln!(
        out,
        "/-- Main UNBOUNDED Safety Theorem: holds for ALL reachable executions and ALL Nat/String values. -/"
    );
    let _ = writeln!(
        out,
        "theorem unbounded_safety : ∀ m, Reachable m → SafetyInv m := by"
    );
    let _ = writeln!(out, "  intro m hr");
    let _ = writeln!(out, "  exact ind_implies_safety m (by");
    let _ = writeln!(out, "    induction hr with");
    let _ = writeln!(out, "    | init => exact init_ind");
    let _ = writeln!(
        out,
        "    | step _ hstep ih => exact step_preserves_ind _ _ ih hstep)"
    );
    let _ = writeln!(out);

    // 17. Unbounded CALM Monotonicity theorems for statically provable monotonic `Nat` fields
    for f in &ir.fields {
        if f.monotonic
            && f.ty == TypeExpr::U64
            && is_field_unconditionally_monotonic_in_ctors(&f.name, &ctors)
        {
            let fid = lean_ident(&f.name);
            let _ = writeln!(
                out,
                "/-- Unbounded CALM monotonicity for `{}` across all arbitrary Nat values. -/",
                f.name
            );
            let _ = writeln!(
                out,
                "theorem unbounded_calm_monotonic_{fid} : ∀ m m', Step m m' → m.state.{fid} ≤ m'.state.{fid} := by"
            );
            let _ = writeln!(out, "  intro m m' hstep");
            let _ = writeln!(out, "  cases hstep <;> dsimp <;> omega");
            let _ = writeln!(out);
        }
    }

    let _ = writeln!(out, "end {ns}V{}", ir.version);
    out
}

/// Emit unbounded `k`-slot interleaving concurrency Lean 4 model (`--concurrency k`, `k >= 2`).
fn emit_lean_multi_slot(
    ir: &IrModule,
    k: usize,
    reachable_hints: &[MachineState],
) -> String {
    let mut out = String::new();
    let ns = to_pascal_case(&ir.name);
    let state_ty = &ir.state_name;
    let all_cps = ir.all_checkpoints();
    let has_quorum = all_cps.iter().any(|(_, cp)| cp.quorum.is_some());

    let _ = writeln!(
        out,
        "-- @generated by ILVM (Intent-Level Virtual Machine) — module `{}` v{} (concurrency k={k})",
        ir.name, ir.version
    );
    let _ = writeln!(
        out,
        "-- Unbounded multi-frame interleaving Lean 4 model (k={k} concurrent slots, no max_u64 cutoff) & zero-sorry proof."
    );
    let _ = writeln!(out, "set_option maxHeartbeats 1200000");
    let _ = writeln!(out, "set_option maxRecDepth 4000");
    let _ = writeln!(out, "set_option linter.unusedVariables false");
    let _ = writeln!(out, "set_option linter.unusedSimpArgs false");
    let _ = writeln!(out, "namespace {ns}V{}", ir.version);
    let _ = writeln!(out);

    for oname in &ir.opaques {
        let _ = writeln!(out, "abbrev {oname} := Unit");
    }
    if !ir.opaques.is_empty() {
        let _ = writeln!(out);
    }
    for (ename, variants) in &ir.enums {
        let _ = writeln!(out, "inductive {ename} where");
        for v in variants {
            let _ = writeln!(out, "  | {v}");
        }
        let _ = writeln!(out, "  deriving DecidableEq, Repr");
        let _ = writeln!(out);
    }
    for (sname, sfields) in &ir.structs {
        let _ = writeln!(out, "structure {sname} where");
        for sf in sfields {
            let _ = writeln!(out, "  {} : {}", lean_ident(&sf.name), lean_type(&sf.ty, ir));
        }
        let _ = writeln!(out, "  deriving DecidableEq, Repr");
        let _ = writeln!(out);
    }

    let (set_enums, map_types) = collect_finite_collections(ir);
    for ename in &set_enums {
        if let Some(variants) = ir.enums.get(ename) {
            emit_lean_set_struct(&mut out, ename, variants);
        }
    }
    for (k_enum, v_ty) in &map_types {
        if let Some(kvariants) = ir.enums.get(k_enum) {
            emit_lean_map_struct(&mut out, k_enum, kvariants, v_ty, ir);
        }
    }

    for func in ir.functions.values() {
        let params: Vec<String> = func
            .params
            .iter()
            .map(|p| format!("({} : {})", lean_ident(&p.name), lean_type(&p.ty, ir)))
            .collect();
        let mut fenv = LeanEnv {
            fields: BTreeMap::new(),
            locals: BTreeMap::new(),
            field_types: BTreeMap::new(),
            local_types: BTreeMap::new(),
        };
        for p in &func.params {
            fenv.locals.insert(p.name.clone(), lean_ident(&p.name));
            fenv.local_types.insert(p.name.clone(), p.ty.clone());
        }
        let body = emit_lean_val_expr(&func.body, ir, &fenv, Some(&func.ret));
        let _ = writeln!(
            out,
            "@[simp] def {} {} : {} :=",
            lean_ident(&func.name),
            params.join(" "),
            lean_type(&func.ret, ir)
        );
        let _ = writeln!(out, "  {body}");
        let _ = writeln!(out);
    }

    let _ = writeln!(out, "structure {state_ty} where");
    for f in &ir.fields {
        let _ = writeln!(out, "  {} : {}", lean_ident(&f.name), lean_type(&f.ty, ir));
    }
    let _ = writeln!(out, "  deriving DecidableEq, Repr");
    let _ = writeln!(out);

    let init_env = LeanEnv {
        fields: BTreeMap::new(),
        locals: BTreeMap::new(),
        field_types: ir
            .fields
            .iter()
            .map(|f| (f.name.clone(), f.ty.clone()))
            .collect(),
        local_types: BTreeMap::new(),
    };
    let _ = writeln!(out, "@[simp] def initialState : {state_ty} := {{");
    for f in &ir.fields {
        let init = emit_lean_val_expr(&f.init, ir, &init_env, Some(&f.ty));
        let _ = writeln!(out, "  {} := {init}", lean_ident(&f.name));
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    if has_quorum {
        let _ = writeln!(out, "inductive QStatus where");
        let _ = writeln!(out, "  | Pending | Ok | Rejected | Ambiguous");
        let _ = writeln!(out, "  deriving DecidableEq, Repr");
        let _ = writeln!(out);
    }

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

    let _ = writeln!(out, "inductive CheckpointFrame where");
    let _ = writeln!(out, "  | Idle");
    for (_, cp) in &all_cps {
        let mut sig = String::new();
        for (lname, lty) in &cp.live_locals {
            let _ = write!(sig, " ({} : {})", lean_ident(lname), lean_type(lty, ir));
        }
        if let Some(qspec) = &cp.quorum {
            for bi in 0..qspec.branches.len() {
                let _ = write!(sig, " (q_{bi} : QStatus)");
            }
        } else if let Some(atys) = cp_arg_types.get(&cp.label) {
            for (ai, aty) in atys.iter().enumerate() {
                let _ = write!(sig, " (parg_{ai} : {})", lean_type(aty, ir));
            }
        }
        let _ = writeln!(out, "  | v{}_{}{sig}", ir.version, cp.label);
    }
    let _ = writeln!(out, "  deriving DecidableEq, Repr");
    let _ = writeln!(out);

    let _ = writeln!(out, "structure Machine where");
    let _ = writeln!(out, "  state : {state_ty}");
    for si in 0..k {
        let _ = writeln!(out, "  frame_{si} : CheckpointFrame");
    }
    let _ = writeln!(out, "  deriving DecidableEq, Repr");
    let _ = writeln!(out);

    let init_frames: Vec<String> = (0..k)
        .map(|si| format!("frame_{si} := CheckpointFrame.Idle"))
        .collect();
    let _ = writeln!(
        out,
        "@[simp] def initialMachine : Machine := {{ state := initialState, {} }}",
        init_frames.join(", ")
    );
    let _ = writeln!(out);

    let s_env = LeanEnv::for_state(ir, "__s");
    for inv in &ir.invariants {
        let _ = writeln!(out, "/-- {}: {} -/", inv.id, inv.description);
        let cond_b = emit_lean_val_expr(&inv.expr, ir, &s_env, Some(&TypeExpr::Bool));
        let fn_name = inv.id.to_lowercase();
        let _ = writeln!(out, "@[simp] def {fn_name} (__s : {state_ty}) : Bool :=");
        let _ = writeln!(out, "  {cond_b}");
        let _ = writeln!(out);
    }
    for inv in &ir.invariants {
        let fn_name = inv.id.to_lowercase();
        let _ = writeln!(
            out,
            "theorem initial_satisfies_{fn_name} : {fn_name} initialState = true := by decide"
        );
    }
    let _ = writeln!(out);

    let _ = writeln!(out, "@[simp] def SafetyInv (__m : Machine) : Prop :=");
    if ir.invariants.is_empty() {
        let _ = writeln!(out, "  True");
    } else {
        let m_env = LeanEnv::for_state(ir, "__m.state");
        let parts: Vec<String> = ir
            .invariants
            .iter()
            .map(|inv| format!("({})", emit_lean_prop_expr(&inv.expr, ir, &m_env)))
            .collect();
        let _ = writeln!(out, "  {}", parts.join(" ∧\n  "));
    }
    let _ = writeln!(out);

    // Collect single-frame transition constructors and lift to all k slots (interleaving concurrency)
    let base_ctors = build_unbounded_step_ctors(ir, &cp_arg_types);

    let _ = writeln!(
        out,
        "/-- Complete UNBOUNDED {k}-frame interleaving transition relation (no max_u64 cutoff). -/"
    );
    let _ = writeln!(out, "inductive Step : Machine → Machine → Prop where");
    if base_ctors.is_empty() {
        let _ = writeln!(out, "  | noop : False → Step initialMachine initialMachine");
    } else {
        for slot in 0..k {
            for c in &base_ctors {
                let mut binder_parts: Vec<String> = c
                    .binders
                    .iter()
                    .map(|(bn, bt)| format!("({bn} : {bt})"))
                    .collect();
                for oj in 0..k {
                    if oj != slot {
                        binder_parts.push(format!("(__other_{oj} : CheckpointFrame)"));
                    }
                }
                let src_fexpr =
                    format_frame_ctor_expr(ir.version, &c.src_frame, &c.src_frame_args);
                let src_fields: Vec<String> = (0..k)
                    .map(|j| {
                        if j == slot {
                            format!("frame_{j} := {src_fexpr}")
                        } else {
                            format!("frame_{j} := __other_{j}")
                        }
                    })
                    .collect();
                let dst_fields: Vec<String> = (0..k)
                    .map(|j| {
                        if j == slot {
                            format!("frame_{j} := {}", c.next_frame_expr)
                        } else {
                            format!("frame_{j} := __other_{j}")
                        }
                    })
                    .collect();
                let _ = writeln!(out, "  | s{slot}_{} {} :", c.name, binder_parts.join(" "));
                for prem in &c.premises {
                    let _ = writeln!(out, "      ({prem}) →");
                }
                let _ = writeln!(
                    out,
                    "      Step {{ state := {}, {} }} {{ state := {}, {} }}",
                    c.src_state_var,
                    src_fields.join(", "),
                    c.next_state_expr,
                    dst_fields.join(", ")
                );
            }
        }
    }
    let _ = writeln!(out);

    let _ = writeln!(out, "inductive Reachable : Machine → Prop where");
    let _ = writeln!(out, "  | init : Reachable initialMachine");
    let _ = writeln!(
        out,
        "  | step : ∀ {{m m'}}, Reachable m → Step m m' → Reachable m'"
    );
    let _ = writeln!(out);

    // Frame variants metadata
    let frame_variants: Vec<(String, Vec<(String, String)>)> = {
        let mut fv = vec![("Idle".to_string(), Vec::new())];
        for (_, cp) in &all_cps {
            let mut fargs = Vec::new();
            for (lname, lty) in &cp.live_locals {
                fargs.push((lean_ident(lname), lean_type(lty, ir)));
            }
            if let Some(qspec) = &cp.quorum {
                for bi in 0..qspec.branches.len() {
                    fargs.push((format!("q_{bi}"), "QStatus".to_string()));
                }
            } else if let Some(atys) = cp_arg_types.get(&cp.label) {
                for (ai, aty) in atys.iter().enumerate() {
                    fargs.push((format!("parg_{ai}"), lean_type(aty, ir)));
                }
            }
            fv.push((cp.label.clone(), fargs));
        }
        fv
    };
    let fv_by_name: BTreeMap<&str, &[(String, String)]> = frame_variants
        .iter()
        .map(|(n, a)| (n.as_str(), a.as_slice()))
        .collect();

    // Synthesize symmetric-closed k-slot shapes grouped by tuple of frame names
    let u64_rel_pairs = collect_relational_u64_pairs(ir);
    let rel_fields: BTreeSet<String> = u64_rel_pairs
        .iter()
        .flat_map(|(a, b)| [a.clone(), b.clone()])
        .collect();
    let u64_thresh = collect_safety_relevant_u64_thresholds(ir, &rel_fields);
    let shapes_by_tuple = synthesize_multislot_ind_shapes(
        ir,
        k,
        reachable_hints,
        &u64_thresh,
        &u64_rel_pairs,
        &cp_arg_types,
    );

    // Emit IndInv_<f0>__<f1>... for every reachable tuple (unreachable tuples evaluate directly to False in IndInv!)
    let tuple_key = |names: &[String]| names.join("__");

    let mut all_tuples: Vec<Vec<String>> = vec![Vec::new()];
    for _ in 0..k {
        let mut next = Vec::new();
        for cur in &all_tuples {
            for (fname, _) in &frame_variants {
                let mut t = cur.clone();
                t.push(fname.clone());
                next.push(t);
            }
        }
        all_tuples = next;
    }

    for tup in &all_tuples {
        let tk = tuple_key(tup);
        let mut sig = format!("(__s : {state_ty})");
        for (si, fname) in tup.iter().enumerate() {
            for (an, at) in fv_by_name[fname.as_str()] {
                let _ = write!(sig, " (s{si}_{an} : {at})");
            }
        }
        let _ = writeln!(out, "def IndInv_{tk} {sig} : Prop :=");
        match shapes_by_tuple.get(&tk) {
            Some(shapes) if !shapes.is_empty() => {
                let disj: Vec<String> = shapes
                    .iter()
                    .map(|conjs| {
                        if conjs.is_empty() {
                            "True".to_string()
                        } else {
                            format!("({})", conjs.join(" ∧ "))
                        }
                    })
                    .collect();
                let _ = writeln!(out, "  {}", emit_balanced_or(&disj));
            }
            _ => {
                let _ = writeln!(out, "  False");
            }
        }
        let _ = writeln!(out);
    }

    // Master `IndInv` dispatching on `(frame_0, ..., frame_{k-1})`
    let frame_accesses: Vec<String> = (0..k).map(|si| format!("__m.frame_{si}")).collect();
    let _ = writeln!(out, "def IndInv (__m : Machine) : Prop :=");
    let _ = writeln!(out, "  match {} with", frame_accesses.join(", "));
    for tup in &all_tuples {
        let tk = tuple_key(tup);
        let mut pats = Vec::new();
        let mut call_args = Vec::new();
        for (si, fname) in tup.iter().enumerate() {
            let arg_names: Vec<String> = fv_by_name[fname.as_str()]
                .iter()
                .map(|(an, _)| format!("s{si}_{an}"))
                .collect();
            pats.push(format_frame_ctor_expr(ir.version, fname, &arg_names));
            call_args.extend(arg_names);
        }
        let call_tail = if call_args.is_empty() {
            String::new()
        } else {
            format!(" {}", call_args.join(" "))
        };
        let _ = writeln!(
            out,
            "  | {} => IndInv_{tk} __m.state{call_tail}",
            pats.join(", ")
        );
    }
    let _ = writeln!(out);

    let mut simp_helpers: Vec<String> = vec![
        "-Option.isSome_eq_false_iff".to_string(),
        "-Option.isNone_eq_false_iff".to_string(),
    ];
    for ename in &set_enums {
        simp_helpers.push(format!("Set_{ename}.empty"));
        simp_helpers.push(format!("Set_{ename}.insert"));
        simp_helpers.push(format!("Set_{ename}.remove"));
        simp_helpers.push(format!("Set_{ename}.contains"));
        simp_helpers.push(format!("Set_{ename}.len"));
    }
    for (k_enum, v_ty) in &map_types {
        let mn = map_struct_name(k_enum, v_ty);
        simp_helpers.push(format!("{mn}.empty"));
        simp_helpers.push(format!("{mn}.insert"));
        simp_helpers.push(format!("{mn}.remove"));
        simp_helpers.push(format!("{mn}.contains_key"));
        simp_helpers.push(format!("{mn}.len"));
    }
    for func in ir.functions.values() {
        simp_helpers.push(lean_ident(&func.name));
    }
    let simp_list = format!(", {}", simp_helpers.join(", "));

    // Theorem 1: init_ind
    let idle_tk = tuple_key(&vec!["Idle".to_string(); k]);
    let _ = writeln!(out, "theorem init_ind : IndInv initialMachine := by");
    let _ = writeln!(
        out,
        "  simp [IndInv, IndInv_{idle_tk}, initialMachine, initialState{simp_list}]"
    );
    let _ = writeln!(out);

    // Theorem 2: ind_implies_safety
    let fr_vars: Vec<String> = (0..k).map(|si| format!("__fr_{si}")).collect();
    let _ = writeln!(
        out,
        "theorem ind_implies_safety : ∀ m, IndInv m → SafetyInv m := by"
    );
    let _ = writeln!(out, "  intro ⟨__s, {}⟩ hinv", fr_vars.join(", "));
    emit_nested_frame_cases_safety(
        &mut out,
        ir.version,
        0,
        k,
        &frame_variants,
        &shapes_by_tuple,
        &simp_list,
        &mut Vec::new(),
        2,
    );
    let _ = writeln!(out);

    // Per-slot, per-constructor preservation theorems
    for slot in 0..k {
        for c in &base_ctors {
            let mut sig_parts: Vec<String> = c
                .binders
                .iter()
                .map(|(bn, bt)| format!("({bn} : {bt})"))
                .collect();
            let other_slots: Vec<usize> = (0..k).filter(|&j| j != slot).collect();
            for &oj in &other_slots {
                sig_parts.push(format!("(__other_{oj} : CheckpointFrame)"));
            }
            let src_fexpr = format_frame_ctor_expr(ir.version, &c.src_frame, &c.src_frame_args);
            let src_fields: Vec<String> = (0..k)
                .map(|j| {
                    if j == slot {
                        format!("frame_{j} := {src_fexpr}")
                    } else {
                        format!("frame_{j} := __other_{j}")
                    }
                })
                .collect();
            let dst_fields: Vec<String> = (0..k)
                .map(|j| {
                    if j == slot {
                        format!("frame_{j} := {}", c.next_frame_expr)
                    } else {
                        format!("frame_{j} := __other_{j}")
                    }
                })
                .collect();
            sig_parts.push(format!(
                "(hinv : IndInv {{ state := {}, {} }})",
                c.src_state_var,
                src_fields.join(", ")
            ));
            for (pi, prem) in c.premises.iter().enumerate() {
                sig_parts.push(format!("(hp_{pi} : {prem})"));
            }
            let _ = writeln!(
                out,
                "private theorem pres_s{slot}_{} {} : IndInv {{ state := {}, {} }} := by",
                c.name,
                sig_parts.join(" "),
                c.next_state_expr,
                dst_fields.join(", ")
            );
            emit_nested_other_cases_pres(
                &mut out,
                ir,
                slot,
                k,
                &other_slots,
                0,
                c,
                &frame_variants,
                &shapes_by_tuple,
                &simp_list,
                &mut BTreeMap::new(),
                2,
            );
            let _ = writeln!(out);
        }
    }

    // Theorem 3: step_preserves_ind
    let _ = writeln!(
        out,
        "theorem step_preserves_ind : ∀ m m', IndInv m → Step m m' → IndInv m' := by"
    );
    let _ = writeln!(out, "  intro m m' hinv hstep");
    if base_ctors.is_empty() {
        let _ = writeln!(out, "  cases hstep with | noop hf => exact False.elim hf");
    } else {
        let _ = writeln!(out, "  cases hstep with");
        for slot in 0..k {
            for c in &base_ctors {
                let mut pat_args: Vec<String> = c.binders.iter().map(|(n, _)| n.clone()).collect();
                for oj in 0..k {
                    if oj != slot {
                        pat_args.push(format!("__other_{oj}"));
                    }
                }
                for pi in 0..c.premises.len() {
                    pat_args.push(format!("hp_{pi}"));
                }
                let mut call_args: Vec<String> = c.binders.iter().map(|(n, _)| n.clone()).collect();
                for oj in 0..k {
                    if oj != slot {
                        call_args.push(format!("__other_{oj}"));
                    }
                }
                call_args.push("hinv".to_string());
                for pi in 0..c.premises.len() {
                    call_args.push(format!("hp_{pi}"));
                }
                let _ = writeln!(
                    out,
                    "  | s{slot}_{} {} => exact pres_s{slot}_{} {}",
                    c.name,
                    pat_args.join(" "),
                    c.name,
                    call_args.join(" ")
                );
            }
        }
    }
    let _ = writeln!(out);

    // Theorem 4: UNBOUNDED CONCURRENT SAFETY
    let _ = writeln!(
        out,
        "/-- Main UNBOUNDED {k}-Frame Concurrent Safety Theorem (zero sorry, no max_u64 cutoff). -/"
    );
    let _ = writeln!(
        out,
        "theorem unbounded_safety : ∀ m, Reachable m → SafetyInv m := by"
    );
    let _ = writeln!(out, "  intro m hr");
    let _ = writeln!(out, "  exact ind_implies_safety m (by");
    let _ = writeln!(out, "    induction hr with");
    let _ = writeln!(out, "    | init => exact init_ind");
    let _ = writeln!(
        out,
        "    | step _ hstep ih => exact step_preserves_ind _ _ ih hstep)"
    );
    let _ = writeln!(out);

    for f in &ir.fields {
        if f.monotonic
            && f.ty == TypeExpr::U64
            && is_field_unconditionally_monotonic_in_ctors(&f.name, &base_ctors)
        {
            let fid = lean_ident(&f.name);
            let _ = writeln!(
                out,
                "theorem unbounded_calm_monotonic_{fid} : ∀ m m', Step m m' → m.state.{fid} ≤ m'.state.{fid} := by"
            );
            let _ = writeln!(out, "  intro m m' hstep");
            let _ = writeln!(out, "  cases hstep <;> dsimp <;> omega");
            let _ = writeln!(out);
        }
    }

    let _ = writeln!(out, "end {ns}V{}", ir.version);
    out
}

#[allow(clippy::too_many_arguments)]
fn emit_nested_frame_cases_safety(
    out: &mut String,
    version: u64,
    slot: usize,
    k: usize,
    frame_variants: &[(String, Vec<(String, String)>)],
    shapes_by_tuple: &BTreeMap<String, BTreeSet<Vec<String>>>,
    simp_list: &str,
    chosen: &mut Vec<String>,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    if slot == k {
        let tk = chosen.join("__");
        let has_shapes = shapes_by_tuple.get(&tk).is_some_and(|s| !s.is_empty());
        if !has_shapes {
            let _ = writeln!(out, "{pad}simp [IndInv, IndInv_{tk}] at hinv");
        } else {
            let _ = writeln!(out, "{pad}dsimp only [IndInv, IndInv_{tk}] at hinv");
            let _ = writeln!(out, "{pad}repeat (any_goals rcases hinv with hinv | hinv)");
            let _ = writeln!(
                out,
                "{pad}all_goals (simp_all [SafetyInv{simp_list}]; first | done | omega | grind)"
            );
        }
        return;
    }
    let _ = writeln!(out, "{pad}cases __fr_{slot} with");
    for (fname, fargs) in frame_variants {
        let pat_name = if fname == "Idle" {
            "Idle".to_string()
        } else {
            format!("v{version}_{fname}")
        };
        let anames: Vec<String> = fargs.iter().map(|(n, _)| format!("s{slot}_{n}")).collect();
        let bind_str = if anames.is_empty() {
            String::new()
        } else {
            format!(" {}", anames.join(" "))
        };
        let _ = writeln!(out, "{pad}| {pat_name}{bind_str} =>");
        chosen.push(fname.clone());
        emit_nested_frame_cases_safety(
            out,
            version,
            slot + 1,
            k,
            frame_variants,
            shapes_by_tuple,
            simp_list,
            chosen,
            indent + 4,
        );
        chosen.pop();
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_nested_other_cases_pres(
    out: &mut String,
    ir: &IrModule,
    active_slot: usize,
    k: usize,
    other_slots: &[usize],
    oidx: usize,
    c: &LeanCtorRecord,
    frame_variants: &[(String, Vec<(String, String)>)],
    shapes_by_tuple: &BTreeMap<String, BTreeSet<Vec<String>>>,
    simp_list: &str,
    chosen_others: &mut BTreeMap<usize, String>,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    if oidx == other_slots.len() {
        let mut src_names = Vec::with_capacity(k);
        let mut dst_names = Vec::with_capacity(k);
        for s in 0..k {
            if s == active_slot {
                src_names.push(c.src_frame.clone());
                dst_names.push(c.dst_frame.clone());
            } else {
                let oname = chosen_others[&s].clone();
                src_names.push(oname.clone());
                dst_names.push(oname);
            }
        }
        let src_tk = src_names.join("__");
        let dst_tk = dst_names.join("__");
        let src_has_shapes = shapes_by_tuple.get(&src_tk).is_some_and(|s| !s.is_empty());
        if !src_has_shapes {
            let _ = writeln!(out, "{pad}simp [IndInv, IndInv_{src_tk}] at hinv");
        } else {
            let _ = writeln!(out, "{pad}dsimp only [IndInv, IndInv_{src_tk}] at hinv");
            for (bn, bt) in &c.binders {
                if (bn.starts_with("__p_") || bn.starts_with("__rv_"))
                    && (bt == "Bool" || ir.enums.contains_key(bt))
                {
                    let _ = writeln!(out, "{pad}all_goals cases {bn}");
                }
            }
            let _ = writeln!(out, "{pad}repeat (any_goals rcases hinv with hinv | hinv)");
            let _ = writeln!(
                out,
                "{pad}all_goals first | (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff]; done) | omega | (simp_all [IndInv, IndInv_{dst_tk}{simp_list}]; first | done | omega | grind)"
            );
        }
        return;
    }
    let oslot = other_slots[oidx];
    let _ = writeln!(out, "{pad}cases __other_{oslot} with");
    for (fname, fargs) in frame_variants {
        let pat_name = if fname == "Idle" {
            "Idle".to_string()
        } else {
            format!("v{}_{fname}", ir.version)
        };
        let anames: Vec<String> = fargs
            .iter()
            .map(|(n, _)| format!("__o{oslot}_{n}"))
            .collect();
        let bind_str = if anames.is_empty() {
            String::new()
        } else {
            format!(" {}", anames.join(" "))
        };
        let _ = writeln!(out, "{pad}| {pat_name}{bind_str} =>");
        chosen_others.insert(oslot, fname.clone());
        emit_nested_other_cases_pres(
            out,
            ir,
            active_slot,
            k,
            other_slots,
            oidx + 1,
            c,
            frame_variants,
            shapes_by_tuple,
            simp_list,
            chosen_others,
            indent + 4,
        );
        chosen_others.remove(&oslot);
    }
}

fn synthesize_multislot_ind_shapes(
    ir: &IrModule,
    k: usize,
    reachable: &[MachineState],
    u64_thresh: &BTreeMap<String, u64>,
    u64_rel_pairs: &BTreeSet<(String, String)>,
    cp_arg_types: &BTreeMap<String, Vec<TypeExpr>>,
) -> BTreeMap<String, BTreeSet<Vec<String>>> {
    let mut by_tuple: BTreeMap<String, BTreeSet<Vec<String>>> = BTreeMap::new();
    let slot_indices: Vec<usize> = (0..k).collect();
    let slot_perms = index_permutations(&slot_indices);

    for st in reachable {
        let mut base_state_conjs = Vec::new();
        let mut state_u64_vals: BTreeMap<String, (String, u64)> = BTreeMap::new();
        for f in &ir.fields {
            if let Some(val) = st.fields.get(&f.name) {
                let lhs = format!("__s.{}", lean_ident(&f.name));
                if let Value::U64(n) = val {
                    state_u64_vals.insert(f.name.clone(), (lhs.clone(), *n));
                }
                emit_val_abs_constraints(&lhs, &f.name, val, &f.ty, ir, u64_thresh, &mut base_state_conjs);
            }
        }
        // State-level relational u64 constraints
        for (a, b) in u64_rel_pairs {
            if let (Some((la, va)), Some((lb, vb))) = (state_u64_vals.get(a), state_u64_vals.get(b)) {
                if va == vb {
                    base_state_conjs.push(format!("{la} = {lb}"));
                } else if va < vb {
                    base_state_conjs.push(format!("{la} < {lb}"));
                } else {
                    base_state_conjs.push(format!("{lb} < {la}"));
                }
            }
        }

        // Pad active_frames to k slots and close under S_k slot permutations
        let padded: Vec<Option<&crate::checker::ActiveFrame>> = (0..k)
            .map(|i| st.active_frames.get(i))
            .collect();

        for perm in &slot_perms {
            let mut tup_names = Vec::with_capacity(k);
            let mut conjs_variants: Vec<Vec<String>> = vec![base_state_conjs.clone()];
            for (dst_slot, &src_idx) in perm.iter().enumerate() {
                match padded[src_idx] {
                    None => tup_names.push("Idle".to_string()),
                    Some(fr) => {
                        tup_names.push(fr.checkpoint.clone());
                        if let Some((_, cp)) = ir.find_checkpoint(&fr.checkpoint) {
                            let mut slot_conjs = Vec::new();
                            for (lname, lty) in &cp.live_locals {
                                if let Some(lval) = fr.locals.get(lname) {
                                    let lid = format!("s{dst_slot}_{}", lean_ident(lname));
                                    emit_val_abs_constraints(&lid, lname, lval, lty, ir, u64_thresh, &mut slot_conjs);
                                }
                            }
                            if cp.quorum.is_some() {
                                let base_qs: Vec<&'static str> = fr
                                    .quorum_branches
                                    .iter()
                                    .map(|br| match br.status {
                                        QuorumBranchStatus::Pending => "QStatus.Pending",
                                        QuorumBranchStatus::Ok => "QStatus.Ok",
                                        QuorumBranchStatus::Rejected => "QStatus.Rejected",
                                        QuorumBranchStatus::Ambiguous => "QStatus.Ambiguous",
                                    })
                                    .collect();
                                let mut groups: BTreeMap<(&str, &Vec<Value>), Vec<usize>> = BTreeMap::new();
                                for (bi, br) in fr.quorum_branches.iter().enumerate() {
                                    groups.entry((br.effect.as_str(), &br.args)).or_default().push(bi);
                                }
                                let mut tuples: BTreeSet<Vec<&'static str>> = BTreeSet::new();
                                tuples.insert(base_qs);
                                for idxs in groups.values() {
                                    if idxs.len() > 1 && idxs.len() <= 4 {
                                        let qperms = index_permutations(idxs);
                                        let cur: Vec<Vec<&'static str>> = tuples.iter().cloned().collect();
                                        for tup in cur {
                                            for qp in &qperms {
                                                let mut nt = tup.clone();
                                                for (&d, &s) in idxs.iter().zip(qp.iter()) {
                                                    nt[d] = tup[s];
                                                }
                                                tuples.insert(nt);
                                            }
                                        }
                                    }
                                }
                                let mut expanded = Vec::new();
                                for cv in &conjs_variants {
                                    for qt in &tuples {
                                        let mut nc = cv.clone();
                                        nc.extend(slot_conjs.iter().cloned());
                                        for (bi, qs) in qt.iter().enumerate() {
                                            nc.push(format!("s{dst_slot}_q_{bi} = {qs}"));
                                        }
                                        expanded.push(nc);
                                    }
                                }
                                conjs_variants = expanded;
                            } else {
                                if let Some(atys) = cp_arg_types.get(&cp.label) {
                                    for (ai, (aval, aty)) in fr.pending_args.iter().zip(atys.iter()).enumerate() {
                                        emit_val_abs_constraints(
                                            &format!("s{dst_slot}_parg_{ai}"),
                                            "",
                                            aval,
                                            aty,
                                            ir,
                                            u64_thresh,
                                            &mut slot_conjs,
                                        );
                                    }
                                }
                                for cv in &mut conjs_variants {
                                    cv.extend(slot_conjs.iter().cloned());
                                }
                            }
                        }
                    }
                }
            }
            let tk = tup_names.join("__");
            let entry = by_tuple.entry(tk).or_default();
            for cv in conjs_variants {
                entry.insert(cv);
            }
        }
    }
    by_tuple
}

fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        if t.starts_with('(') && t.ends_with(')') {
            let mut depth = 0i32;
            let mut wraps_all = true;
            for (i, ch) in t.char_indices() {
                match ch {
                    '(' => depth += 1,
                    ')' => {
                        depth -= 1;
                        if depth == 0 && i + 1 < t.len() {
                            wraps_all = false;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if wraps_all && depth == 0 {
                s = &t[1..t.len() - 1];
                continue;
            }
        }
        return t;
    }
}

fn is_field_unconditionally_monotonic_in_ctors(
    fname: &str,
    ctors: &[LeanCtorRecord],
) -> bool {
    let fid = lean_ident(fname);
    let pat_assign = format!("{fid} :=");
    for c in ctors {
        if let Some(pos) = c.next_state_expr.find(&pat_assign) {
            let after = &c.next_state_expr[pos + pat_assign.len()..];
            let raw_rhs = after
                .split([',', '}'])
                .next()
                .unwrap_or("")
                .trim();
            let rhs = strip_outer_parens(raw_rhs);
            let self_ref = format!("{}.{fid}", c.src_state_var);
            let ok = rhs == self_ref
                || rhs.starts_with(&format!("({self_ref}) +"))
                || rhs.starts_with(&format!("({self_ref} +"))
                || rhs.starts_with(&format!("{self_ref} +"));
            if !ok {
                return false;
            }
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Unbounded Step Constructor Generation
// ---------------------------------------------------------------------------

pub(crate) fn build_unbounded_step_ctors(
    ir: &IrModule,
    cp_arg_types: &BTreeMap<String, Vec<TypeExpr>>,
) -> Vec<LeanCtorRecord> {
    let mut ctors = Vec::new();
    let mut used_names: BTreeSet<String> = BTreeSet::new();
    let mut fresh_name = |base: String| -> String {
        if used_names.insert(base.clone()) {
            return base;
        }
        let mut k = 1usize;
        loop {
            let cand = format!("{base}_{k}");
            if used_names.insert(cand.clone()) {
                return cand;
            }
            k += 1;
        }
    };

    // 0. Lease `@clock` drift transitions
    for sf in &ir.fields {
        if sf.lease
            && let TypeExpr::Named(en) = &sf.ty
        {
            for (from_v, to_v) in [
                ("Valid", "Uncertain"),
                ("Valid", "Expired"),
                ("Uncertain", "Expired"),
            ] {
                let fid = lean_ident(&sf.name);
                // Lease clock drift can fire in ANY frame
                let mut frames_all: Vec<(String, Vec<(String, String)>)> =
                    vec![("Idle".to_string(), Vec::new())];
                for (_, cp) in ir.all_checkpoints() {
                    frames_all.push((cp.label.clone(), cp_frame_binders(ir, cp, cp_arg_types)));
                }
                for (fname, fbinders) in frames_all {
                    let mut binders = vec![("__s".to_string(), ir.state_name.clone())];
                    let farg_names: Vec<String> = fbinders.iter().map(|(n, _)| n.clone()).collect();
                    binders.extend(fbinders);
                    let fexpr = format_frame_ctor_expr(ir.version, &fname, &farg_names);
                    ctors.push(LeanCtorRecord {
                        name: fresh_name(format!("clock_{}_{from_v}_to_{to_v}_{fname}", sf.name)),
                        src_frame: fname.clone(),
                        dst_frame: fname,
                        binders,
                        premises: vec![format!("__s.{fid} = {en}.{from_v}")],
                        next_state_expr: format!("{{ __s with {fid} := {en}.{to_v} }}"),
                        next_frame_expr: fexpr,
                        src_state_var: "__s".to_string(),
                        src_frame_args: farg_names,
                    });
                }
            }
        }
    }

    // 1. Flow start transitions (from Idle)
    for flow in &ir.flows {
        let mut env = LeanEnv::for_state(ir, "__s");
        let mut base_binders = vec![("__s".to_string(), ir.state_name.clone())];
        for p in &flow.params {
            let pn = format!("__p_{}", p.name);
            env.locals.insert(p.name.clone(), pn.clone());
            env.local_types.insert(p.name.clone(), p.ty.clone());
            base_binders.push((pn, lean_type(&p.ty, ir)));
        }
        let mut base_prems = Vec::new();
        if let Some(req) = &flow.requires {
            base_prems.push(emit_lean_prop_expr(req, ir, &env));
        }
        let paths = flatten_lean_actions(ir, &flow.start, env, base_prems);
        for (pi, path) in paths.into_iter().enumerate() {
            let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
            let next_state_expr = render_state_update(ir, "__s", &path.fields);
            ctors.push(LeanCtorRecord {
                name: fresh_name(format!("flow_{}_p{pi}", flow.name)),
                src_frame: "Idle".to_string(),
                dst_frame,
                binders: base_binders.clone(),
                premises: path.guards,
                next_state_expr,
                next_frame_expr,
                src_state_var: "__s".to_string(),
                src_frame_args: Vec::new(),
            });
        }
    }

    // 2. Checkpoint transitions
    for (_, cp) in ir.all_checkpoints() {
        let fbinders = cp_frame_binders(ir, cp, cp_arg_types);
        let farg_names: Vec<String> = fbinders.iter().map(|(n, _)| n.clone()).collect();
        let make_cp_env = || -> LeanEnv {
            let mut env = LeanEnv::for_state(ir, "__s");
            for (lname, lty) in &cp.live_locals {
                env.locals.insert(lname.clone(), lean_ident(lname));
                env.local_types.insert(lname.clone(), lty.clone());
            }
            env
        };

        // 2-I. Interrupts
        for intr in &cp.interrupts {
            let paths = flatten_lean_actions(ir, &intr.actions, make_cp_env(), Vec::new());
            for (pi, path) in paths.into_iter().enumerate() {
                let mut binders = vec![("__s".to_string(), ir.state_name.clone())];
                binders.extend(fbinders.clone());
                let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
                ctors.push(LeanCtorRecord {
                    name: fresh_name(format!("cp_{}_intr_{}_p{pi}", cp.label, intr.name)),
                    src_frame: cp.label.clone(),
                    dst_frame,
                    binders,
                    premises: path.guards,
                    next_state_expr: render_state_update(ir, "__s", &path.fields),
                    next_frame_expr,
                    src_state_var: "__s".to_string(),
                    src_frame_args: farg_names.clone(),
                });
            }
        }

        // 2-Q. Quorum checkpoint
        if let Some(qspec) = &cp.quorum {
            emit_quorum_step_ctors(
                ir,
                cp,
                qspec.required,
                &qspec.branches,
                &fbinders,
                &farg_names,
                &mut ctors,
                &mut fresh_name,
            );
            continue;
        }

        let Some(eff) = ir.effects.get(&cp.effect) else {
            continue;
        };
        let pargs: Vec<String> = (0..eff.params.len()).map(|ai| format!("parg_{ai}")).collect();

        // 2a. Ok (matches ILVM `sample_effect_return`: fresh echo of `parg_0` when first param type
        // equals `eff.ret` for Bool/U64/Enum; otherwise unbounded universally quantified `rv : RetTy`).
        let echo_first_arg = eff.params.first().is_some_and(|p0| {
            p0.ty == eff.ret
                && match &eff.ret {
                    TypeExpr::Bool | TypeExpr::U64 => true,
                    TypeExpr::Named(en) => ir.enums.contains_key(en),
                    _ => false,
                }
        });
        {
            let mut binders = vec![("__s".to_string(), ir.state_name.clone())];
            binders.extend(fbinders.clone());
            let mut env_ok = apply_effect_lean(ir, eff, &pargs, make_cp_env());
            if let Some((bname, bty)) = &cp.bind {
                if echo_first_arg {
                    env_ok.locals.insert(bname.clone(), "parg_0".to_string());
                    env_ok.local_types.insert(bname.clone(), bty.clone());
                } else {
                    let rv_var = format!("__rv_{bname}");
                    binders.push((rv_var.clone(), lean_type(bty, ir)));
                    env_ok.locals.insert(bname.clone(), rv_var);
                    env_ok.local_types.insert(bname.clone(), bty.clone());
                }
            }
            let paths = flatten_lean_actions(ir, &cp.on_ok, env_ok, Vec::new());
            for (pi, path) in paths.into_iter().enumerate() {
                let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
                ctors.push(LeanCtorRecord {
                    name: fresh_name(format!("cp_{}_ok_p{pi}", cp.label)),
                    src_frame: cp.label.clone(),
                    dst_frame,
                    binders: binders.clone(),
                    premises: path.guards,
                    next_state_expr: render_state_update(ir, "__s", &path.fields),
                    next_frame_expr,
                    src_state_var: "__s".to_string(),
                    src_frame_args: farg_names.clone(),
                });
            }
            // If `idempotent(key)` with non-idempotent `apply` (e.g., counter increment): also include
            // duplicate-key branch where `apply` is skipped. For already-idempotent `apply` (like
            // `SetInsert`/`SetRemove`/`MapInsert`/constant `Assign`), re-running `apply` is identical
            // to skipping it after prior execution, whereas skipping it BEFORE first execution is spurious!
            if eff.idempotent_key.is_some() && !eff.apply.is_empty() && !is_apply_idempotent(&eff.apply) {
                let mut binders_dup = vec![("__s".to_string(), ir.state_name.clone())];
                binders_dup.extend(fbinders.clone());
                let mut env_dup = make_cp_env();
                if let Some((bname, bty)) = &cp.bind {
                    if echo_first_arg {
                        env_dup.locals.insert(bname.clone(), "parg_0".to_string());
                        env_dup.local_types.insert(bname.clone(), bty.clone());
                    } else {
                        let rv_var = format!("__rv_{bname}");
                        binders_dup.push((rv_var.clone(), lean_type(bty, ir)));
                        env_dup.locals.insert(bname.clone(), rv_var);
                        env_dup.local_types.insert(bname.clone(), bty.clone());
                    }
                }
                let paths_dup = flatten_lean_actions(ir, &cp.on_ok, env_dup, Vec::new());
                for (pi, path) in paths_dup.into_iter().enumerate() {
                    let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
                    ctors.push(LeanCtorRecord {
                        name: fresh_name(format!("cp_{}_ok_idemp_p{pi}", cp.label)),
                        src_frame: cp.label.clone(),
                        dst_frame,
                        binders: binders_dup.clone(),
                        premises: path.guards,
                        next_state_expr: render_state_update(ir, "__s", &path.fields),
                        next_frame_expr,
                        src_state_var: "__s".to_string(),
                        src_frame_args: farg_names.clone(),
                    });
                }
            }
        }

        // 2a-stale. StaleRead (already subsumed by unbounded `rv` if readonly has no apply,
        // emitted explicitly for clarity when stale_allowed)
        if eff.kind == EffectKind::ReadOnly && eff.stale_allowed && cp.bind.is_some() {
            let mut binders = vec![("__s".to_string(), ir.state_name.clone())];
            binders.extend(fbinders.clone());
            let mut env_st = make_cp_env();
            if let Some((bname, bty)) = &cp.bind {
                let sv_var = format!("__sv_{bname}");
                binders.push((sv_var.clone(), lean_type(bty, ir)));
                env_st.locals.insert(bname.clone(), sv_var);
                env_st.local_types.insert(bname.clone(), bty.clone());
            }
            let paths = flatten_lean_actions(ir, &cp.on_ok, env_st, Vec::new());
            for (pi, path) in paths.into_iter().enumerate() {
                let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
                ctors.push(LeanCtorRecord {
                    name: fresh_name(format!("cp_{}_stale_p{pi}", cp.label)),
                    src_frame: cp.label.clone(),
                    dst_frame,
                    binders: binders.clone(),
                    premises: path.guards,
                    next_state_expr: render_state_update(ir, "__s", &path.fields),
                    next_frame_expr,
                    src_state_var: "__s".to_string(),
                    src_frame_args: farg_names.clone(),
                });
            }
        }

        // 2b. Rejected (or typed Rejected(code))
        {
            let mut binders = vec![("__s".to_string(), ir.state_name.clone())];
            binders.extend(fbinders.clone());
            let mut env_rej = make_cp_env();
            if let Some((rname, rty)) = &cp.rejected_bind {
                let rv = format!("__err_{rname}");
                binders.push((rv.clone(), lean_type(rty, ir)));
                env_rej.locals.insert(rname.clone(), rv);
                env_rej.local_types.insert(rname.clone(), rty.clone());
            }
            let paths = flatten_lean_actions(ir, &cp.on_rejected, env_rej, Vec::new());
            for (pi, path) in paths.into_iter().enumerate() {
                let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
                ctors.push(LeanCtorRecord {
                    name: fresh_name(format!("cp_{}_rej_p{pi}", cp.label)),
                    src_frame: cp.label.clone(),
                    dst_frame,
                    binders: binders.clone(),
                    premises: path.guards,
                    next_state_expr: render_state_update(ir, "__s", &path.fields),
                    next_frame_expr,
                    src_state_var: "__s".to_string(),
                    src_frame_args: farg_names.clone(),
                });
            }
        }

        // 2c. Ambiguous(applied=false)
        {
            let mut binders = vec![("__s".to_string(), ir.state_name.clone())];
            binders.extend(fbinders.clone());
            let paths = flatten_lean_actions(ir, &cp.on_ambiguous, make_cp_env(), Vec::new());
            for (pi, path) in paths.into_iter().enumerate() {
                let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
                ctors.push(LeanCtorRecord {
                    name: fresh_name(format!("cp_{}_amb0_p{pi}", cp.label)),
                    src_frame: cp.label.clone(),
                    dst_frame,
                    binders: binders.clone(),
                    premises: path.guards,
                    next_state_expr: render_state_update(ir, "__s", &path.fields),
                    next_frame_expr,
                    src_state_var: "__s".to_string(),
                    src_frame_args: farg_names.clone(),
                });
            }
        }

        // 2d. Ambiguous(applied=true) & 2e. Cancel(applied=true)
        if eff.kind == EffectKind::Mutating && !eff.apply.is_empty() {
            let mut binders = vec![("__s".to_string(), ir.state_name.clone())];
            binders.extend(fbinders.clone());
            let env_amb1 = apply_effect_lean(ir, eff, &pargs, make_cp_env());
            let paths = flatten_lean_actions(ir, &cp.on_ambiguous, env_amb1.clone(), Vec::new());
            for (pi, path) in paths.into_iter().enumerate() {
                let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
                ctors.push(LeanCtorRecord {
                    name: fresh_name(format!("cp_{}_amb1_p{pi}", cp.label)),
                    src_frame: cp.label.clone(),
                    dst_frame,
                    binders: binders.clone(),
                    premises: path.guards,
                    next_state_expr: render_state_update(ir, "__s", &path.fields),
                    next_frame_expr,
                    src_state_var: "__s".to_string(),
                    src_frame_args: farg_names.clone(),
                });
            }

            // Cancel(applied=true): keeps checkpoint parked
            let fexpr = format_frame_ctor_expr(ir.version, &cp.label, &farg_names);
            ctors.push(LeanCtorRecord {
                name: fresh_name(format!("cp_{}_cancel1", cp.label)),
                src_frame: cp.label.clone(),
                dst_frame: cp.label.clone(),
                binders,
                premises: Vec::new(),
                next_state_expr: render_state_update(ir, "__s", &env_amb1.fields),
                next_frame_expr: fexpr,
                src_state_var: "__s".to_string(),
                src_frame_args: farg_names.clone(),
            });
        }
    }

    ctors
}

#[allow(clippy::too_many_arguments)]
fn emit_quorum_step_ctors(
    ir: &IrModule,
    cp: &IrCheckpoint,
    required: usize,
    branches: &[crate::ir::IrQuorumBranch],
    fbinders: &[(String, String)],
    farg_names: &[String],
    ctors: &mut Vec<LeanCtorRecord>,
    fresh_name: &mut impl FnMut(String) -> String,
) {
    let n = branches.len();
    let make_cp_env = || -> LeanEnv {
        let mut env = LeanEnv::for_state(ir, "__s");
        for (lname, lty) in &cp.live_locals {
            env.locals.insert(lname.clone(), lean_ident(lname));
            env.local_types.insert(lname.clone(), lty.clone());
        }
        env
    };

    for (bi, br) in branches.iter().enumerate() {
        let Some(eff) = ir.effects.get(&br.effect) else {
            continue;
        };
        let base_env = make_cp_env();
        let arg_exprs: Vec<String> = br
            .args
            .iter()
            .zip(eff.params.iter())
            .map(|(a, p)| emit_lean_val_expr(a, ir, &base_env, Some(&p.ty)))
            .collect();

        let mut outcomes: Vec<(&str, &str, bool)> = vec![
            ("ok", "QStatus.Ok", true),
            ("rej", "QStatus.Rejected", false),
            ("amb0", "QStatus.Ambiguous", false),
        ];
        if eff.kind == EffectKind::Mutating && !eff.apply.is_empty() {
            outcomes.push(("amb1", "QStatus.Ambiguous", true));
        }

        for (tag, next_qstatus, do_apply) in outcomes {
            let env_post = if do_apply {
                apply_effect_lean(ir, eff, &arg_exprs, make_cp_env())
            } else {
                make_cp_env()
            };

            // Build Lean count expressions for post-branch statuses
            let q_expr = |j: usize| -> String {
                if j == bi {
                    next_qstatus.to_string()
                } else {
                    format!("q_{j}")
                }
            };
            let count_status = |st: &str| -> String {
                let terms: Vec<String> = (0..n)
                    .map(|j| format!("(if {} == {st} then 1 else 0)", q_expr(j)))
                    .collect();
                format!("({})", terms.join(" + "))
            };
            let ok_c = count_status("QStatus.Ok");
            let pend_c = count_status("QStatus.Pending");
            let amb_c = count_status("QStatus.Ambiguous");

            let pend_prem = format!("q_{bi} = QStatus.Pending");

            // Case 1: QuorumMet (`ok_c >= required`)
            if next_qstatus == "QStatus.Ok" {
                let paths = flatten_lean_actions(
                    ir,
                    &cp.on_ok,
                    env_post.clone(),
                    vec![pend_prem.clone(), format!("{ok_c} ≥ {required}")],
                );
                for (pi, path) in paths.into_iter().enumerate() {
                    let mut binders = vec![("__s".to_string(), ir.state_name.clone())];
                    binders.extend(fbinders.iter().cloned());
                    let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
                    ctors.push(LeanCtorRecord {
                        name: fresh_name(format!("cp_{}_q{bi}_{tag}_met_p{pi}", cp.label)),
                        src_frame: cp.label.clone(),
                        dst_frame,
                        binders,
                        premises: path.guards,
                        next_state_expr: render_state_update(ir, "__s", &path.fields),
                        next_frame_expr,
                        src_state_var: "__s".to_string(),
                        src_frame_args: farg_names.to_vec(),
                    });
                }
            }

            // Case 2a: Failed with Ambiguous (`ok_c + pend_c < required ∧ amb_c > 0`)
            if next_qstatus != "QStatus.Ok" {
                let paths = flatten_lean_actions(
                    ir,
                    &cp.on_ambiguous,
                    env_post.clone(),
                    vec![
                        pend_prem.clone(),
                        format!("{ok_c} < {required}"),
                        format!("{ok_c} + {pend_c} < {required}"),
                        format!("{amb_c} > 0"),
                    ],
                );
                for (pi, path) in paths.into_iter().enumerate() {
                    let mut binders = vec![("__s".to_string(), ir.state_name.clone())];
                    binders.extend(fbinders.iter().cloned());
                    let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
                    ctors.push(LeanCtorRecord {
                        name: fresh_name(format!("cp_{}_q{bi}_{tag}_failamb_p{pi}", cp.label)),
                        src_frame: cp.label.clone(),
                        dst_frame,
                        binders,
                        premises: path.guards,
                        next_state_expr: render_state_update(ir, "__s", &path.fields),
                        next_frame_expr,
                        src_state_var: "__s".to_string(),
                        src_frame_args: farg_names.to_vec(),
                    });
                }

                // Case 2b: QuorumFailed without Ambiguous (`ok_c + pend_c < required ∧ amb_c = 0`)
                if next_qstatus == "QStatus.Rejected" {
                    let paths = flatten_lean_actions(
                        ir,
                        &cp.on_rejected,
                        env_post.clone(),
                        vec![
                            pend_prem.clone(),
                            format!("{ok_c} < {required}"),
                            format!("{ok_c} + {pend_c} < {required}"),
                            format!("{amb_c} = 0"),
                        ],
                    );
                    for (pi, path) in paths.into_iter().enumerate() {
                        let mut binders = vec![("__s".to_string(), ir.state_name.clone())];
                        binders.extend(fbinders.iter().cloned());
                        let (dst_frame, next_frame_expr) =
                            render_next_frame(ir.version, &path.parked);
                        ctors.push(LeanCtorRecord {
                            name: fresh_name(format!("cp_{}_q{bi}_{tag}_failrej_p{pi}", cp.label)),
                            src_frame: cp.label.clone(),
                            dst_frame,
                            binders,
                            premises: path.guards,
                            next_state_expr: render_state_update(ir, "__s", &path.fields),
                            next_frame_expr,
                            src_state_var: "__s".to_string(),
                            src_frame_args: farg_names.to_vec(),
                        });
                    }
                }
            }

            // Case 3: Still pending (`ok_c < required ∧ ok_c + pend_c ≥ required`)
            {
                let mut binders = vec![("__s".to_string(), ir.state_name.clone())];
                binders.extend(fbinders.iter().cloned());
                let mut next_fargs = farg_names.to_vec();
                let q_offset = cp.live_locals.len();
                next_fargs[q_offset + bi] = next_qstatus.to_string();
                let next_fexpr = format_frame_ctor_expr(ir.version, &cp.label, &next_fargs);
                ctors.push(LeanCtorRecord {
                    name: fresh_name(format!("cp_{}_q{bi}_{tag}_step", cp.label)),
                    src_frame: cp.label.clone(),
                    dst_frame: cp.label.clone(),
                    binders,
                    premises: vec![
                        pend_prem.clone(),
                        format!("{ok_c} < {required}"),
                        format!("{ok_c} + {pend_c} ≥ {required}"),
                    ],
                    next_state_expr: render_state_update(ir, "__s", &env_post.fields),
                    next_frame_expr: next_fexpr,
                    src_state_var: "__s".to_string(),
                    src_frame_args: farg_names.to_vec(),
                });
            }
        }

        // Cancel(applied=true) on pending mutating quorum branch
        if eff.kind == EffectKind::Mutating && !eff.apply.is_empty() {
            let mut binders = vec![("__s".to_string(), ir.state_name.clone())];
            binders.extend(fbinders.iter().cloned());
            let env_c = apply_effect_lean(ir, eff, &arg_exprs, make_cp_env());
            let fexpr = format_frame_ctor_expr(ir.version, &cp.label, farg_names);
            ctors.push(LeanCtorRecord {
                name: fresh_name(format!("cp_{}_q{bi}_cancel1", cp.label)),
                src_frame: cp.label.clone(),
                dst_frame: cp.label.clone(),
                binders,
                premises: vec![format!("q_{bi} = QStatus.Pending")],
                next_state_expr: render_state_update(ir, "__s", &env_c.fields),
                next_frame_expr: fexpr,
                src_state_var: "__s".to_string(),
                src_frame_args: farg_names.to_vec(),
            });
        }
    }
}

pub(crate) fn cp_frame_binders(
    ir: &IrModule,
    cp: &IrCheckpoint,
    cp_arg_types: &BTreeMap<String, Vec<TypeExpr>>,
) -> Vec<(String, String)> {
    let mut b = Vec::new();
    for (lname, lty) in &cp.live_locals {
        b.push((lean_ident(lname), lean_type(lty, ir)));
    }
    if let Some(qspec) = &cp.quorum {
        for bi in 0..qspec.branches.len() {
            b.push((format!("q_{bi}"), "QStatus".to_string()));
        }
    } else if let Some(atys) = cp_arg_types.get(&cp.label) {
        for (ai, aty) in atys.iter().enumerate() {
            b.push((format!("parg_{ai}"), lean_type(aty, ir)));
        }
    }
    b
}

pub(crate) fn render_next_frame(version: u64, parked: &Option<LeanParked>) -> (String, String) {
    match parked {
        None => ("Idle".to_string(), "CheckpointFrame.Idle".to_string()),
        Some(pk) => {
            let mut args: Vec<String> = pk.locals.iter().map(|(_, v)| format!("({v})")).collect();
            if pk.quorum_len > 0 {
                for _ in 0..pk.quorum_len {
                    args.push("QStatus.Pending".to_string());
                }
            } else {
                for a in &pk.pending_args {
                    args.push(format!("({a})"));
                }
            }
            (
                pk.label.clone(),
                format_frame_ctor_expr(version, &pk.label, &args),
            )
        }
    }
}

pub(crate) fn format_frame_ctor_expr(version: u64, frame_name: &str, args: &[String]) -> String {
    if frame_name == "Idle" {
        return "CheckpointFrame.Idle".to_string();
    }
    if args.is_empty() {
        format!("CheckpointFrame.v{version}_{frame_name}")
    } else {
        format!("CheckpointFrame.v{version}_{frame_name} {}", args.join(" "))
    }
}

pub(crate) fn render_state_update(ir: &IrModule, base_var: &str, fields: &BTreeMap<String, String>) -> String {
    let mut updates = Vec::new();
    for f in &ir.fields {
        let fid = lean_ident(&f.name);
        let orig = format!("{base_var}.{fid}");
        if let Some(rhs) = fields.get(&f.name)
            && rhs != &orig
        {
            updates.push(format!("{fid} := {rhs}"));
        }
    }
    if updates.is_empty() {
        base_var.to_string()
    } else {
        format!("{{ {base_var} with {} }}", updates.join(", "))
    }
}

pub(crate) fn is_apply_idempotent(stmts: &[Stmt]) -> bool {
    let mut written: BTreeSet<&str> = BTreeSet::new();
    for s in stmts {
        match s {
            Stmt::SetInsert { field, expr, .. } | Stmt::SetRemove { field, expr, .. } => {
                if expr_mentions_any(expr, &written) {
                    return false;
                }
                written.insert(field.as_str());
            }
            Stmt::MapInsert {
                field, key, value, ..
            } => {
                if expr_mentions_any(key, &written) || expr_mentions_any(value, &written) {
                    return false;
                }
                written.insert(field.as_str());
            }
            Stmt::Assign { field, expr, .. } => {
                let mut check_set = written.clone();
                check_set.insert(field.as_str());
                if expr_mentions_any(expr, &check_set) {
                    return false;
                }
                written.insert(field.as_str());
            }
            _ => return false,
        }
    }
    true
}

fn expr_mentions_any(expr: &Expr, names: &BTreeSet<&str>) -> bool {
    if names.is_empty() {
        return false;
    }
    match expr {
        Expr::Ident(n) => names.contains(n.as_str()),
        Expr::Binary { left, right, .. } => {
            expr_mentions_any(left, names) || expr_mentions_any(right, names)
        }
        Expr::Unary { expr: inner, .. } | Expr::Some(inner) | Expr::Secret(inner) => {
            expr_mentions_any(inner, names)
        }
        Expr::FieldAccess { receiver, .. } => expr_mentions_any(receiver, names),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_mentions_any(cond, names)
                || expr_mentions_any(then_expr, names)
                || expr_mentions_any(else_expr, names)
        }
        Expr::FnCall { args, .. } => args.iter().any(|a| expr_mentions_any(a, names)),
        Expr::MethodCall { receiver, args, .. } => {
            expr_mentions_any(receiver, names) || args.iter().any(|a| expr_mentions_any(a, names))
        }
        Expr::StructLit { fields, .. } => fields.iter().any(|(_, v)| expr_mentions_any(v, names)),
        Expr::SetLit(xs) => xs.iter().any(|x| expr_mentions_any(x, names)),
        Expr::MapLit(xs) => xs
            .iter()
            .any(|(k, v)| expr_mentions_any(k, names) || expr_mentions_any(v, names)),
        Expr::Quantifier { body, .. } => expr_mentions_any(body, names),
        _ => false,
    }
}

pub(crate) fn apply_effect_lean(ir: &IrModule, eff: &EffectDecl, arg_exprs: &[String], mut env: LeanEnv) -> LeanEnv {
    if eff.apply.is_empty() {
        return env;
    }
    let saved_locals = env.locals.clone();
    let saved_ltypes = env.local_types.clone();
    for (p, a) in eff.params.iter().zip(arg_exprs.iter()) {
        env.locals.insert(p.name.clone(), a.clone());
        env.local_types.insert(p.name.clone(), p.ty.clone());
    }
    for stmt in &eff.apply {
        apply_stmt_lean(ir, stmt, &mut env);
    }
    env.locals = saved_locals;
    env.local_types = saved_ltypes;
    env
}

fn apply_stmt_lean(ir: &IrModule, stmt: &Stmt, env: &mut LeanEnv) {
    match stmt {
        Stmt::Assign { field, expr, .. } => {
            let ty = env.field_types.get(field).cloned();
            let rhs = emit_lean_val_expr(expr, ir, env, ty.as_ref());
            env.fields.insert(field.clone(), rhs);
        }
        Stmt::SetInsert { field, expr, .. } => {
            if let Some(TypeExpr::Set(elem_ty)) = env.field_types.get(field).cloned() {
                let elem = emit_lean_val_expr(expr, ir, env, Some(&elem_ty));
                let cur = env.fields[field].clone();
                if let TypeExpr::Named(en) = elem_ty.as_ref()
                    && ir.enums.contains_key(en)
                {
                    env.fields
                        .insert(field.clone(), format!("(Set_{en}.insert ({cur}) ({elem}))"));
                } else {
                    env.fields.insert(
                        field.clone(),
                        format!("(if ({cur}).contains ({elem}) then ({cur}) else ({elem}) :: ({cur}))"),
                    );
                }
            }
        }
        Stmt::SetRemove { field, expr, .. } => {
            let fty = env.field_types.get(field).cloned();
            let cur = env.fields[field].clone();
            match fty {
                Some(TypeExpr::Set(elem_ty)) => {
                    let elem = emit_lean_val_expr(expr, ir, env, Some(&elem_ty));
                    if let TypeExpr::Named(en) = elem_ty.as_ref()
                        && ir.enums.contains_key(en)
                    {
                        env.fields
                            .insert(field.clone(), format!("(Set_{en}.remove ({cur}) ({elem}))"));
                    } else {
                        env.fields.insert(
                            field.clone(),
                            format!("(({cur}).filter (fun __x => __x != ({elem})))"),
                        );
                    }
                }
                Some(TypeExpr::Map(k_ty, v_ty)) => {
                    let key = emit_lean_val_expr(expr, ir, env, Some(&k_ty));
                    if let TypeExpr::Named(kn) = k_ty.as_ref()
                        && ir.enums.contains_key(kn)
                    {
                        let mn = map_struct_name(kn, &v_ty);
                        env.fields
                            .insert(field.clone(), format!("({mn}.remove ({cur}) ({key}))"));
                    } else {
                        env.fields.insert(
                            field.clone(),
                            format!("(({cur}).filter (fun __p => __p.1 != ({key})))"),
                        );
                    }
                }
                _ => {}
            }
        }
        Stmt::MapInsert {
            field, key, value, ..
        } => {
            if let Some(TypeExpr::Map(k_ty, v_ty)) = env.field_types.get(field).cloned() {
                let k = emit_lean_val_expr(key, ir, env, Some(&k_ty));
                let v = emit_lean_val_expr(value, ir, env, Some(&v_ty));
                let cur = env.fields[field].clone();
                if let TypeExpr::Named(kn) = k_ty.as_ref()
                    && ir.enums.contains_key(kn)
                {
                    let mn = map_struct_name(kn, &v_ty);
                    env.fields
                        .insert(field.clone(), format!("({mn}.insert ({cur}) ({k}) ({v}))"));
                } else {
                    env.fields.insert(
                        field.clone(),
                        format!("((({k}), ({v})) :: ({cur}).filter (fun __p => __p.1 != ({k})))"),
                    );
                }
            }
        }
        _ => {}
    }
}

pub(crate) fn flatten_lean_actions(
    ir: &IrModule,
    actions: &[IrAction],
    mut env: LeanEnv,
    guards: Vec<String>,
) -> Vec<LeanPath> {
    for (idx, act) in actions.iter().enumerate() {
        match act {
            IrAction::Let { name, expr } => {
                let val = emit_lean_val_expr(expr, ir, &env, None);
                env.locals.insert(name.clone(), val);
            }
            IrAction::Assign { field, expr } => {
                let ty = env.field_types.get(field).cloned();
                let val = emit_lean_val_expr(expr, ir, &env, ty.as_ref());
                env.fields.insert(field.clone(), val);
            }
            IrAction::SetInsert { field, expr } => {
                apply_stmt_lean(
                    ir,
                    &Stmt::SetInsert {
                        field: field.clone(),
                        expr: expr.clone(),
                        span: crate::ast::Span { line: 0, col: 0 },
                    },
                    &mut env,
                );
            }
            IrAction::SetRemove { field, expr } => {
                apply_stmt_lean(
                    ir,
                    &Stmt::SetRemove {
                        field: field.clone(),
                        expr: expr.clone(),
                        span: crate::ast::Span { line: 0, col: 0 },
                    },
                    &mut env,
                );
            }
            IrAction::MapInsert { field, key, value } => {
                apply_stmt_lean(
                    ir,
                    &Stmt::MapInsert {
                        field: field.clone(),
                        key: key.clone(),
                        value: value.clone(),
                        span: crate::ast::Span { line: 0, col: 0 },
                    },
                    &mut env,
                );
            }
            IrAction::If {
                cond,
                then_actions,
                else_actions,
            } => {
                let c_prop = emit_lean_prop_expr(cond, ir, &env);
                let rest = &actions[idx + 1..];
                let mut out = Vec::new();
                let mut t_guards = guards.clone();
                t_guards.push(c_prop.clone());
                let mut t_seq = then_actions.clone();
                if !actions_terminate(then_actions) {
                    t_seq.extend_from_slice(rest);
                }
                out.extend(flatten_lean_actions(ir, &t_seq, env.clone(), t_guards));

                let mut e_guards = guards;
                e_guards.push(format!("¬({c_prop})"));
                let mut e_seq = else_actions.clone();
                if !actions_terminate(else_actions) {
                    e_seq.extend_from_slice(rest);
                }
                out.extend(flatten_lean_actions(ir, &e_seq, env, e_guards));
                return out;
            }
            IrAction::ParkAt { checkpoint, .. } | IrAction::ParkQuorum { checkpoint, .. } => {
                let mut locals_out = Vec::new();
                let mut pending_args = Vec::new();
                let mut quorum_len = 0usize;
                if let Some((_, cp)) = ir.find_checkpoint(checkpoint) {
                    for (lname, lty) in &cp.live_locals {
                        let v = env
                            .locals
                            .get(lname)
                            .cloned()
                            .unwrap_or_else(|| lean_default_val(lty, ir));
                        locals_out.push((lname.clone(), v));
                    }
                    if let Some(qspec) = &cp.quorum {
                        quorum_len = qspec.branches.len();
                    } else if let Some(eff) = ir.effects.get(&cp.effect) {
                        for (a, p) in cp.args.iter().zip(eff.params.iter()) {
                            pending_args.push(emit_lean_val_expr(a, ir, &env, Some(&p.ty)));
                        }
                    }
                }
                return vec![LeanPath {
                    guards,
                    fields: env.fields,
                    parked: Some(LeanParked {
                        label: checkpoint.clone(),
                        locals: locals_out,
                        pending_args,
                        quorum_len,
                    }),
                }];
            }
            IrAction::ReturnOk(_) | IrAction::ReturnErr(_) => {
                return vec![LeanPath {
                    guards,
                    fields: env.fields,
                    parked: None,
                }];
            }
        }
    }
    vec![LeanPath {
        guards,
        fields: env.fields,
        parked: None,
    }]
}

fn actions_terminate(actions: &[IrAction]) -> bool {
    actions.iter().any(|a| match a {
        IrAction::ReturnOk(_)
        | IrAction::ReturnErr(_)
        | IrAction::ParkAt { .. }
        | IrAction::ParkQuorum { .. } => true,
        IrAction::If {
            then_actions,
            else_actions,
            ..
        } => actions_terminate(then_actions) && actions_terminate(else_actions),
        _ => false,
    })
}

// ---------------------------------------------------------------------------
// Automatic Unbounded Inductive Invariant Synthesis
// ---------------------------------------------------------------------------

pub(crate) fn collect_safety_relevant_u64_thresholds(
    ir: &IrModule,
    rel_fields: &BTreeSet<String>,
) -> BTreeMap<String, u64> {
    let mut relevant: BTreeMap<String, u64> = BTreeMap::new();
    let mut u64_paths: BTreeSet<String> = ir
        .fields
        .iter()
        .filter(|f| f.ty == TypeExpr::U64)
        .map(|f| f.name.clone())
        .collect();
    // Also register `struct_field.u64_subfield` paths (e.g. `meta.n`)
    for f in &ir.fields {
        if let TypeExpr::Named(sn) = &f.ty
            && let Some(sdefs) = ir.structs.get(sn)
        {
            for sf in sdefs {
                if sf.ty == TypeExpr::U64 {
                    u64_paths.insert(format!("{}.{}", f.name, sf.name));
                }
            }
        }
    }

    // Scan all invariants (every u64 field referenced in an invariant is safety-relevant)
    for inv in &ir.invariants {
        scan_expr_u64_thresholds(&inv.expr, &u64_paths, rel_fields, true, &mut relevant);
    }
    // Scan all `if` conditions across flows, checkpoints, interrupts (branching on u64 can affect safety)
    for flow in &ir.flows {
        scan_actions_if_u64(&flow.start, &u64_paths, rel_fields, &mut relevant);
        for cp in &flow.checkpoints {
            scan_actions_if_u64(&cp.on_ok, &u64_paths, rel_fields, &mut relevant);
            scan_actions_if_u64(&cp.on_rejected, &u64_paths, rel_fields, &mut relevant);
            scan_actions_if_u64(&cp.on_ambiguous, &u64_paths, rel_fields, &mut relevant);
            for intr in &cp.interrupts {
                scan_actions_if_u64(&intr.actions, &u64_paths, rel_fields, &mut relevant);
            }
        }
    }
    // Also scan `requires` guards (for fields not already relationally tracked, record finite threshold
    // with unbounded `>= t + 1` tail so reachability guards like `epoch < 2` are inductively preserved).
    for flow in &ir.flows {
        if let Some(req) = &flow.requires {
            scan_expr_u64_thresholds(req, &u64_paths, rel_fields, false, &mut relevant);
        }
    }
    relevant
}

fn scan_actions_if_u64(
    actions: &[IrAction],
    u64_paths: &BTreeSet<String>,
    rel_fields: &BTreeSet<String>,
    relevant: &mut BTreeMap<String, u64>,
) {
    for act in actions {
        if let IrAction::If {
            cond,
            then_actions,
            else_actions,
        } = act
        {
            scan_expr_u64_thresholds(cond, u64_paths, rel_fields, true, relevant);
            scan_actions_if_u64(then_actions, u64_paths, rel_fields, relevant);
            scan_actions_if_u64(else_actions, u64_paths, rel_fields, relevant);
        }
    }
}

fn extract_u64_path(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(f) => Some(f.clone()),
        Expr::FieldAccess { receiver, field } => {
            if let Expr::Ident(base) = receiver.as_ref() {
                Some(format!("{base}.{field}"))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn scan_expr_u64_thresholds(
    expr: &Expr,
    u64_paths: &BTreeSet<String>,
    rel_fields: &BTreeSet<String>,
    mark_new: bool,
    relevant: &mut BTreeMap<String, u64>,
) {
    match expr {
        Expr::Binary { op, left, right } => {
            if let (Some(path), Expr::U64(c)) = (extract_u64_path(left), right.as_ref())
                && u64_paths.contains(&path)
                && (mark_new || !rel_fields.contains(&path) || relevant.contains_key(&path))
            {
                let thresh = match op {
                    BinOp::Gt | BinOp::Eq | BinOp::Ne => *c,
                    BinOp::Ge | BinOp::Lt => c.saturating_sub(1),
                    BinOp::Le => *c,
                    _ => 0,
                };
                let entry = relevant.entry(path).or_insert(0);
                if thresh > *entry {
                    *entry = thresh;
                }
            } else if let (Expr::U64(c), Some(path)) = (left.as_ref(), extract_u64_path(right))
                && u64_paths.contains(&path)
                && (mark_new || !rel_fields.contains(&path) || relevant.contains_key(&path))
            {
                let entry = relevant.entry(path).or_insert(0);
                if *c > *entry {
                    *entry = *c;
                }
            }
            scan_expr_u64_thresholds(left, u64_paths, rel_fields, mark_new, relevant);
            scan_expr_u64_thresholds(right, u64_paths, rel_fields, mark_new, relevant);
        }
        Expr::Unary { expr: inner, .. } | Expr::Some(inner) | Expr::Secret(inner) => {
            scan_expr_u64_thresholds(inner, u64_paths, rel_fields, mark_new, relevant);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_expr_u64_thresholds(cond, u64_paths, rel_fields, mark_new, relevant);
            scan_expr_u64_thresholds(then_expr, u64_paths, rel_fields, mark_new, relevant);
            scan_expr_u64_thresholds(else_expr, u64_paths, rel_fields, mark_new, relevant);
        }
        Expr::Quantifier { body, .. } => {
            scan_expr_u64_thresholds(body, u64_paths, rel_fields, mark_new, relevant);
        }
        Expr::FnCall { args, .. } | Expr::MethodCall { args, .. } => {
            for a in args {
                scan_expr_u64_thresholds(a, u64_paths, rel_fields, mark_new, relevant);
            }
        }
        _ => {}
    }
}

pub(crate) fn emit_balanced_or(items: &[String]) -> String {
    match items.len() {
        0 => "False".to_string(),
        1 => items[0].clone(),
        n => {
            let mid = n / 2;
            format!(
                "({}) ∨\n  ({})",
                emit_balanced_or(&items[..mid]),
                emit_balanced_or(&items[mid..])
            )
        }
    }
}

pub(crate) fn collect_relational_u64_pairs(ir: &IrModule) -> BTreeSet<(String, String)> {
    let mut u64_names: BTreeSet<String> = ir
        .fields
        .iter()
        .filter(|f| f.ty == TypeExpr::U64)
        .map(|f| f.name.clone())
        .collect();
    for flow in &ir.flows {
        for cp in &flow.checkpoints {
            for (lname, lty) in &cp.live_locals {
                if *lty == TypeExpr::U64 {
                    u64_names.insert(lname.clone());
                }
            }
        }
    }
    let mut pairs = BTreeSet::new();
    for inv in &ir.invariants {
        scan_expr_u64_rel_pairs(&inv.expr, &u64_names, &mut pairs);
    }
    for flow in &ir.flows {
        if let Some(req) = &flow.requires {
            scan_expr_u64_rel_pairs(req, &u64_names, &mut pairs);
        }
        scan_actions_u64_rel_pairs(&flow.start, &u64_names, &mut pairs);
        for cp in &flow.checkpoints {
            scan_actions_u64_rel_pairs(&cp.on_ok, &u64_names, &mut pairs);
            scan_actions_u64_rel_pairs(&cp.on_rejected, &u64_names, &mut pairs);
            scan_actions_u64_rel_pairs(&cp.on_ambiguous, &u64_names, &mut pairs);
            for intr in &cp.interrupts {
                scan_actions_u64_rel_pairs(&intr.actions, &u64_names, &mut pairs);
            }
        }
    }
    pairs
}

fn scan_actions_u64_rel_pairs(
    actions: &[IrAction],
    u64_names: &BTreeSet<String>,
    pairs: &mut BTreeSet<(String, String)>,
) {
    for act in actions {
        if let IrAction::If {
            cond,
            then_actions,
            else_actions,
        } = act
        {
            scan_expr_u64_rel_pairs(cond, u64_names, pairs);
            scan_actions_u64_rel_pairs(then_actions, u64_names, pairs);
            scan_actions_u64_rel_pairs(else_actions, u64_names, pairs);
        }
    }
}

fn extract_u64_var(expr: &Expr, u64_names: &BTreeSet<String>) -> Option<String> {
    match expr {
        Expr::Ident(n) if u64_names.contains(n) => Some(n.clone()),
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub,
            left,
            right,
        } => {
            if let Expr::Ident(n) = left.as_ref()
                && u64_names.contains(n)
                && matches!(right.as_ref(), Expr::U64(_))
            {
                return Some(n.clone());
            }
            if let Expr::Ident(n) = right.as_ref()
                && u64_names.contains(n)
                && matches!(left.as_ref(), Expr::U64(_))
            {
                return Some(n.clone());
            }
            None
        }
        _ => None,
    }
}

fn scan_expr_u64_rel_pairs(
    expr: &Expr,
    u64_names: &BTreeSet<String>,
    pairs: &mut BTreeSet<(String, String)>,
) {
    match expr {
        Expr::Binary { op, left, right } => {
            if matches!(
                op,
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            ) && let (Some(a), Some(b)) = (
                extract_u64_var(left, u64_names),
                extract_u64_var(right, u64_names),
            ) && a != b
            {
                if a < b {
                    pairs.insert((a, b));
                } else {
                    pairs.insert((b, a));
                }
            }
            scan_expr_u64_rel_pairs(left, u64_names, pairs);
            scan_expr_u64_rel_pairs(right, u64_names, pairs);
        }
        Expr::Unary { expr: inner, .. } | Expr::Some(inner) | Expr::Secret(inner) => {
            scan_expr_u64_rel_pairs(inner, u64_names, pairs);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_expr_u64_rel_pairs(cond, u64_names, pairs);
            scan_expr_u64_rel_pairs(then_expr, u64_names, pairs);
            scan_expr_u64_rel_pairs(else_expr, u64_names, pairs);
        }
        Expr::Quantifier { body, .. } => {
            scan_expr_u64_rel_pairs(body, u64_names, pairs);
        }
        Expr::FnCall { args, .. } | Expr::MethodCall { args, .. } => {
            for a in args {
                scan_expr_u64_rel_pairs(a, u64_names, pairs);
            }
        }
        _ => {}
    }
}

pub(crate) fn synthesize_ind_shapes_by_frame(
    ir: &IrModule,
    reachable: &[MachineState],
    u64_thresh: &BTreeMap<String, u64>,
    u64_rel_pairs: &BTreeSet<(String, String)>,
    cp_arg_types: &BTreeMap<String, Vec<TypeExpr>>,
) -> BTreeMap<String, BTreeSet<Vec<String>>> {
    let mut by_frame: BTreeMap<String, BTreeSet<Vec<String>>> = BTreeMap::new();
    for st in reachable {
        let mut conjs = Vec::new();
        let mut u64_vals: BTreeMap<String, (String, u64)> = BTreeMap::new();
        for f in &ir.fields {
            if let Some(val) = st.fields.get(&f.name) {
                let lhs = format!("__s.{}", lean_ident(&f.name));
                if let Value::U64(n) = val {
                    u64_vals.insert(f.name.clone(), (lhs.clone(), *n));
                }
                emit_val_abs_constraints(
                    &lhs,
                    &f.name,
                    val,
                    &f.ty,
                    ir,
                    u64_thresh,
                    &mut conjs,
                );
            }
        }
        let mut quorum_status_variants: Vec<Vec<&'static str>> = Vec::new();
        let frame_key = match st.primary_frame() {
            None => "Idle".to_string(),
            Some(fr) => {
                if let Some((_, cp)) = ir.find_checkpoint(&fr.checkpoint) {
                    for (lname, lty) in &cp.live_locals {
                        if let Some(lval) = fr.locals.get(lname) {
                            let lid = lean_ident(lname);
                            if let Value::U64(n) = lval {
                                u64_vals.insert(lname.clone(), (lid.clone(), *n));
                            }
                            emit_val_abs_constraints(&lid, lname, lval, lty, ir, u64_thresh, &mut conjs);
                        }
                    }
                    if cp.quorum.is_some() {
                        let base_statuses: Vec<&'static str> = fr
                            .quorum_branches
                            .iter()
                            .map(|br| match br.status {
                                QuorumBranchStatus::Pending => "QStatus.Pending",
                                QuorumBranchStatus::Ok => "QStatus.Ok",
                                QuorumBranchStatus::Rejected => "QStatus.Rejected",
                                QuorumBranchStatus::Ambiguous => "QStatus.Ambiguous",
                            })
                            .collect();
                        // Close under symmetry of identical `(effect, args)` quorum branches
                        // (since checker.rs deduplicates identical pending branches during BFS).
                        let mut groups: BTreeMap<(&str, &Vec<Value>), Vec<usize>> = BTreeMap::new();
                        for (bi, br) in fr.quorum_branches.iter().enumerate() {
                            groups
                                .entry((br.effect.as_str(), &br.args))
                                .or_default()
                                .push(bi);
                        }
                        let mut tuples: BTreeSet<Vec<&'static str>> = BTreeSet::new();
                        tuples.insert(base_statuses);
                        for idxs in groups.values() {
                            if idxs.len() > 1 && idxs.len() <= 4 {
                                let perms = index_permutations(idxs);
                                let cur: Vec<Vec<&'static str>> = tuples.iter().cloned().collect();
                                for tup in cur {
                                    for perm in &perms {
                                        let mut next_t = tup.clone();
                                        for (&dst, &src) in idxs.iter().zip(perm.iter()) {
                                            next_t[dst] = tup[src];
                                        }
                                        tuples.insert(next_t);
                                    }
                                }
                            }
                        }
                        quorum_status_variants.extend(tuples);
                    } else if let Some(atys) = cp_arg_types.get(&cp.label) {
                        for (ai, (aval, aty)) in fr.pending_args.iter().zip(atys.iter()).enumerate() {
                            emit_val_abs_constraints(&format!("parg_{ai}"), "", aval, aty, ir, u64_thresh, &mut conjs);
                        }
                    }
                }
                fr.checkpoint.clone()
            }
        };
        // Emit relational unbounded Nat constraints (e.g., committed_epoch = write_epoch | < | >)
        for (a, b) in u64_rel_pairs {
            if let (Some((la, va)), Some((lb, vb))) = (u64_vals.get(a), u64_vals.get(b)) {
                if va == vb {
                    conjs.push(format!("{la} = {lb}"));
                } else if va < vb {
                    conjs.push(format!("{la} < {lb}"));
                } else {
                    conjs.push(format!("{lb} < {la}"));
                }
            }
        }
        if quorum_status_variants.is_empty() {
            by_frame.entry(frame_key).or_default().insert(conjs);
        } else {
            let entry = by_frame.entry(frame_key).or_default();
            for qtuple in quorum_status_variants {
                let mut c_full = conjs.clone();
                for (bi, qs) in qtuple.iter().enumerate() {
                    c_full.push(format!("q_{bi} = {qs}"));
                }
                entry.insert(c_full);
            }
        }
    }
    by_frame
}

fn index_permutations(items: &[usize]) -> Vec<Vec<usize>> {
    if items.len() <= 1 {
        return vec![items.to_vec()];
    }
    let mut out = Vec::new();
    for (i, &x) in items.iter().enumerate() {
        let mut rest = Vec::with_capacity(items.len() - 1);
        rest.extend_from_slice(&items[..i]);
        rest.extend_from_slice(&items[i + 1..]);
        for mut sub in index_permutations(&rest) {
            sub.insert(0, x);
            out.push(sub);
        }
    }
    out
}

pub(crate) fn emit_val_abs_constraints(
    lhs: &str,
    path_key: &str,
    val: &Value,
    ty: &TypeExpr,
    ir: &IrModule,
    u64_thresh: &BTreeMap<String, u64>,
    out: &mut Vec<String>,
) {
    match (val, ty) {
        (Value::Bool(b), TypeExpr::Bool) => {
            out.push(format!("{lhs} = {b}"));
        }
        (Value::Enum { enum_name, variant }, _) => {
            out.push(format!("{lhs} = {enum_name}.{variant}"));
        }
        (Value::U64(n), TypeExpr::U64) => {
            if !path_key.is_empty()
                && let Some(&t) = u64_thresh.get(path_key)
            {
                if *n <= t {
                    out.push(format!("{lhs} = {n}"));
                } else {
                    out.push(format!("{lhs} ≥ {}", t + 1));
                }
            }
            // Otherwise: UNCONSTRAINED `Nat` (proves property for ALL `n : Nat`!)
        }
        (Value::None, TypeExpr::Option(_)) => {
            out.push(format!("{lhs} = none"));
        }
        (Value::Some(inner), TypeExpr::Option(inner_ty)) => {
            match inner_ty.as_ref() {
                TypeExpr::Bool | TypeExpr::Named(_) if is_finite_type(inner_ty, ir) => {
                    if let Some(lit) = render_finite_value_lit(inner, inner_ty, ir) {
                        out.push(format!("{lhs} = some ({lit})"));
                    } else {
                        out.push(format!("{lhs}.isSome = true"));
                    }
                }
                _ => {
                    // Option<Opaque> / Option<String> / Option<Nat>: abstract payload away!
                    out.push(format!("{lhs}.isSome = true"));
                }
            }
        }
        (Value::Set(elems), TypeExpr::Set(elem_ty)) => {
            if let TypeExpr::Named(en) = elem_ty.as_ref()
                && let Some(variants) = ir.enums.get(en)
            {
                let present: BTreeSet<&str> = elems
                    .iter()
                    .filter_map(|e| match e {
                        Value::Enum { variant, .. } => Some(variant.as_str()),
                        _ => None,
                    })
                    .collect();
                let mut fields = Vec::new();
                for v in variants {
                    fields.push(format!("has_{v} := {}", present.contains(v.as_str())));
                }
                out.push(format!("{lhs} = {{ {} }}", fields.join(", ")));
            }
        }
        (Value::Map(entries), TypeExpr::Map(k_ty, v_ty)) => {
            if let TypeExpr::Named(kn) = k_ty.as_ref()
                && let Some(kvariants) = ir.enums.get(kn)
            {
                let by_k: BTreeMap<&str, &Value> = entries
                    .iter()
                    .filter_map(|(k, v)| match k {
                        Value::Enum { variant, .. } => Some((variant.as_str(), v)),
                        _ => None,
                    })
                    .collect();
                if is_finite_type(v_ty, ir) {
                    let mut fields = Vec::new();
                    for kv in kvariants {
                        let rhs = match by_k.get(kv.as_str()) {
                            None => "none".to_string(),
                            Some(val_v) => match render_finite_value_lit(val_v, v_ty, ir) {
                                Some(lit) => format!("some ({lit})"),
                                None => "none".to_string(),
                            },
                        };
                        fields.push(format!("k_{kv} := {rhs}"));
                    }
                    out.push(format!("{lhs} = {{ {} }}", fields.join(", ")));
                } else {
                    for kv in kvariants {
                        if by_k.contains_key(kv.as_str()) {
                            out.push(format!("({lhs}.k_{kv}).isSome = true"));
                        } else {
                            out.push(format!("{lhs}.k_{kv} = none"));
                        }
                    }
                }
            }
        }
        (Value::Struct { fields, .. }, TypeExpr::Named(sname)) => {
            if let Some(sdefs) = ir.structs.get(sname) {
                for sf in sdefs {
                    if let Some(fv) = fields.get(&sf.name) {
                        let sub_lhs = format!("{lhs}.{}", lean_ident(&sf.name));
                        let sub_key = if path_key.is_empty() {
                            String::new()
                        } else {
                            format!("{path_key}.{}", sf.name)
                        };
                        emit_val_abs_constraints(&sub_lhs, &sub_key, fv, &sf.ty, ir, u64_thresh, out);
                    }
                }
            }
        }
        // Unbounded String, Secret, Opaque, Unit: deliberately unconstrained!
        _ => {}
    }
}

pub(crate) fn is_finite_type(ty: &TypeExpr, ir: &IrModule) -> bool {
    match ty {
        TypeExpr::Bool | TypeExpr::Unit => true,
        TypeExpr::Named(n) => ir.enums.contains_key(n),
        _ => false,
    }
}

pub(crate) fn render_finite_value_lit(val: &Value, ty: &TypeExpr, ir: &IrModule) -> Option<String> {
    let _ = (ty, ir);
    match val {
        Value::Bool(b) => Some(b.to_string()),
        Value::Unit => Some("()".to_string()),
        Value::Enum { enum_name, variant } => Some(format!("{enum_name}.{variant}")),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Finite Collection Structures (`Set_<Enum>`, `Map_<Enum>_<V>`)
// ---------------------------------------------------------------------------

pub(crate) fn collect_finite_collections(ir: &IrModule) -> (BTreeSet<String>, BTreeSet<(String, TypeExpr)>) {
    let mut sets = BTreeSet::new();
    let mut maps = BTreeSet::new();
    let mut visit = |ty: &TypeExpr| {
        if let TypeExpr::Set(inner) = ty
            && let TypeExpr::Named(en) = inner.as_ref()
            && ir.enums.contains_key(en)
        {
            sets.insert(en.clone());
        } else if let TypeExpr::Map(k, v) = ty
            && let TypeExpr::Named(kn) = k.as_ref()
            && ir.enums.contains_key(kn)
        {
            maps.insert((kn.clone(), v.as_ref().clone()));
        }
    };
    for f in &ir.fields {
        visit(&f.ty);
    }
    for sfs in ir.structs.values() {
        for sf in sfs {
            visit(&sf.ty);
        }
    }
    for flow in &ir.flows {
        for p in &flow.params {
            visit(&p.ty);
        }
        for cp in &flow.checkpoints {
            for (_, lt) in &cp.live_locals {
                visit(lt);
            }
        }
    }
    for eff in ir.effects.values() {
        for p in &eff.params {
            visit(&p.ty);
        }
        visit(&eff.ret);
    }
    (sets, maps)
}

pub(crate) fn emit_lean_set_struct(out: &mut String, ename: &str, variants: &[String]) {
    let sname = format!("Set_{ename}");
    let _ = writeln!(out, "structure {sname} where");
    for v in variants {
        let _ = writeln!(out, "  has_{v} : Bool");
    }
    let _ = writeln!(out, "  deriving DecidableEq, Repr");
    let _ = writeln!(out);

    let empty_fs: Vec<String> = variants.iter().map(|v| format!("has_{v} := false")).collect();
    let _ = writeln!(
        out,
        "@[simp] def {sname}.empty : {sname} := {{ {} }}",
        empty_fs.join(", ")
    );
    let _ = writeln!(
        out,
        "@[simp] def {sname}.insert (s : {sname}) (x : {ename}) : {sname} :="
    );
    let _ = writeln!(out, "  match x with");
    for v in variants {
        let _ = writeln!(out, "  | {ename}.{v} => {{ s with has_{v} := true }}");
    }
    let _ = writeln!(
        out,
        "@[simp] def {sname}.remove (s : {sname}) (x : {ename}) : {sname} :="
    );
    let _ = writeln!(out, "  match x with");
    for v in variants {
        let _ = writeln!(out, "  | {ename}.{v} => {{ s with has_{v} := false }}");
    }
    let _ = writeln!(
        out,
        "@[simp] def {sname}.contains (s : {sname}) (x : {ename}) : Bool :="
    );
    let _ = writeln!(out, "  match x with");
    for v in variants {
        let _ = writeln!(out, "  | {ename}.{v} => s.has_{v}");
    }
    let len_terms: Vec<String> = variants
        .iter()
        .map(|v| format!("(if s.has_{v} then 1 else 0)"))
        .collect();
    let _ = writeln!(
        out,
        "@[simp] def {sname}.len (s : {sname}) : Nat := {}",
        if len_terms.is_empty() {
            "0".to_string()
        } else {
            len_terms.join(" + ")
        }
    );
    let _ = writeln!(out);
}

pub(crate) fn map_struct_name(k_enum: &str, v_ty: &TypeExpr) -> String {
    let vtag = match v_ty {
        TypeExpr::Bool => "Bool".to_string(),
        TypeExpr::U64 => "Nat".to_string(),
        TypeExpr::String => "Str".to_string(),
        TypeExpr::Unit => "Unit".to_string(),
        TypeExpr::Named(n) => n.clone(),
        _ => "Val".to_string(),
    };
    format!("Map_{k_enum}_{vtag}")
}

pub(crate) fn emit_lean_map_struct(
    out: &mut String,
    k_enum: &str,
    kvariants: &[String],
    v_ty: &TypeExpr,
    ir: &IrModule,
) {
    let mname = map_struct_name(k_enum, v_ty);
    let vt = lean_type(v_ty, ir);
    let _ = writeln!(out, "structure {mname} where");
    for kv in kvariants {
        let _ = writeln!(out, "  k_{kv} : Option ({vt})");
    }
    let _ = writeln!(out, "  deriving DecidableEq, Repr");
    let _ = writeln!(out);

    let empty_fs: Vec<String> = kvariants.iter().map(|kv| format!("k_{kv} := none")).collect();
    let _ = writeln!(
        out,
        "@[simp] def {mname}.empty : {mname} := {{ {} }}",
        empty_fs.join(", ")
    );
    let _ = writeln!(
        out,
        "@[simp] def {mname}.insert (m : {mname}) (k : {k_enum}) (v : {vt}) : {mname} :="
    );
    let _ = writeln!(out, "  match k with");
    for kv in kvariants {
        let _ = writeln!(out, "  | {k_enum}.{kv} => {{ m with k_{kv} := some v }}");
    }
    let _ = writeln!(
        out,
        "@[simp] def {mname}.remove (m : {mname}) (k : {k_enum}) : {mname} :="
    );
    let _ = writeln!(out, "  match k with");
    for kv in kvariants {
        let _ = writeln!(out, "  | {k_enum}.{kv} => {{ m with k_{kv} := none }}");
    }
    let _ = writeln!(
        out,
        "@[simp] def {mname}.contains_key (m : {mname}) (k : {k_enum}) : Bool :="
    );
    let _ = writeln!(out, "  match k with");
    for kv in kvariants {
        let _ = writeln!(out, "  | {k_enum}.{kv} => m.k_{kv}.isSome");
    }
    let len_terms: Vec<String> = kvariants
        .iter()
        .map(|kv| format!("(if m.k_{kv}.isSome then 1 else 0)"))
        .collect();
    let _ = writeln!(
        out,
        "@[simp] def {mname}.len (m : {mname}) : Nat := {}",
        if len_terms.is_empty() {
            "0".to_string()
        } else {
            len_terms.join(" + ")
        }
    );
    let _ = writeln!(out);
}

// ---------------------------------------------------------------------------
// Lean 4 Type, Value Expression (`Bool`/value), and Native `Prop` Expression Emitters
// ---------------------------------------------------------------------------

pub(crate) fn lean_ident(name: &str) -> String {
    match name {
        "where" | "match" | "with" | "fun" | "let" | "in" | "if" | "then" | "else" | "do"
        | "by" | "return" | "type" | "def" | "theorem" | "structure" | "inductive"
        | "namespace" | "end" | "open" | "import" | "set" | "true" | "false" | "none" | "some"
        | "from" | "for" | "of" | "variable" | "section" | "axiom" | "opaque" | "class"
        | "instance" | "deriving" | "meta" | "mutual" | "macro" | "syntax" | "partial"
        | "unsafe" | "noncomputable" | "private" | "protected" | "local" | "scoped"
        | "attribute" | "extends" | "renaming" | "hiding" | "exposing" | "rec" | "nomatch"
        | "have" | "show" | "suffices" | "calc" | "at" | "example" | "lemma" | "abbrev"
        | "universe" | "universes" | "prelude" | "export" | "infix" | "prefix" | "postfix"
        | "notation" | "macro_rules" | "elab" | "tactic" => format!("v_{name}"),
        _ => name.to_string(),
    }
}

pub(crate) fn lean_type(ty: &TypeExpr, ir: &IrModule) -> String {
    match ty {
        TypeExpr::Bool => "Bool".to_string(),
        TypeExpr::U64 => "Nat".to_string(),
        TypeExpr::String => "String".to_string(),
        TypeExpr::Unit => "Unit".to_string(),
        TypeExpr::Set(inner) => {
            if let TypeExpr::Named(en) = inner.as_ref()
                && ir.enums.contains_key(en)
            {
                format!("Set_{en}")
            } else {
                format!("List ({})", lean_type(inner, ir))
            }
        }
        TypeExpr::Map(k, v) => {
            if let TypeExpr::Named(kn) = k.as_ref()
                && ir.enums.contains_key(kn)
            {
                map_struct_name(kn, v)
            } else {
                format!("List (({}) × ({}))", lean_type(k, ir), lean_type(v, ir))
            }
        }
        TypeExpr::Option(inner) => format!("Option ({})", lean_type(inner, ir)),
        TypeExpr::Secret(inner) => lean_type(inner, ir),
        TypeExpr::Named(name) => name.clone(),
    }
}

fn lean_default_val(ty: &TypeExpr, ir: &IrModule) -> String {
    match ty {
        TypeExpr::Bool => "false".to_string(),
        TypeExpr::U64 => "0".to_string(),
        TypeExpr::String => "\"\"".to_string(),
        TypeExpr::Unit => "()".to_string(),
        TypeExpr::Option(_) => "none".to_string(),
        TypeExpr::Secret(inner) => lean_default_val(inner, ir),
        TypeExpr::Set(inner) => {
            if let TypeExpr::Named(en) = inner.as_ref()
                && ir.enums.contains_key(en)
            {
                format!("Set_{en}.empty")
            } else {
                "[]".to_string()
            }
        }
        TypeExpr::Map(k, v) => {
            if let TypeExpr::Named(kn) = k.as_ref()
                && ir.enums.contains_key(kn)
            {
                format!("{}.empty", map_struct_name(kn, v))
            } else {
                "[]".to_string()
            }
        }
        TypeExpr::Named(n) => {
            if let Some(vs) = ir.enums.get(n)
                && let Some(v0) = vs.first()
            {
                format!("{n}.{v0}")
            } else if ir.opaques.contains(n) {
                "()".to_string()
            } else {
                "()".to_string()
            }
        }
    }
}

fn infer_expr_type(expr: &Expr, ir: &IrModule, env: &LeanEnv) -> Option<TypeExpr> {
    match expr {
        Expr::Bool(_) => Some(TypeExpr::Bool),
        Expr::U64(_) => Some(TypeExpr::U64),
        Expr::Str(_) => Some(TypeExpr::String),
        Expr::Unit => Some(TypeExpr::Unit),
        Expr::Ident(n) => env
            .local_types
            .get(n)
            .or_else(|| env.field_types.get(n))
            .cloned(),
        Expr::EnumVariant { enum_name, .. } => Some(TypeExpr::Named(enum_name.clone())),
        Expr::StructLit { struct_name, .. } => Some(TypeExpr::Named(struct_name.clone())),
        Expr::FieldAccess { receiver, field } => {
            if let Some(TypeExpr::Named(sn)) = infer_expr_type(receiver, ir, env)
                && let Some(sfs) = ir.structs.get(&sn)
            {
                sfs.iter().find(|sf| sf.name == *field).map(|sf| sf.ty.clone())
            } else {
                None
            }
        }
        Expr::FnCall { name, .. } => ir.functions.get(name).map(|f| f.ret.clone()),
        _ => None,
    }
}

/// Emit a Lean 4 value expression (returning `Bool` for boolean expressions, used in `def` / updates).
pub(crate) fn emit_lean_val_expr(
    expr: &Expr,
    ir: &IrModule,
    env: &LeanEnv,
    expected: Option<&TypeExpr>,
) -> String {
    match expr {
        Expr::Bool(b) => b.to_string(),
        Expr::U64(n) => n.to_string(),
        Expr::Str(s) => format!("{s:?}"),
        Expr::Unit => "()".to_string(),
        Expr::None => "none".to_string(),
        Expr::Some(inner) => {
            let exp_i = match expected {
                Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            format!("(some ({}))", emit_lean_val_expr(inner, ir, env, exp_i))
        }
        Expr::Secret(inner) => {
            let exp_i = match expected {
                Some(TypeExpr::Secret(t)) => Some(t.as_ref()),
                _ => None,
            };
            emit_lean_val_expr(inner, ir, env, exp_i)
        }
        Expr::Opaque(_) => "()".to_string(),
        Expr::SetLit(elems) => {
            if elems.is_empty()
                && let Some(TypeExpr::Map(k_ty, v_ty)) = expected
                && let TypeExpr::Named(kn) = k_ty.as_ref()
                && ir.enums.contains_key(kn)
            {
                return format!("{}.empty", map_struct_name(kn, v_ty));
            }
            if let Some(TypeExpr::Set(elem_ty)) = expected
                && let TypeExpr::Named(en) = elem_ty.as_ref()
                && let Some(variants) = ir.enums.get(en)
            {
                let mut acc = format!("Set_{en}.empty");
                if elems.is_empty() {
                    return acc;
                }
                // Check if all elements are static enum literals for cleaner literal syntax
                let mut lit_names: Option<BTreeSet<String>> = Some(BTreeSet::new());
                for e in elems {
                    match e {
                        Expr::EnumVariant { variant, .. } => {
                            if let Some(s) = &mut lit_names {
                                s.insert(variant.clone());
                            }
                        }
                        Expr::Ident(id) if variants.iter().any(|v| v == id) => {
                            if let Some(s) = &mut lit_names {
                                s.insert(id.clone());
                            }
                        }
                        _ => {
                            lit_names = None;
                            break;
                        }
                    }
                }
                if let Some(present) = lit_names {
                    let fs: Vec<String> = variants
                        .iter()
                        .map(|v| format!("has_{v} := {}", present.contains(v)))
                        .collect();
                    return format!("{{ {} }}", fs.join(", "));
                }
                for e in elems {
                    let ev = emit_lean_val_expr(e, ir, env, Some(elem_ty));
                    acc = format!("(Set_{en}.insert ({acc}) ({ev}))");
                }
                return acc;
            }
            let items: Vec<String> = elems
                .iter()
                .map(|e| emit_lean_val_expr(e, ir, env, None))
                .collect();
            format!("[{}]", items.join(", "))
        }
        Expr::MapLit(entries) => {
            if let Some(TypeExpr::Map(k_ty, v_ty)) = expected
                && let TypeExpr::Named(kn) = k_ty.as_ref()
                && ir.enums.contains_key(kn)
            {
                let mn = map_struct_name(kn, v_ty);
                let mut acc = format!("{mn}.empty");
                for (k, v) in entries {
                    let ks = emit_lean_val_expr(k, ir, env, Some(k_ty));
                    let vs = emit_lean_val_expr(v, ir, env, Some(v_ty));
                    acc = format!("({mn}.insert ({acc}) ({ks}) ({vs}))");
                }
                return acc;
            }
            let items: Vec<String> = entries
                .iter()
                .map(|(k, v)| {
                    format!(
                        "({}, {})",
                        emit_lean_val_expr(k, ir, env, None),
                        emit_lean_val_expr(v, ir, env, None)
                    )
                })
                .collect();
            format!("[{}]", items.join(", "))
        }
        Expr::StructLit {
            struct_name,
            fields,
        } => {
            let sdefs = ir.structs.get(struct_name);
            let items: Vec<String> = fields
                .iter()
                .map(|(k, v)| {
                    let fty = sdefs
                        .and_then(|ds| ds.iter().find(|d| d.name == *k))
                        .map(|d| &d.ty);
                    format!("{} := {}", lean_ident(k), emit_lean_val_expr(v, ir, env, fty))
                })
                .collect();
            format!("({{ {} }} : {struct_name})", items.join(", "))
        }
        Expr::FieldAccess { receiver, field } => format!(
            "({}).{}",
            emit_lean_val_expr(receiver, ir, env, None),
            lean_ident(field)
        ),
        Expr::FnCall { name, args } => {
            let fdecl = ir.functions.get(name);
            let items: Vec<String> = args
                .iter()
                .enumerate()
                .map(|(i, a)| {
                    let pty = fdecl.and_then(|fd| fd.params.get(i)).map(|p| &p.ty);
                    format!("({})", emit_lean_val_expr(a, ir, env, pty))
                })
                .collect();
            format!("({} {})", lean_ident(name), items.join(" "))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => format!(
            "(if ({}) then ({}) else ({}))",
            emit_lean_val_expr(cond, ir, env, Some(&TypeExpr::Bool)),
            emit_lean_val_expr(then_expr, ir, env, expected),
            emit_lean_val_expr(else_expr, ir, env, expected)
        ),
        Expr::Quantifier {
            kind,
            var,
            domain,
            body,
        } => {
            let (op, empty_v) = match kind {
                QuantifierKind::ForAll => ("&&", "true"),
                QuantifierKind::Exists => ("||", "false"),
            };
            match domain {
                QuantifierDomain::EnumType(en) => {
                    if let Some(variants) = ir.enums.get(en) {
                        let terms: Vec<String> = variants
                            .iter()
                            .map(|v| {
                                let mut sub = env.clone();
                                sub.locals.insert(var.clone(), format!("{en}.{v}"));
                                sub.local_types
                                    .insert(var.clone(), TypeExpr::Named(en.clone()));
                                format!(
                                    "({})",
                                    emit_lean_val_expr(body, ir, &sub, Some(&TypeExpr::Bool))
                                )
                            })
                            .collect();
                        return if terms.is_empty() {
                            empty_v.to_string()
                        } else {
                            format!("({})", terms.join(&format!(" {op} ")))
                        };
                    }
                    empty_v.to_string()
                }
                QuantifierDomain::Expr(dom_e) => {
                    let dom_ty = infer_expr_type(dom_e, ir, env);
                    let dom_s = emit_lean_val_expr(dom_e, ir, env, None);
                    match dom_ty {
                        Some(TypeExpr::Set(elem_ty)) => {
                            if let TypeExpr::Named(en) = elem_ty.as_ref()
                                && let Some(variants) = ir.enums.get(en)
                            {
                                let terms: Vec<String> = variants
                                    .iter()
                                    .map(|v| {
                                        let mut sub = env.clone();
                                        sub.locals.insert(var.clone(), format!("{en}.{v}"));
                                        sub.local_types
                                            .insert(var.clone(), TypeExpr::Named(en.clone()));
                                        let b = emit_lean_val_expr(
                                            body,
                                            ir,
                                            &sub,
                                            Some(&TypeExpr::Bool),
                                        );
                                        match kind {
                                            QuantifierKind::ForAll => {
                                                format!("((!({dom_s}).has_{v}) || ({b}))")
                                            }
                                            QuantifierKind::Exists => {
                                                format!("(({dom_s}).has_{v} && ({b}))")
                                            }
                                        }
                                    })
                                    .collect();
                                return if terms.is_empty() {
                                    empty_v.to_string()
                                } else {
                                    format!("({})", terms.join(&format!(" {op} ")))
                                };
                            }
                            empty_v.to_string()
                        }
                        Some(TypeExpr::Map(k_ty, _)) => {
                            if let TypeExpr::Named(kn) = k_ty.as_ref()
                                && let Some(kvariants) = ir.enums.get(kn)
                            {
                                let terms: Vec<String> = kvariants
                                    .iter()
                                    .map(|kv| {
                                        let mut sub = env.clone();
                                        sub.locals.insert(var.clone(), format!("{kn}.{kv}"));
                                        sub.local_types
                                            .insert(var.clone(), TypeExpr::Named(kn.clone()));
                                        let b = emit_lean_val_expr(
                                            body,
                                            ir,
                                            &sub,
                                            Some(&TypeExpr::Bool),
                                        );
                                        match kind {
                                            QuantifierKind::ForAll => {
                                                format!("((!(({dom_s}).k_{kv}).isSome) || ({b}))")
                                            }
                                            QuantifierKind::Exists => {
                                                format!("((({dom_s}).k_{kv}).isSome && ({b}))")
                                            }
                                        }
                                    })
                                    .collect();
                                return if terms.is_empty() {
                                    empty_v.to_string()
                                } else {
                                    format!("({})", terms.join(&format!(" {op} ")))
                                };
                            }
                            empty_v.to_string()
                        }
                        _ => empty_v.to_string(),
                    }
                }
            }
        }
        Expr::Ident(name) => {
            if let Some(lv) = env.locals.get(name) {
                lv.clone()
            } else if let Some(fv) = env.fields.get(name) {
                fv.clone()
            } else if let Some(TypeExpr::Named(ename)) = expected
                && ir.enums.get(ename).is_some_and(|vs| vs.iter().any(|v| v == name))
            {
                format!("{ename}.{name}")
            } else {
                for (ename, vs) in &ir.enums {
                    if vs.iter().any(|v| v == name) {
                        return format!("{ename}.{name}");
                    }
                }
                lean_ident(name)
            }
        }
        Expr::EnumVariant { enum_name, variant } => format!("{enum_name}.{variant}"),
        Expr::Unary {
            op: UnaryOp::Not,
            expr,
        } => format!(
            "(!({}))",
            emit_lean_val_expr(expr, ir, env, Some(&TypeExpr::Bool))
        ),
        Expr::Binary { op, left, right } => {
            let lt = infer_expr_type(left, ir, env);
            let rt = infer_expr_type(right, ir, env);
            let l = emit_lean_val_expr(left, ir, env, rt.as_ref());
            let r = emit_lean_val_expr(right, ir, env, lt.as_ref());
            match op {
                BinOp::Implies => format!("((!({l})) || ({r}))"),
                BinOp::And => format!("(({l}) && ({r}))"),
                BinOp::Or => format!("(({l}) || ({r}))"),
                BinOp::Eq => format!("(({l}) == ({r}))"),
                BinOp::Ne => format!("(({l}) != ({r}))"),
                BinOp::Lt => format!("(Nat.blt ({l}) ({r}))"),
                BinOp::Le => format!("(Nat.ble ({l}) ({r}))"),
                BinOp::Gt => format!("(Nat.blt ({r}) ({l}))"),
                BinOp::Ge => format!("(Nat.ble ({r}) ({l}))"),
                BinOp::Add => format!("(({l}) + ({r}))"),
                BinOp::Sub => format!("(({l}) - ({r}))"),
            }
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            let rty = infer_expr_type(receiver, ir, env);
            let r = emit_lean_val_expr(receiver, ir, env, None);
            match method.as_str() {
                "len" => match rty {
                    Some(TypeExpr::Set(inner)) if matches!(inner.as_ref(), TypeExpr::Named(en) if ir.enums.contains_key(en)) => {
                        let TypeExpr::Named(en) = inner.as_ref() else { unreachable!() };
                        format!("(Set_{en}.len ({r}))")
                    }
                    Some(TypeExpr::Map(k, v)) if matches!(k.as_ref(), TypeExpr::Named(kn) if ir.enums.contains_key(kn)) => {
                        let TypeExpr::Named(kn) = k.as_ref() else { unreachable!() };
                        format!("({}.len ({r}))", map_struct_name(kn, &v))
                    }
                    _ => format!("({r}).length"),
                },
                "contains" => {
                    if let Some(TypeExpr::Set(elem_ty)) = rty {
                        let a = emit_lean_val_expr(&args[0], ir, env, Some(&elem_ty));
                        if let TypeExpr::Named(en) = elem_ty.as_ref()
                            && ir.enums.contains_key(en)
                        {
                            return format!("(Set_{en}.contains ({r}) ({a}))");
                        }
                        return format!("(({r}).contains ({a}))");
                    }
                    let a = emit_lean_val_expr(&args[0], ir, env, None);
                    format!("(({r}).contains ({a}))")
                }
                "contains_key" => {
                    if let Some(TypeExpr::Map(k_ty, v_ty)) = rty {
                        let a = emit_lean_val_expr(&args[0], ir, env, Some(&k_ty));
                        if let TypeExpr::Named(kn) = k_ty.as_ref()
                            && ir.enums.contains_key(kn)
                        {
                            return format!("({}.contains_key ({r}) ({a}))", map_struct_name(kn, &v_ty));
                        }
                    }
                    let a = emit_lean_val_expr(&args[0], ir, env, None);
                    format!("(({r}).any (fun __p => __p.1 == ({a})))")
                }
                other => format!("({r}).{other}"),
            }
        }
    }
}

/// Emit a native Lean 4 `Prop` expression (`=`, `≠`, `≤`, `<`, `≥`, `>`, `∧`, `∨`, `→`, `¬`)
/// so `omega` and `grind` work directly without Bool-reflection overhead!
pub(crate) fn emit_lean_prop_expr(expr: &Expr, ir: &IrModule, env: &LeanEnv) -> String {
    match expr {
        Expr::Bool(true) => "True".to_string(),
        Expr::Bool(false) => "False".to_string(),
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => format!("¬({})", emit_lean_prop_expr(inner, ir, env)),
        Expr::Binary { op, left, right } => match op {
            BinOp::Implies => format!(
                "(({}) → ({}))",
                emit_lean_prop_expr(left, ir, env),
                emit_lean_prop_expr(right, ir, env)
            ),
            BinOp::And => format!(
                "(({}) ∧ ({}))",
                emit_lean_prop_expr(left, ir, env),
                emit_lean_prop_expr(right, ir, env)
            ),
            BinOp::Or => format!(
                "(({}) ∨ ({}))",
                emit_lean_prop_expr(left, ir, env),
                emit_lean_prop_expr(right, ir, env)
            ),
            BinOp::Eq | BinOp::Ne => {
                // Special-case `x != None` -> `x.isSome = true` so Option<Unbounded> matches IndInv!
                let lt = infer_expr_type(left, ir, env);
                let rt = infer_expr_type(right, ir, env);
                if matches!(right.as_ref(), Expr::None)
                    && matches!(lt, Some(TypeExpr::Option(_)))
                {
                    let l = emit_lean_val_expr(left, ir, env, None);
                    return if *op == BinOp::Eq {
                        format!("(({l}) = none)")
                    } else {
                        format!("(({l}).isSome = true)")
                    };
                }
                let l = emit_lean_val_expr(left, ir, env, rt.as_ref());
                let r = emit_lean_val_expr(right, ir, env, lt.as_ref());
                if *op == BinOp::Eq {
                    format!("(({l}) = ({r}))")
                } else {
                    format!("(({l}) ≠ ({r}))")
                }
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let l = emit_lean_val_expr(left, ir, env, Some(&TypeExpr::U64));
                let r = emit_lean_val_expr(right, ir, env, Some(&TypeExpr::U64));
                let sym = match op {
                    BinOp::Lt => "<",
                    BinOp::Le => "≤",
                    BinOp::Gt => ">",
                    BinOp::Ge => "≥",
                    _ => unreachable!(),
                };
                format!("(({l}) {sym} ({r}))")
            }
            BinOp::Add | BinOp::Sub => format!("(({}) = true)", emit_lean_val_expr(expr, ir, env, Some(&TypeExpr::Bool))),
        },
        Expr::Quantifier {
            kind,
            var,
            domain,
            body,
        } => {
            let (op, empty_v) = match kind {
                QuantifierKind::ForAll => ("∧", "True"),
                QuantifierKind::Exists => ("∨", "False"),
            };
            match domain {
                QuantifierDomain::EnumType(en) => {
                    if let Some(variants) = ir.enums.get(en) {
                        let terms: Vec<String> = variants
                            .iter()
                            .map(|v| {
                                let mut sub = env.clone();
                                sub.locals.insert(var.clone(), format!("{en}.{v}"));
                                sub.local_types
                                    .insert(var.clone(), TypeExpr::Named(en.clone()));
                                format!("({})", emit_lean_prop_expr(body, ir, &sub))
                            })
                            .collect();
                        return if terms.is_empty() {
                            empty_v.to_string()
                        } else {
                            format!("({})", terms.join(&format!(" {op} ")))
                        };
                    }
                    empty_v.to_string()
                }
                QuantifierDomain::Expr(dom_e) => {
                    let dom_ty = infer_expr_type(dom_e, ir, env);
                    let dom_s = emit_lean_val_expr(dom_e, ir, env, None);
                    match dom_ty {
                        Some(TypeExpr::Set(elem_ty)) => {
                            if let TypeExpr::Named(en) = elem_ty.as_ref()
                                && let Some(variants) = ir.enums.get(en)
                            {
                                let terms: Vec<String> = variants
                                    .iter()
                                    .map(|v| {
                                        let mut sub = env.clone();
                                        sub.locals.insert(var.clone(), format!("{en}.{v}"));
                                        sub.local_types
                                            .insert(var.clone(), TypeExpr::Named(en.clone()));
                                        let b = emit_lean_prop_expr(body, ir, &sub);
                                        match kind {
                                            QuantifierKind::ForAll => {
                                                format!("(({dom_s}).has_{v} = true → ({b}))")
                                            }
                                            QuantifierKind::Exists => {
                                                format!("(({dom_s}).has_{v} = true ∧ ({b}))")
                                            }
                                        }
                                    })
                                    .collect();
                                return if terms.is_empty() {
                                    empty_v.to_string()
                                } else {
                                    format!("({})", terms.join(&format!(" {op} ")))
                                };
                            }
                            empty_v.to_string()
                        }
                        Some(TypeExpr::Map(k_ty, _)) => {
                            if let TypeExpr::Named(kn) = k_ty.as_ref()
                                && let Some(kvariants) = ir.enums.get(kn)
                            {
                                let terms: Vec<String> = kvariants
                                    .iter()
                                    .map(|kv| {
                                        let mut sub = env.clone();
                                        sub.locals.insert(var.clone(), format!("{kn}.{kv}"));
                                        sub.local_types
                                            .insert(var.clone(), TypeExpr::Named(kn.clone()));
                                        let b = emit_lean_prop_expr(body, ir, &sub);
                                        match kind {
                                            QuantifierKind::ForAll => {
                                                format!("((({dom_s}).k_{kv}).isSome = true → ({b}))")
                                            }
                                            QuantifierKind::Exists => {
                                                format!("((({dom_s}).k_{kv}).isSome = true ∧ ({b}))")
                                            }
                                        }
                                    })
                                    .collect();
                                return if terms.is_empty() {
                                    empty_v.to_string()
                                } else {
                                    format!("({})", terms.join(&format!(" {op} ")))
                                };
                            }
                            empty_v.to_string()
                        }
                        _ => empty_v.to_string(),
                    }
                }
            }
        }
        _ => format!(
            "(({}) = true)",
            emit_lean_val_expr(expr, ir, env, Some(&TypeExpr::Bool))
        ),
    }
}
