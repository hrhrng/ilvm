//! Unbounded Fair Liveness (`WF` / `SF` Well-Founded Ranking Functions & `LeadsTo`) Lean 4 Emitter.
//!
//! Pure, zero-I/O, zero-external-dependency (`BTreeMap`/`BTreeSet`/`VecDeque` only),
//! `#![forbid(unsafe_code)]`.
//!
//! Builds directly on top of `emit_lean_with_config`'s unbounded `Step` / `IndInv` model and
//! emits standalone, zero-Mathlib, zero-`sorryAx` infinite-trace fair liveness proofs verifiable
//! by the official Lean 4.36+ kernel:
//! - Infinite execution traces `ValidTrace (τ : Nat → Machine)`
//! - Stuttering-insensitive `Enabled (A : Machine → Machine → Prop) (m : Machine)`
//! - Exact Lamport Weak Fairness (`WF`) & Strong Fairness (`SF`) ONLY on fair progress actions
//!   (flows and `Ok` / `QuorumMet` completions — NEVER adversarial faults like `Rejected`,
//!   `Ambiguous`, `StaleRead`, `Cancel`, `@clock`, `interrupt`)
//! - Reusable machine-checked zero-Mathlib meta-theorems:
//!     * `unfair1_progress` (progress without fairness when every step drops rank)
//!     * `wf1_progress` (Manna-Pnueli / Lamport WF1 rule)
//!     * `sf1_progress` (Manna-Pnueli / Lamport SF1 rule with recursive inner recurrence)
//!     * `rank_leads_to` (constructive strong well-founded induction on `rank : Machine → Nat`)
//! - Automated synthesis of BOTH:
//!     1. **Stratified WF1 / SF1 well-founded ranking trees** over abstract `IndInv` buckets
//!        (proves unbounded liveness even when counters like `retries : Nat` grow without bound!), AND
//!     2. **Unbounded `Nat` countdown ranking functions** (`rank m = M * m.state.<field> + sub`)
//!        discharged via `rank_leads_to` for arbitrary unbounded initial `Nat` values!
//! - Anti-vacuity guarantee:
//!     Livelocks (`liveness_livelock_buggy.ilvm`), deadlocks, adversarial-only stalls, and
//!     retry loops checked under insufficient `WF`-only fairness cannot synthesize a sound rank
//!     and emit a non-`sorry` proof attempt that the official Lean 4 kernel **rejects**.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write;

use crate::ast::{Expr, FairnessMode, LivenessDecl, TypeExpr};
use crate::checker::{
    CheckConfig, MachineState, QuorumBranchStatus, Value, check_module, eval_expr, next_transitions,
};
use crate::emit::lean::{
    LeanCtorRecord, LeanEnv, build_unbounded_step_ctors, collect_finite_collections,
    collect_relational_u64_pairs, collect_safety_relevant_u64_thresholds, cp_frame_binders,
    emit_balanced_or, emit_lean_prop_expr, emit_lean_with_hints, emit_val_abs_constraints,
    format_frame_ctor_expr, lean_ident, map_struct_name, max_u64_const_in_module,
};
use crate::ir::{IrModule, to_pascal_case};
use crate::liveness::tarjan_sccs;

/// Options controlling unbounded Lean 4 liveness proof emission.
#[derive(Debug, Clone, Copy, Default)]
pub struct LeanLivenessOptions {
    /// Optional fairness mode override applied to all properties (useful for anti-vacuity tests
    /// such as verifying that a fault-retry loop fails under `Weak` while succeeding under `Strong`).
    pub fairness_override: Option<FairnessMode>,
}

/// Emit a complete standalone Lean 4 file containing BOTH unbounded safety (`unbounded_safety`)
/// AND unbounded fair liveness theorems (`unbounded_liveness_<ID>`) for every `eventually`
/// declaration in `ir`.
pub fn emit_lean_liveness(ir: &IrModule, cfg: &CheckConfig) -> String {
    emit_lean_liveness_with_options(ir, cfg, LeanLivenessOptions::default())
}

/// Emit unbounded Lean 4 safety + fair liveness proofs with explicit options.
pub fn emit_lean_liveness_with_options(
    ir: &IrModule,
    cfg: &CheckConfig,
    opts: LeanLivenessOptions,
) -> String {
    let max_c = max_u64_const_in_module(ir).max(max_u64_const_in_liveness(ir));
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

    // Reuse the exact unbounded single-frame safety model & IndInv emitted by `lean.rs`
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

    // Collect simp helpers matching `lean.rs`
    let (set_enums, map_types) = collect_finite_collections(ir);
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

    // Group fair progress Step constructors into named FairAction groups
    let fair_groups = group_fair_ctors(&ctors);

    // 1. Emit infinite-trace fairness framework & zero-Mathlib WF1/SF1/Rank meta-theorems
    let _ = writeln!(
        out,
        "-- ==========================================================================="
    );
    let _ = writeln!(
        out,
        "-- Unbounded Fair Liveness Framework (Infinite Traces + WF1 / SF1 / Well-Founded Rank)"
    );
    let _ = writeln!(
        out,
        "-- ===========================================================================\n"
    );

    emit_fairness_prelude(&mut out, ir, &fair_groups);

    // 2. Build abstract bucket model for synthesis (untrusted hint; Lean 4 checks everything!)
    let u64_rel_pairs = collect_relational_u64_pairs(ir);
    let rel_fields: BTreeSet<String> = u64_rel_pairs
        .iter()
        .flat_map(|(a, b)| [a.clone(), b.clone()])
        .collect();
    let mut u64_thresh = collect_safety_relevant_u64_thresholds(ir, &rel_fields);
    augment_u64_thresholds_from_liveness(ir, &rel_fields, &mut u64_thresh);

    // Build concrete transition graph on reachable hints for bucket synthesis
    let (buckets, state_to_bucket, bucket_edges, bucket_state_samples) =
        build_abstract_bucket_graph(
            ir,
            &reachable_hints,
            &hint_cfg,
            &u64_thresh,
            &u64_rel_pairs,
            &cp_arg_types,
            &fair_groups,
        );

    // 3. Emit per-property unbounded liveness proofs
    for lv in &ir.liveness {
        let mode = opts
            .fairness_override
            .or(lv.fairness)
            .unwrap_or(cfg.fairness);
        emit_single_liveness_proof(
            &mut out,
            ir,
            lv,
            mode,
            &ctors,
            &fair_groups,
            &buckets,
            &state_to_bucket,
            &bucket_edges,
            &bucket_state_samples,
            &reachable_hints,
            &simp_list,
        );
    }

    let _ = writeln!(out, "end {ns}");
    out
}

// ---------------------------------------------------------------------------
// Fair Action Grouping (Matches `liveness.rs::fair_action_key` 100%)
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct FairActionGroup {
    key: String,
    def_name: String,
    ctor_indices: Vec<usize>,
}

fn fair_ctor_action_key(ctor_name: &str) -> Option<String> {
    if ctor_name.starts_with("clock_") || ctor_name.starts_with("intr_") {
        return None;
    }
    if let Some(rest) = ctor_name.strip_prefix("flow_") {
        // `flow_<name>_p<idx>` -> `flow_<name>`
        if let Some(pos) = rest.rfind("_p")
            && rest[pos + 2..].chars().all(|c| c.is_ascii_digit())
            && !rest[pos + 2..].is_empty()
        {
            return Some(format!("flow_{}", &rest[..pos]));
        }
        return Some(ctor_name.to_string());
    }
    if ctor_name.starts_with("cp_") {
        if ctor_name.contains("_rej")
            || ctor_name.contains("_amb")
            || ctor_name.contains("_stale")
            || ctor_name.contains("_cancel")
        {
            return None;
        }
        // `cp_<label>_ok_p<idx>` -> `cp_<label>_ok`
        if let Some(pos) = ctor_name.find("_ok") {
            return Some(ctor_name[..pos + 3].to_string());
        }
    }
    None
}

/// Map a runtime checker event string (from `next_transitions`) to the matching `FairActionGroup.key`.
fn runtime_event_to_fair_key(ev: &str) -> Option<String> {
    if ev.starts_with("@clock ")
        || ev.contains(" interrupt ")
        || ev.contains("-> Rejected")
        || ev.contains("-> Ambiguous")
        || ev.contains("-> StaleRead")
        || ev.contains("-> Cancel")
        || ev.contains("=> QuorumFailed")
        || ev.contains("=> Ambiguous")
    {
        return None;
    }
    if let Some(rest) = ev.strip_prefix("call ") {
        let fname = rest.split('(').next().unwrap_or(rest).trim();
        return Some(format!("flow_{}", lean_ident(fname)));
    }
    // `@label -> Ok...` or `@label[i] -> Ok` or `@label[i] => QuorumMet`
    if let Some(rest) = ev.strip_prefix('@') {
        let head = rest.split_whitespace().next().unwrap_or(rest);
        if let Some(bpos) = head.find('[') {
            let label = &head[..bpos];
            let idx = head[bpos + 1..].trim_end_matches(']');
            return Some(format!("cp_{}_q{idx}_ok", lean_ident(label)));
        }
        return Some(format!("cp_{}_ok", lean_ident(head)));
    }
    None
}

fn group_fair_ctors(ctors: &[LeanCtorRecord]) -> Vec<FairActionGroup> {
    let mut by_key: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (ci, c) in ctors.iter().enumerate() {
        if let Some(key) = fair_ctor_action_key(&c.name) {
            by_key.entry(key).or_default().push(ci);
        }
    }
    by_key
        .into_iter()
        .map(|(key, ctor_indices)| FairActionGroup {
            def_name: format!("FairAct_{}", lean_ident(&key)),
            key,
            ctor_indices,
        })
        .collect()
}

fn emit_fairness_prelude(
    out: &mut String,
    ir: &IrModule,
    fair_groups: &[FairActionGroup],
) {
    let _ = writeln!(
        out,
        "/-- Infinite execution trace of the unbounded operational semantics `Step`. -/\n\
         def ValidTrace (τ : Nat → Machine) : Prop :=\n\
         \x20 τ 0 = initialMachine ∧ ∀ t : Nat, Step (τ t) (τ (t + 1))\n\n\
         /-- Every state on a valid trace satisfies the unbounded inductive invariant `IndInv`. -/\n\
         theorem trace_ind (τ : Nat → Machine) (hv : ValidTrace τ) : ∀ t : Nat, IndInv (τ t) := by\n\
         \x20 intro t\n\
         \x20 induction t with\n\
         \x20 | zero => rw [hv.1]; exact init_ind\n\
         \x20 | succ k ih => exact step_preserves_ind (τ k) (τ (k + 1)) ih (hv.2 k)\n\n\
         /-- Stuttering-insensitive enabledness `<A>_vars` (matches TLA+ & `liveness.rs`). -/\n\
         def Enabled (A : Machine → Machine → Prop) (m : Machine) : Prop :=\n\
         \x20 ∃ m' : Machine, A m m' ∧ m' ≠ m\n\n\
         /-- Lamport Weak Fairness `WF_vars(A)` on infinite trace `τ`. -/\n\
         def WF (A : Machine → Machine → Prop) (τ : Nat → Machine) : Prop :=\n\
         \x20 ∀ t0 : Nat, (∀ t ≥ t0, Enabled A (τ t)) → ∃ t ≥ t0, A (τ t) (τ (t + 1))\n\n\
         /-- Lamport Strong Fairness `SF_vars(A)` on infinite trace `τ`. -/\n\
         def SF (A : Machine → Machine → Prop) (τ : Nat → Machine) : Prop :=\n\
         \x20 ∀ t0 : Nat, (∀ t1 : Nat, ∃ t ≥ t1, Enabled A (τ t)) → ∃ t ≥ t0, A (τ t) (τ (t + 1))\n\n\
         theorem sf_implies_wf (A : Machine → Machine → Prop) (τ : Nat → Machine) (hsf : SF A τ) :\n\
         \x20   WF A τ := by\n\
         \x20 intro t0 hcont\n\
         \x20 exact hsf t0 (fun t1 => ⟨max t0 t1, Nat.le_max_right _ _, hcont (max t0 t1) (Nat.le_max_left _ _)⟩)\n\n\
         /-- Temporal Leads-To `P ~> Q` over infinite execution trace `τ`. -/\n\
         def LeadsTo (P Q : Machine → Prop) (τ : Nat → Machine) : Prop :=\n\
         \x20 ∀ t0 : Nat, P (τ t0) → ∃ t ≥ t0, Q (τ t)\n\n\
         /-- Unfair 1-Step Progress Rule: every outgoing `Step` from `Stratum` reaches `Goal`. -/\n\
         theorem unfair1_progress\n\
         \x20   (τ : Nat → Machine) (Inv Stratum Goal : Machine → Prop)\n\
         \x20   (hInv : ∀ t, Inv (τ t))\n\
         \x20   (hStep : ∀ t, Step (τ t) (τ (t + 1)))\n\
         \x20   (hDrop : ∀ m m', Inv m → Stratum m → Step m m' → Goal m') :\n\
         \x20   ∀ t0, Stratum (τ t0) → ∃ t ≥ t0, Goal (τ t) := by\n\
         \x20 intro t0 hs0\n\
         \x20 exact ⟨t0 + 1, Nat.le_succ t0, hDrop (τ t0) (τ (t0 + 1)) (hInv t0) hs0 (hStep t0)⟩\n\n\
         /-- Manna-Pnueli / Lamport WF1 Progress Rule (zero Mathlib). -/\n\
         theorem wf1_progress\n\
         \x20   (τ : Nat → Machine) (Inv Stratum Goal : Machine → Prop) (A : Machine → Machine → Prop)\n\
         \x20   (hInv : ∀ t, Inv (τ t))\n\
         \x20   (hStep : ∀ t, Step (τ t) (τ (t + 1)))\n\
         \x20   (hWF : WF A τ)\n\
         \x20   (hClosed : ∀ m m', Inv m → Stratum m → Step m m' → Stratum m' ∨ Goal m')\n\
         \x20   (hEn : ∀ m, Inv m → Stratum m → Enabled A m)\n\
         \x20   (hHelp : ∀ m m', Inv m → Stratum m → A m m' → Goal m') :\n\
         \x20   ∀ t0, Stratum (τ t0) → ∃ t ≥ t0, Goal (τ t) := by\n\
         \x20 intro t0 hs0\n\
         \x20 by_cases hreach : ∃ t ≥ t0, Goal (τ t)\n\
         \x20 · exact hreach\n\
         \x20 · exfalso\n\
         \x20   have hstay : ∀ t ≥ t0, Stratum (τ t) := by\n\
         \x20     intro t ht\n\
         \x20     have ⟨k, hk⟩ : ∃ k, t = t0 + k := ⟨t - t0, by omega⟩\n\
         \x20     subst hk\n\
         \x20     induction k with\n\
         \x20     | zero => simpa using hs0\n\
         \x20     | succ j ih =>\n\
         \x20       have hsj := ih (by omega)\n\
         \x20       rcases hClosed (τ (t0 + j)) (τ (t0 + j + 1)) (hInv _) hsj (hStep _) with hst | hg\n\
         \x20       · exact hst\n\
         \x20       · exact False.elim (hreach ⟨t0 + j + 1, by omega, hg⟩)\n\
         \x20   have hen_all : ∀ t ≥ t0, Enabled A (τ t) := fun t ht => hEn (τ t) (hInv t) (hstay t ht)\n\
         \x20   obtain ⟨t, ht, hact⟩ := hWF t0 hen_all\n\
         \x20   have hg := hHelp (τ t) (τ (t + 1)) (hInv t) (hstay t ht) hact\n\
         \x20   exact hreach ⟨t + 1, by omega, hg⟩\n\n\
         /-- Manna-Pnueli / Lamport SF1 Progress Rule (zero Mathlib). -/\n\
         theorem sf1_progress\n\
         \x20   (τ : Nat → Machine) (Inv Stratum EnSet Goal : Machine → Prop) (A : Machine → Machine → Prop)\n\
         \x20   (hInv : ∀ t, Inv (τ t))\n\
         \x20   (hStep : ∀ t, Step (τ t) (τ (t + 1)))\n\
         \x20   (hSF : SF A τ)\n\
         \x20   (hClosed : ∀ m m', Inv m → Stratum m → Step m m' → Stratum m' ∨ Goal m')\n\
         \x20   (hRec : ∀ t, Stratum (τ t) → ∃ t' ≥ t, EnSet (τ t') ∨ Goal (τ t'))\n\
         \x20   (hEn : ∀ m, Inv m → Stratum m → EnSet m → Enabled A m)\n\
         \x20   (hHelp : ∀ m m', Inv m → Stratum m → A m m' → Goal m') :\n\
         \x20   ∀ t0, Stratum (τ t0) → ∃ t ≥ t0, Goal (τ t) := by\n\
         \x20 intro t0 hs0\n\
         \x20 by_cases hreach : ∃ t ≥ t0, Goal (τ t)\n\
         \x20 · exact hreach\n\
         \x20 · exfalso\n\
         \x20   have hstay : ∀ t ≥ t0, Stratum (τ t) := by\n\
         \x20     intro t ht\n\
         \x20     have ⟨k, hk⟩ : ∃ k, t = t0 + k := ⟨t - t0, by omega⟩\n\
         \x20     subst hk\n\
         \x20     induction k with\n\
         \x20     | zero => simpa using hs0\n\
         \x20     | succ j ih =>\n\
         \x20       have hsj := ih (by omega)\n\
         \x20       rcases hClosed (τ (t0 + j)) (τ (t0 + j + 1)) (hInv _) hsj (hStep _) with hst | hg\n\
         \x20       · exact hst\n\
         \x20       · exact False.elim (hreach ⟨t0 + j + 1, by omega, hg⟩)\n\
         \x20   have hinf : ∀ t1 : Nat, ∃ t ≥ t1, Enabled A (τ t) := by\n\
         \x20     intro t1\n\
         \x20     let t_start := max t0 t1\n\
         \x20     have hs_start : Stratum (τ t_start) := hstay t_start (Nat.le_max_left _ _)\n\
         \x20     obtain ⟨t, ht, hchoice⟩ := hRec t_start hs_start\n\
         \x20     rcases hchoice with hen | hg\n\
         \x20     · exact ⟨t, Nat.le_trans (Nat.le_max_right _ _) ht,\n\
         \x20              hEn (τ t) (hInv t) (hstay t (Nat.le_trans (Nat.le_max_left _ _) ht)) hen⟩\n\
         \x20     · exact False.elim (hreach ⟨t, Nat.le_trans (Nat.le_max_left _ _) ht, hg⟩)\n\
         \x20   obtain ⟨t, ht, hact⟩ := hSF t0 hinf\n\
         \x20   have hg := hHelp (τ t) (τ (t + 1)) (hInv t) (hstay t ht) hact\n\
         \x20   exact hreach ⟨t + 1, by omega, hg⟩\n\n\
         /-- Constructive Well-Founded Ranking Induction on `Nat` (for unbounded Nat countdowns). -/\n\
         theorem rank_leads_to\n\
         \x20   (τ : Nat → Machine) (Inv Region Q : Machine → Prop) (rank : Machine → Nat)\n\
         \x20   (hInv : ∀ t, Inv (τ t))\n\
         \x20   (hZero : ∀ m, Inv m → Region m → rank m = 0 → Q m)\n\
         \x20   (hDrop : ∀ t, Region (τ t) → rank (τ t) > 0 → ∃ t' ≥ t, (Region (τ t') ∧ rank (τ t') < rank (τ t)) ∨ Q (τ t')) :\n\
         \x20   ∀ t0, Region (τ t0) → ∃ t ≥ t0, Q (τ t) := by\n\
         \x20 have haux : ∀ bound : Nat, ∀ t0 : Nat, Region (τ t0) → rank (τ t0) ≤ bound → ∃ t ≥ t0, Q (τ t) := by\n\
         \x20   intro bound\n\
         \x20   induction bound with\n\
         \x20   | zero =>\n\
         \x20     intro t0 hreg hle\n\
         \x20     exact ⟨t0, Nat.le_refl _, hZero (τ t0) (hInv t0) hreg (by omega)⟩\n\
         \x20   | succ b ih =>\n\
         \x20     intro t0 hreg hle\n\
         \x20     by_cases hz : rank (τ t0) = 0\n\
         \x20     · exact ⟨t0, Nat.le_refl _, hZero (τ t0) (hInv t0) hreg hz⟩\n\
         \x20     · obtain ⟨t1, ht1, hstep⟩ := hDrop t0 hreg (by omega)\n\
         \x20       rcases hstep with ⟨hreg1, hlt⟩ | hq\n\
         \x20       · obtain ⟨t2, ht2, hq⟩ := ih t1 hreg1 (by omega)\n\
         \x20         exact ⟨t2, Nat.le_trans ht1 ht2, hq⟩\n\
         \x20       · exact ⟨t1, ht1, hq⟩\n\
         \x20 intro t0 hreg\n\
         \x20 exact haux (rank (τ t0)) t0 hreg (Nat.le_refl _)\n"
    );

    // Emit each fair progress action predicate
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

    for fg in fair_groups {
        let mut disj = Vec::new();
        for &ci in &fg.ctor_indices {
            let c = &ctors[ci];
            let src_fexpr = format_frame_ctor_expr(ir.version, &c.src_frame, &c.src_frame_args);
            let mut conjs = vec![format!(
                "__m = {{ state := {}, frame := {src_fexpr} }}",
                c.src_state_var
            )];
            for p in &c.premises {
                conjs.push(format!("({p})"));
            }
            conjs.push(format!(
                "__m' = {{ state := {}, frame := {} }}",
                c.next_state_expr, c.next_frame_expr
            ));
            let body = conjs.join(" ∧ ");
            if c.binders.is_empty() {
                disj.push(format!("({body})"));
            } else {
                let mut ex = String::new();
                for (bn, bt) in &c.binders {
                    let _ = write!(ex, "∃ ({bn} : {bt}), ");
                }
                disj.push(format!("({ex}{body})"));
            }
        }
        let body = if disj.is_empty() {
            "False".to_string()
        } else {
            emit_balanced_or(&disj)
        };
        let _ = writeln!(
            out,
            "/-- Fair progress action `{}` (adversarial faults are NEVER fair). -/\n\
             def {} (__m __m' : Machine) : Prop :=\n  {body}\n",
            fg.key, fg.def_name
        );
    }

    // Emit FairTrace_None, FairTrace_Weak, FairTrace_Strong
    let _ = writeln!(out, "def FairTrace_None (_τ : Nat → Machine) : Prop := True\n");
    if fair_groups.is_empty() {
        let _ = writeln!(out, "def FairTrace_Weak (_τ : Nat → Machine) : Prop := True\n");
        let _ = writeln!(out, "def FairTrace_Strong (_τ : Nat → Machine) : Prop := True\n");
    } else {
        let wf_terms: Vec<String> = fair_groups
            .iter()
            .map(|fg| format!("WF {} τ", fg.def_name))
            .collect();
        let sf_terms: Vec<String> = fair_groups
            .iter()
            .map(|fg| format!("SF {} τ", fg.def_name))
            .collect();
        let _ = writeln!(
            out,
            "def FairTrace_Weak (τ : Nat → Machine) : Prop :=\n  {}\n",
            wf_terms.join(" ∧ ")
        );
        let _ = writeln!(
            out,
            "def FairTrace_Strong (τ : Nat → Machine) : Prop :=\n  {}\n",
            sf_terms.join(" ∧ ")
        );
    }
}

// ---------------------------------------------------------------------------
// Abstract Bucket Graph & Well-Founded Stratum Synthesis
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct AbstractBucket {
    frame_label: String,
    conjs: Vec<String>,
}

fn max_u64_const_in_liveness(ir: &IrModule) -> u64 {
    let mut m = 0u64;
    let mut scan = |e: &Expr| {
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
                Expr::FnCall { args, .. } | Expr::MethodCall { args, .. } => {
                    for a in args {
                        stack.push(a);
                    }
                }
                _ => {}
            }
        }
    };
    for lv in &ir.liveness {
        if let Some(tr) = &lv.trigger {
            scan(tr);
        }
        scan(&lv.goal);
    }
    m
}

fn augment_u64_thresholds_from_liveness(
    ir: &IrModule,
    rel_fields: &BTreeSet<String>,
    u64_thresh: &mut BTreeMap<String, u64>,
) {
    let u64_fields: BTreeSet<&str> = ir
        .fields
        .iter()
        .filter(|f| f.ty == TypeExpr::U64)
        .map(|f| f.name.as_str())
        .collect();
    let mut scan = |e: &Expr| {
        let mut stack = vec![e];
        while let Some(cur) = stack.pop() {
            match cur {
                Expr::Binary { left, right, .. } => {
                    if let (Expr::Ident(f), Expr::U64(c)) | (Expr::U64(c), Expr::Ident(f)) =
                        (left.as_ref(), right.as_ref())
                        && u64_fields.contains(f.as_str())
                        && !rel_fields.contains(f)
                        && *c <= 16
                    {
                        let entry = u64_thresh.entry(f.clone()).or_insert(0);
                        if *c > *entry {
                            *entry = *c;
                        }
                    }
                    stack.push(left);
                    stack.push(right);
                }
                Expr::Unary { expr, .. } => stack.push(expr),
                _ => {}
            }
        }
    };
    for lv in &ir.liveness {
        if let Some(tr) = &lv.trigger {
            scan(tr);
        }
        scan(&lv.goal);
    }
}

fn abstract_state_to_bucket(
    ir: &IrModule,
    st: &MachineState,
    u64_thresh: &BTreeMap<String, u64>,
    u64_rel_pairs: &BTreeSet<(String, String)>,
    cp_arg_types: &BTreeMap<String, Vec<TypeExpr>>,
) -> AbstractBucket {
    let mut conjs = Vec::new();
    for f in &ir.fields {
        if let Some(val) = st.fields.get(&f.name) {
            let lhs = format!("__s.{}", lean_ident(&f.name));
            emit_val_abs_constraints(&lhs, &f.name, val, &f.ty, ir, u64_thresh, &mut conjs);
        }
    }
    for (fa, fb) in u64_rel_pairs {
        if let (Some(Value::U64(va)), Some(Value::U64(vb))) =
            (st.fields.get(fa), st.fields.get(fb))
        {
            let la = format!("__s.{}", lean_ident(fa));
            let lb = format!("__s.{}", lean_ident(fb));
            if va == vb {
                conjs.push(format!("{la} = {lb}"));
            } else if va < vb {
                conjs.push(format!("{la} < {lb}"));
            } else {
                conjs.push(format!("{lb} < {la}"));
            }
        }
    }
    let frame_label = if let Some(fr) = st.primary_frame() {
        if let Some((_, cp)) = ir.find_checkpoint(&fr.checkpoint) {
            for (lname, lty) in &cp.live_locals {
                if let Some(lval) = fr.locals.get(lname) {
                    emit_val_abs_constraints(&lean_ident(lname), lname, lval, lty, ir, u64_thresh, &mut conjs);
                }
            }
            if cp.quorum.is_some() {
                for (bi, br) in fr.quorum_branches.iter().enumerate() {
                    let qs = match br.status {
                        QuorumBranchStatus::Pending => "QStatus.Pending",
                        QuorumBranchStatus::Ok => "QStatus.Ok",
                        QuorumBranchStatus::Rejected => "QStatus.Rejected",
                        QuorumBranchStatus::Ambiguous => "QStatus.Ambiguous",
                    };
                    conjs.push(format!("q_{bi} = {qs}"));
                }
            } else if let Some(atys) = cp_arg_types.get(&cp.label) {
                for (ai, (aval, aty)) in fr.pending_args.iter().zip(atys.iter()).enumerate() {
                    emit_val_abs_constraints(
                        &format!("parg_{ai}"),
                        "",
                        aval,
                        aty,
                        ir,
                        u64_thresh,
                        &mut conjs,
                    );
                }
            }
            cp.label.clone()
        } else {
            "Idle".to_string()
        }
    } else {
        "Idle".to_string()
    };
    AbstractBucket { frame_label, conjs }
}

/// Edge in the abstract bucket graph: `(fair_action_idx: Option<usize>, dst_bucket, non_stuttering)`.
type BucketEdge = (Option<usize>, usize, bool);

#[allow(clippy::type_complexity)]
fn build_abstract_bucket_graph(
    ir: &IrModule,
    reachable_hints: &[MachineState],
    hint_cfg: &CheckConfig,
    u64_thresh: &BTreeMap<String, u64>,
    u64_rel_pairs: &BTreeSet<(String, String)>,
    cp_arg_types: &BTreeMap<String, Vec<TypeExpr>>,
    fair_groups: &[FairActionGroup],
) -> (
    Vec<AbstractBucket>,
    Vec<usize>,
    Vec<BTreeSet<BucketEdge>>,
    Vec<Vec<usize>>,
) {
    let fair_idx_by_key: BTreeMap<&str, usize> = fair_groups
        .iter()
        .enumerate()
        .map(|(i, fg)| (fg.key.as_str(), i))
        .collect();

    let mut bucket_to_idx: BTreeMap<AbstractBucket, usize> = BTreeMap::new();
    let mut buckets: Vec<AbstractBucket> = Vec::new();
    let mut state_to_bucket: Vec<usize> = Vec::with_capacity(reachable_hints.len());
    let mut bucket_states: Vec<Vec<usize>> = Vec::new();

    for (si, st) in reachable_hints.iter().enumerate() {
        let ab = abstract_state_to_bucket(ir, st, u64_thresh, u64_rel_pairs, cp_arg_types);
        let bi = if let Some(&idx) = bucket_to_idx.get(&ab) {
            idx
        } else {
            let idx = buckets.len();
            bucket_to_idx.insert(ab.clone(), idx);
            buckets.push(ab);
            bucket_states.push(Vec::new());
            idx
        };
        state_to_bucket.push(bi);
        bucket_states[bi].push(si);
    }

    let mut state_idx: BTreeMap<MachineState, usize> = BTreeMap::new();
    for (si, st) in reachable_hints.iter().enumerate() {
        state_idx.insert(st.clone(), si);
    }

    let mut bucket_edges: Vec<BTreeSet<BucketEdge>> = vec![BTreeSet::new(); buckets.len()];
    for (si, st) in reachable_hints.iter().enumerate() {
        let bu = state_to_bucket[si];
        for (ev, _, nxt) in next_transitions(ir, st, hint_cfg).unwrap_or_default() {
            if let Some(&sj) = state_idx.get(&nxt) {
                let bv = state_to_bucket[sj];
                let fidx = runtime_event_to_fair_key(&ev)
                    .and_then(|k| fair_idx_by_key.get(k.as_str()).copied());
                let non_stutter = nxt != *st;
                bucket_edges[bu].insert((fidx, bv, non_stutter));
            }
        }
    }

    (buckets, state_to_bucket, bucket_edges, bucket_states)
}

#[derive(Clone, Debug)]
enum SynthesizedStratum {
    UnfairStep {
        buckets: Vec<usize>,
    },
    Wf1 {
        buckets: Vec<usize>,
        helpful_fair_idx: usize,
    },
    Sf1 {
        buckets: Vec<usize>,
        en_buckets: Vec<usize>,
        helpful_fair_idx: usize,
        inner_strata: Vec<SynthesizedStratum>,
    },
}

/// Recursive Reverse WF1 / SF1 Stratum Synthesizer over `!Goal` abstract buckets.
/// Returns strata in **bottom-up order** (stratum `0` transitions directly into `goal_set`).
fn synthesize_strata(
    target_unranked: &BTreeSet<usize>,
    goal_set: &BTreeSet<usize>,
    bucket_edges: &[BTreeSet<BucketEdge>],
    bucket_enabled_fair: &[BTreeSet<usize>],
    mode: FairnessMode,
    depth: usize,
) -> Option<Vec<SynthesizedStratum>> {
    if depth > 6 {
        return None;
    }
    let mut ranked = goal_set.clone();
    let mut unranked = target_unranked.clone();
    let mut strata: Vec<SynthesizedStratum> = Vec::new();

    while !unranked.is_empty() {
        // 1. Try single-bucket Unfair / WF1 step
        let mut progressed = false;
        let candidates: Vec<usize> = unranked.iter().copied().collect();
        for b in candidates {
            // Closure: every edge from `b` stays in `{b} ∪ ranked`
            let closed = bucket_edges[b]
                .iter()
                .all(|&(_, dst, _)| dst == b || ranked.contains(&dst));
            if !closed || bucket_edges[b].is_empty() {
                continue;
            }
            if mode == FairnessMode::None {
                // Every outgoing edge must strictly enter `ranked`
                let all_drop = bucket_edges[b].iter().all(|&(_, dst, _)| ranked.contains(&dst));
                if all_drop {
                    strata.push(SynthesizedStratum::UnfairStep { buckets: vec![b] });
                    unranked.remove(&b);
                    ranked.insert(b);
                    progressed = true;
                    break;
                }
            } else {
                // Find a fair action enabled at `b` whose EVERY edge from `b` enters `ranked`
                let mut chosen_fair: Option<usize> = None;
                for &fi in &bucket_enabled_fair[b] {
                    let edges_for_fi: Vec<_> = bucket_edges[b]
                        .iter()
                        .filter(|&&(ef, _, _)| ef == Some(fi))
                        .collect();
                    if !edges_for_fi.is_empty()
                        && edges_for_fi
                            .iter()
                            .all(|&&(_, dst, ns)| ns && ranked.contains(&dst))
                    {
                        chosen_fair = Some(fi);
                        break;
                    }
                }
                if let Some(fi) = chosen_fair {
                    strata.push(SynthesizedStratum::Wf1 {
                        buckets: vec![b],
                        helpful_fair_idx: fi,
                    });
                    unranked.remove(&b);
                    ranked.insert(b);
                    progressed = true;
                    break;
                }
            }
        }
        if progressed {
            continue;
        }

        // 2. If Strong Fairness, try SF1 over a sink SCC of `unranked`
        if mode != FairnessMode::Strong {
            return None;
        }
        let u_list: Vec<usize> = unranked.iter().copied().collect();
        let u_idx: BTreeMap<usize, usize> =
            u_list.iter().enumerate().map(|(i, &b)| (b, i)).collect();
        let mut adj = vec![Vec::new(); u_list.len()];
        for (i, &b) in u_list.iter().enumerate() {
            for &(_, dst, _) in &bucket_edges[b] {
                if let Some(&j) = u_idx.get(&dst) {
                    adj[i].push(j);
                }
            }
        }
        let sccs = tarjan_sccs(u_list.len(), &adj);
        let mut sf_progressed = false;
        for scc in sccs {
            let scc_buckets: BTreeSet<usize> = scc.iter().map(|&i| u_list[i]).collect();
            // Must be a sink in `unranked` (all outgoing edges stay in `scc_buckets ∪ ranked`)
            let is_sink = scc_buckets.iter().all(|&b| {
                bucket_edges[b]
                    .iter()
                    .all(|&(_, dst, _)| scc_buckets.contains(&dst) || ranked.contains(&dst))
            });
            if !is_sink {
                continue;
            }
            // Collect candidate fair actions that can exit `scc_buckets` into `ranked`
            let mut cand_fairs: BTreeSet<usize> = BTreeSet::new();
            for &b in &scc_buckets {
                for &(ef, dst, ns) in &bucket_edges[b] {
                    if ns && ranked.contains(&dst)
                        && let Some(fi) = ef
                    {
                        cand_fairs.insert(fi);
                    }
                }
            }
            for fi in cand_fairs {
                // Every `fi` edge from ANY state in `scc_buckets` must land in `ranked`
                let all_fi_drop = scc_buckets.iter().all(|&b| {
                    bucket_edges[b]
                        .iter()
                        .filter(|&&(ef, _, _)| ef == Some(fi))
                        .all(|&(_, dst, ns)| ns && ranked.contains(&dst))
                });
                if !all_fi_drop {
                    continue;
                }
                let en_set: BTreeSet<usize> = scc_buckets
                    .iter()
                    .copied()
                    .filter(|&b| bucket_enabled_fair[b].contains(&fi))
                    .collect();
                if en_set.is_empty() {
                    continue;
                }
                let rem_in_scc: BTreeSet<usize> =
                    scc_buckets.difference(&en_set).copied().collect();
                let mut inner_goal = ranked.clone();
                inner_goal.extend(en_set.iter().copied());
                let Some(inner_strata) = synthesize_strata(
                    &rem_in_scc,
                    &inner_goal,
                    bucket_edges,
                    bucket_enabled_fair,
                    mode,
                    depth + 1,
                ) else {
                    continue;
                };
                strata.push(SynthesizedStratum::Sf1 {
                    buckets: scc_buckets.iter().copied().collect(),
                    en_buckets: en_set.iter().copied().collect(),
                    helpful_fair_idx: fi,
                    inner_strata,
                });
                for b in scc_buckets {
                    unranked.remove(&b);
                    ranked.insert(b);
                }
                sf_progressed = true;
                break;
            }
            if sf_progressed {
                break;
            }
        }
        if !sf_progressed {
            return None;
        }
    }
    Some(strata)
}

// ---------------------------------------------------------------------------
// Unbounded Nat Countdown Detection (Class 2)
// ---------------------------------------------------------------------------

struct CountdownPlan {
    field_name: String,
    dec_fair_idx: usize,
    finish_fair_idx: usize,
}

/// Detect whether a liveness property `P ~> Q` is driven by an unbounded `u64` (`Nat`) countdown
/// field `f` (`f > 0 => f := f - 1` under a fair action, followed by `f == 0 => Q` under a fair
/// action, with no `!Q` step increasing `f`).
fn detect_unbounded_nat_countdown(
    ir: &IrModule,
    lv: &LivenessDecl,
    ctors: &[LeanCtorRecord],
    fair_groups: &[FairActionGroup],
) -> Option<CountdownPlan> {
    // Only consider modules with 0 checkpoints (pure state transitions) or Idle-framed countdowns
    let u64_fields: Vec<&str> = ir
        .fields
        .iter()
        .filter(|f| f.ty == TypeExpr::U64)
        .map(|f| f.name.as_str())
        .collect();
    if u64_fields.is_empty() {
        return None;
    }
    let goal_str = emit_lean_prop_expr(&lv.goal, ir, &LeanEnv::for_state(ir, "__s"));
    let _ = goal_str;

    for fname in u64_fields {
        let fid = lean_ident(fname);
        let dec_pat = format!("{fid} := __s.{fid} - 1");
        let assign_pat = format!("{fid} :=");

        // Find a fair constructor that decrements `fid` by 1 when `__s.<fid> > 0` (or `≥ 1`)
        let mut dec_match: Option<(usize, usize)> = None;
        let mut finish_match: Option<(usize, usize)> = None;
        for (fi, fg) in fair_groups.iter().enumerate() {
            for &ci in &fg.ctor_indices {
                let c = &ctors[ci];
                if c.src_frame != "Idle" || c.dst_frame != "Idle" {
                    continue;
                }
                let next_norm = c.next_state_expr.replace(['(', ')'], "");
                let decrements = next_norm.contains(&dec_pat);
                let guards_pos = c.premises.iter().any(|p| {
                    let pn = p.replace(['(', ')'], "");
                    pn.contains(&format!("__s.{fid} > 0"))
                        || pn.contains(&format!("0 < __s.{fid}"))
                        || pn.contains(&format!("__s.{fid} ≥ 1"))
                        || pn.contains(&format!("1 ≤ __s.{fid}"))
                        || pn.contains(&format!("__s.{fid} ≠ 0"))
                });
                if decrements && guards_pos {
                    dec_match = Some((fi, ci));
                }
                let guards_zero = c.premises.iter().any(|p| {
                    let pn = p.replace(['(', ')'], "");
                    pn.contains(&format!("__s.{fid} = 0")) || pn.contains(&format!("0 = __s.{fid}"))
                });
                let preserves_f = !c.next_state_expr.contains(&assign_pat);
                if guards_zero && preserves_f {
                    finish_match = Some((fi, ci));
                }
            }
        }
        let (dec_fi, _) = dec_match?;
        let (fin_fi, _) = finish_match?;
        if dec_fi == fin_fi {
            continue;
        }
        return Some(CountdownPlan {
            field_name: fname.to_string(),
            dec_fair_idx: dec_fi,
            finish_fair_idx: fin_fi,
        });
    }
    None
}

// ---------------------------------------------------------------------------
// Lean 4 Proof Emission for a Single Liveness Property
// ---------------------------------------------------------------------------

fn render_bucket_pred(ir: &IrModule, b: &AbstractBucket) -> String {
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
    let frame_body = if b.conjs.is_empty() {
        "True".to_string()
    } else {
        b.conjs.join(" ∧ ")
    };
    if b.frame_label == "Idle" {
        format!(
            "(match __m.frame with | CheckpointFrame.Idle => let __s := __m.state; ({frame_body}) | _ => False)"
        )
    } else if let Some((_, cp)) = ir.find_checkpoint(&b.frame_label) {
        let fbinders = cp_frame_binders(ir, cp, &cp_arg_types);
        let fargs: Vec<String> = fbinders.iter().map(|(n, _)| n.clone()).collect();
        let fpat = format_frame_ctor_expr(ir.version, &b.frame_label, &fargs);
        format!(
            "(match __m.frame with | {fpat} => let __s := __m.state; ({frame_body}) | _ => False)"
        )
    } else {
        "False".to_string()
    }
}

fn default_lean_witness_for_type(ty: &str, ir: &IrModule) -> String {
    match ty {
        "Nat" => "0".to_string(),
        "Bool" => "false".to_string(),
        "String" => "\"\"".to_string(),
        "Unit" => "()".to_string(),
        _ if ty.starts_with("Option ") => "none".to_string(),
        _ if ty.starts_with("Set_") => format!("{ty}.empty"),
        _ if ty.starts_with("Map_") => format!("{ty}.empty"),
        _ => {
            if let Some(vs) = ir.enums.get(ty)
                && let Some(first) = vs.first()
            {
                return format!("{ty}.{first}");
            }
            if ir.opaques.contains(ty) {
                return "()".to_string();
            }
            "default".to_string()
        }
    }
}

fn emit_fair_hyp_extract(
    out: &mut String,
    pad: &str,
    fair_idx: usize,
    total_fair: usize,
    mode: FairnessMode,
    want_wf: bool,
    target_name: &str,
) {
    let proj = if total_fair <= 1 {
        "hfair".to_string()
    } else {
        let mut p = "hfair".to_string();
        for _ in 0..fair_idx {
            p.push_str(".2");
        }
        if fair_idx + 1 < total_fair {
            p.push_str(".1");
        }
        p
    };
    if want_wf && mode == FairnessMode::Strong {
        let _ = writeln!(out, "{pad}have {target_name} := sf_implies_wf _ τ ({proj})");
    } else {
        let _ = writeln!(out, "{pad}have {target_name} := {proj}");
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_enabled_proof_for_fair_group(
    out: &mut String,
    pad: &str,
    ir: &IrModule,
    ctors: &[LeanCtorRecord],
    fg: &FairActionGroup,
    simp_list: &str,
) {
    // Match the first constructor in `fg` (or try each via `first | (...) | (...)`)
    let mut attempts = Vec::new();
    for (alt_idx, &ci) in fg.ctor_indices.iter().enumerate() {
        let c = &ctors[ci];
        let mut subst_next_state = c.next_state_expr.clone();
        let mut subst_next_frame = c.next_frame_expr.clone();
        let mut ex_witnesses = Vec::new();
        // Binder 0 is always `__s : State`; next binders are frame args (matched by `cases`/`match`),
        // and any remaining binders are flow params / return values (`__p_*`, `__rv*`).
        for (bn, bt) in &c.binders {
            if bn == &c.src_state_var {
                ex_witnesses.push("__m.state".to_string());
            } else if c.src_frame_args.contains(bn) {
                ex_witnesses.push(bn.clone());
            } else {
                let w = default_lean_witness_for_type(bt, ir);
                subst_next_state = subst_next_state.replace(bn, &w);
                subst_next_frame = subst_next_frame.replace(bn, &w);
                ex_witnesses.push(w);
            }
        }
        let next_s = subst_next_state.replace(&c.src_state_var, "__m.state");
        let next_f = subst_next_frame.replace(&c.src_state_var, "__m.state");
        let mut inj = String::new();
        if fg.ctor_indices.len() > 1 {
            // Balanced-or injection is tricky, so emit `simp_all [FairAct_...]` with witness `next_m`!
            let _ = alt_idx;
            inj = format!(
                "(refine ⟨{{ state := {next_s}, frame := {next_f} }}, ?_, ?_⟩; \
                 · dsimp only [{}]; simp_all [{simp_list}]; (try omega); done; \
                 · intro heq; simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff]; (try omega); done)",
                fg.def_name
            );
        } else {
            let w_tuple = ex_witnesses.join(", ");
            let _ = write!(
                inj,
                "(refine ⟨{{ state := {next_s}, frame := {next_f} }}, ?_, ?_⟩\n\
                 {pad}  · dsimp only [{}]; refine ⟨{w_tuple}, ?_⟩; simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff{simp_list}]; (try omega); done\n\
                 {pad}  · intro heq; have hst := congrArg Machine.state heq; have hfr := congrArg Machine.frame heq; simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff{simp_list}]; (try omega); done)",
                fg.def_name
            );
        }
        attempts.push(inj);
    }
    if attempts.len() == 1 {
        let _ = writeln!(out, "{pad}rcases __m with ⟨__s, __fr⟩");
        let _ = writeln!(out, "{pad}cases __fr <;> simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff{simp_list}]");
        let c = &ctors[fg.ctor_indices[0]];
        let mut subst_next_state = c.next_state_expr.clone();
        let mut subst_next_frame = c.next_frame_expr.clone();
        let mut ex_witnesses = Vec::new();
        for (bn, bt) in &c.binders {
            if bn == &c.src_state_var {
                ex_witnesses.push("__s".to_string());
            } else if c.src_frame_args.contains(bn) {
                ex_witnesses.push(bn.clone());
            } else {
                let w = default_lean_witness_for_type(bt, ir);
                subst_next_state = subst_next_state.replace(bn, &w);
                subst_next_frame = subst_next_frame.replace(bn, &w);
                ex_witnesses.push(w);
            }
        }
        let w_tuple = ex_witnesses.join(", ");
        let _ = writeln!(
            out,
            "{pad}all_goals (refine ⟨{{ state := {subst_next_state}, frame := {subst_next_frame} }}, ?_, ?_⟩)"
        );
        let _ = writeln!(
            out,
            "{pad}· dsimp only [{}]; refine ⟨{w_tuple}, ?_⟩; first | (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff{simp_list}]; (try omega); done) | grind",
            fg.def_name
        );
        let _ = writeln!(
            out,
            "{pad}· intro heq; have hst := congrArg Machine.state heq; have hfr := congrArg Machine.frame heq; first | (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff{simp_list}]; (try omega); done) | grind"
        );
    } else {
        let _ = writeln!(out, "{pad}rcases __m with ⟨__s, __fr⟩");
        let _ = writeln!(out, "{pad}cases __fr <;> simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff{simp_list}]");
        let mut branches = Vec::new();
        for &ci in &fg.ctor_indices {
            let c = &ctors[ci];
            let mut subst_next_state = c.next_state_expr.clone();
            let mut subst_next_frame = c.next_frame_expr.clone();
            for (bn, bt) in &c.binders {
                if bn != &c.src_state_var && !c.src_frame_args.contains(bn) {
                    let w = default_lean_witness_for_type(bt, ir);
                    subst_next_state = subst_next_state.replace(bn, &w);
                    subst_next_frame = subst_next_frame.replace(bn, &w);
                }
            }
            branches.push(format!(
                "(refine ⟨{{ state := {subst_next_state}, frame := {subst_next_frame} }}, ?_, ?_⟩; (dsimp only [{}]; first | (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff{simp_list}]; (try omega); done) | grind); (intro heq; have hst := congrArg Machine.state heq; have hfr := congrArg Machine.frame heq; first | (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff{simp_list}]; (try omega); done) | grind))",
                fg.def_name
            ));
        }
        let _ = writeln!(out, "{pad}all_goals (first | {})", branches.join(" | "));
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_stratum_lemma(
    out: &mut String,
    ir: &IrModule,
    lv_id: &str,
    prefix: &str,
    stratum: &SynthesizedStratum,
    goal_def: &str,
    goal_unfolds: &[String],
    mode: FairnessMode,
    ctors: &[LeanCtorRecord],
    fair_groups: &[FairActionGroup],
    buckets: &[AbstractBucket],
    simp_list: &str,
) -> String {
    let fair_ty = match mode {
        FairnessMode::None => "FairTrace_None",
        FairnessMode::Weak => "FairTrace_Weak",
        FairnessMode::Strong => "FairTrace_Strong",
    };

    let (stratum_buckets, stratum_def) = match stratum {
        SynthesizedStratum::UnfairStep { buckets: bs }
        | SynthesizedStratum::Wf1 { buckets: bs, .. }
        | SynthesizedStratum::Sf1 { buckets: bs, .. } => {
            let def_name = format!("Stratum_{lv_id}_{prefix}");
            let disj: Vec<String> = bs.iter().map(|&b| render_bucket_pred(ir, &buckets[b])).collect();
            let body = if disj.is_empty() {
                "False".to_string()
            } else {
                emit_balanced_or(&disj)
            };
            let _ = writeln!(out, "private def {def_name} (__m : Machine) : Prop :=\n  {body}\n");
            (bs.as_slice(), def_name)
        }
    };
    let _ = stratum_buckets;

    let mut all_unfolds: Vec<String> = vec![stratum_def.clone(), goal_def.to_string()];
    for u in goal_unfolds {
        if !all_unfolds.contains(u) {
            all_unfolds.push(u.clone());
        }
    }
    let unfold_csv = all_unfolds.join(", ");

    let lemma_name = format!("progress_{lv_id}_{prefix}");

    match stratum {
        SynthesizedStratum::UnfairStep { .. } => {
            let _ = writeln!(
                out,
                "private theorem {lemma_name} (τ : Nat → Machine) (hv : ValidTrace τ) (hfair : {fair_ty} τ) :\n\
                 \x20   ∀ t, {stratum_def} (τ t) → ∃ t' ≥ t, {goal_def} (τ t') := by\n\
                 \x20 have hInv := trace_ind τ hv\n\
                 \x20 exact unfair1_progress τ IndInv {stratum_def} {goal_def} hInv hv.2 (by\n\
                 \x20   intro __m __m' hinv hst hstep\n\
                 \x20   cases hstep <;> dsimp only [{unfold_csv}, IndInv] at hinv hst ⊢ <;>\n\
                 \x20     (try repeat (any_goals rcases hst with hst | hst)) <;>\n\
                 \x20     all_goals first | (simp_all [{unfold_csv}{simp_list}]; (try omega); done) | grind)\n"
            );
        }
        SynthesizedStratum::Wf1 {
            helpful_fair_idx, ..
        } => {
            let fg = &fair_groups[*helpful_fair_idx];
            let _ = writeln!(
                out,
                "private theorem {lemma_name} (τ : Nat → Machine) (hv : ValidTrace τ) (hfair : {fair_ty} τ) :\n\
                 \x20   ∀ t, {stratum_def} (τ t) → ∃ t' ≥ t, {goal_def} (τ t') := by\n\
                 \x20 have hInv := trace_ind τ hv"
            );
            emit_fair_hyp_extract(
                out,
                "  ",
                *helpful_fair_idx,
                fair_groups.len(),
                mode,
                true,
                "hWF_help",
            );
            let _ = writeln!(
                out,
                "  exact wf1_progress τ IndInv {stratum_def} {goal_def} {} hInv hv.2 hWF_help",
                fg.def_name
            );
            // hClosed
            let _ = writeln!(
                out,
                "    (by\n\
                 \x20     intro __m __m' hinv hst hstep\n\
                 \x20     cases hstep <;> dsimp only [{unfold_csv}, IndInv] at hinv hst ⊢ <;>\n\
                 \x20       (try repeat (any_goals rcases hst with hst | hst)) <;>\n\
                 \x20       all_goals first | (simp_all [{unfold_csv}{simp_list}]; (try omega); done) | grind)"
            );
            // hEn
            let _ = writeln!(out, "    (by");
            let _ = writeln!(out, "      intro __m hinv hst");
            let _ = writeln!(out, "      dsimp only [{stratum_def}] at hst");
            let _ = writeln!(out, "      repeat (any_goals rcases hst with hst | hst)");
            emit_enabled_proof_for_fair_group(out, "      ", ir, ctors, fg, simp_list);
            let _ = writeln!(out, "    )");
            // hHelp
            let _ = writeln!(
                out,
                "    (by\n\
                 \x20     intro __m __m' hinv hst hact\n\
                 \x20     dsimp only [{unfold_csv}, {}] at hst hact ⊢\n\
                 \x20     repeat (any_goals rcases hact with hact | hact)\n\
                 \x20     all_goals (repeat (any_goals rcases hact with ⟨_, hact⟩))\n\
                 \x20     all_goals (repeat (any_goals rcases hst with hst | hst))\n\
                 \x20     all_goals first | (simp_all [{unfold_csv}{simp_list}]; (try omega); done) | grind)\n",
                fg.def_name
            );
        }
        SynthesizedStratum::Sf1 {
            en_buckets,
            helpful_fair_idx,
            inner_strata,
            ..
        } => {
            let fg = &fair_groups[*helpful_fair_idx];
            let en_def = format!("EnSet_{lv_id}_{prefix}");
            let en_disj: Vec<String> = en_buckets
                .iter()
                .map(|&b| render_bucket_pred(ir, &buckets[b]))
                .collect();
            let en_body = if en_disj.is_empty() {
                "False".to_string()
            } else {
                emit_balanced_or(&en_disj)
            };
            let _ = writeln!(out, "private def {en_def} (__m : Machine) : Prop :=\n  {en_body}\n");

            // Emit inner recurrence chain: from any bucket in `Stratum`, reach `EnSet ∨ Goal`!
            let rec_goal_def = format!("RecGoal_{lv_id}_{prefix}");
            let _ = writeln!(
                out,
                "private def {rec_goal_def} (__m : Machine) : Prop :=\n  {en_def} __m ∨ {goal_def} __m\n"
            );

            let mut cur_lower = rec_goal_def.clone();
            let mut cur_unfolds = goal_unfolds.to_vec();
            cur_unfolds.push(goal_def.to_string());
            cur_unfolds.push(en_def.clone());
            cur_unfolds.push(rec_goal_def.clone());
            let mut inner_lemmas: Vec<(String, String)> = Vec::new();
            for (ii, istr) in inner_strata.iter().enumerate() {
                let ipfx = format!("{prefix}_in{ii}");
                let il = emit_stratum_lemma(
                    out,
                    ir,
                    lv_id,
                    &ipfx,
                    istr,
                    &cur_lower,
                    &cur_unfolds,
                    mode,
                    ctors,
                    fair_groups,
                    buckets,
                    simp_list,
                );
                let istr_def = format!("Stratum_{lv_id}_{ipfx}");
                inner_lemmas.push((istr_def.clone(), il));
                let next_lower = format!("Lower_{lv_id}_{ipfx}");
                let _ = writeln!(
                    out,
                    "private def {next_lower} (__m : Machine) : Prop :=\n  {istr_def} __m ∨ {cur_lower} __m\n"
                );
                cur_unfolds.push(istr_def);
                cur_unfolds.push(next_lower.clone());
                cur_lower = next_lower;
            }

            // Compose inner recurrence lemma `hRec` via linear chain theorems (no deep nesting!)
            let rec_lemma = format!("recurrence_{lv_id}_{prefix}");
            let mut prev_chain = format!("chain_{lv_id}_{prefix}_base");
            let _ = writeln!(
                out,
                "private theorem {prev_chain} (τ : Nat → Machine) (_hv : ValidTrace τ) (_hfair : {fair_ty} τ) :\n\
                 \x20   ∀ t, {rec_goal_def} (τ t) → ∃ t' ≥ t, {rec_goal_def} (τ t') :=\n\
                 \x20 fun t h => ⟨t, Nat.le_refl _, h⟩\n"
            );
            let mut layer_lower = rec_goal_def.clone();
            for (ii, (_, ilemma)) in inner_lemmas.iter().enumerate() {
                let ipfx = format!("{prefix}_in{ii}");
                let next_lower = format!("Lower_{lv_id}_{ipfx}");
                let next_chain = format!("chain_{lv_id}_{ipfx}");
                let _ = writeln!(
                    out,
                    "private theorem {next_chain} (τ : Nat → Machine) (hv : ValidTrace τ) (hfair : {fair_ty} τ) :\n\
                     \x20   ∀ t, {next_lower} (τ t) → ∃ t' ≥ t, {rec_goal_def} (τ t') := by\n\
                     \x20 intro t h\n\
                     \x20 rcases h with hst | hlow\n\
                     \x20 · obtain ⟨t1, h1, hlow1⟩ := {ilemma} τ hv hfair t hst\n\
                     \x20   obtain ⟨t2, h2, hrg⟩ := {prev_chain} τ hv hfair t1 hlow1\n\
                     \x20   exact ⟨t2, Nat.le_trans h1 h2, hrg⟩\n\
                     \x20 · exact {prev_chain} τ hv hfair t hlow\n"
                );
                layer_lower = next_lower;
                prev_chain = next_chain;
            }

            let _ = writeln!(
                out,
                "private theorem {rec_lemma} (τ : Nat → Machine) (hv : ValidTrace τ) (hfair : {fair_ty} τ) :\n\
                 \x20   ∀ t, {stratum_def} (τ t) → ∃ t' ≥ t, {en_def} (τ t') ∨ {goal_def} (τ t') := by\n\
                 \x20 intro t hst\n\
                 \x20 have htop : {layer_lower} (τ t) := by\n\
                 \x20   dsimp only [{stratum_def}] at hst\n\
                 \x20   repeat (any_goals rcases hst with hst | hst)\n\
                 \x20   all_goals first | (simp_all [{layer_lower}, {rec_goal_def}, {en_def}, {unfold_csv}{}]; done) | grind\n\
                 \x20 exact {prev_chain} τ hv hfair t htop\n",
                inner_lemmas
                    .iter()
                    .enumerate()
                    .map(|(ii, (sd, _))| format!(", {sd}, Lower_{lv_id}_{prefix}_in{ii}"))
                    .collect::<String>()
            );

            // Now emit the SF1 progress theorem!
            let _ = writeln!(
                out,
                "private theorem {lemma_name} (τ : Nat → Machine) (hv : ValidTrace τ) (hfair : {fair_ty} τ) :\n\
                 \x20   ∀ t, {stratum_def} (τ t) → ∃ t' ≥ t, {goal_def} (τ t') := by\n\
                 \x20 have hInv := trace_ind τ hv"
            );
            emit_fair_hyp_extract(
                out,
                "  ",
                *helpful_fair_idx,
                fair_groups.len(),
                mode,
                false,
                "hSF_help",
            );
            let _ = writeln!(
                out,
                "  exact sf1_progress τ IndInv {stratum_def} {en_def} {goal_def} {} hInv hv.2 hSF_help",
                fg.def_name
            );
            // hClosed
            let _ = writeln!(
                out,
                "    (by\n\
                 \x20     intro __m __m' hinv hst hstep\n\
                 \x20     cases hstep <;> dsimp only [{unfold_csv}, IndInv] at hinv hst ⊢ <;>\n\
                 \x20       (try repeat (any_goals rcases hst with hst | hst)) <;>\n\
                 \x20       all_goals first | (simp_all [{unfold_csv}{simp_list}]; (try omega); done) | grind)"
            );
            // hRec
            let _ = writeln!(out, "    ({rec_lemma} τ hv hfair)");
            // hEn
            let _ = writeln!(out, "    (by");
            let _ = writeln!(out, "      intro __m hinv hst hen");
            let _ = writeln!(out, "      dsimp only [{en_def}] at hen");
            let _ = writeln!(out, "      repeat (any_goals rcases hen with hen | hen)");
            emit_enabled_proof_for_fair_group(out, "      ", ir, ctors, fg, simp_list);
            let _ = writeln!(out, "    )");
            // hHelp
            let _ = writeln!(
                out,
                "    (by\n\
                 \x20     intro __m __m' hinv hst hact\n\
                 \x20     dsimp only [{unfold_csv}, {}] at hst hact ⊢\n\
                 \x20     repeat (any_goals rcases hact with hact | hact)\n\
                 \x20     all_goals (repeat (any_goals rcases hact with ⟨_, hact⟩))\n\
                 \x20     all_goals (repeat (any_goals rcases hst with hst | hst))\n\
                 \x20     all_goals first | (simp_all [{unfold_csv}{simp_list}]; (try omega); done) | grind)\n",
                fg.def_name
            );
        }
    }

    lemma_name
}

#[allow(clippy::too_many_arguments)]
fn emit_single_liveness_proof(
    out: &mut String,
    ir: &IrModule,
    lv: &LivenessDecl,
    mode: FairnessMode,
    ctors: &[LeanCtorRecord],
    fair_groups: &[FairActionGroup],
    buckets: &[AbstractBucket],
    state_to_bucket: &[usize],
    bucket_edges: &[BTreeSet<BucketEdge>],
    bucket_states: &[Vec<usize>],
    reachable_hints: &[MachineState],
    simp_list: &str,
) {
    let lid = lean_ident(&lv.id);
    let env_m = LeanEnv::for_state(ir, "__m.state");
    let trig_prop = match &lv.trigger {
        Some(tr) => emit_lean_prop_expr(tr, ir, &env_m),
        None => "True".to_string(),
    };
    let goal_prop = emit_lean_prop_expr(&lv.goal, ir, &env_m);
    let fair_ty = match mode {
        FairnessMode::None => "FairTrace_None",
        FairnessMode::Weak => "FairTrace_Weak",
        FairnessMode::Strong => "FairTrace_Strong",
    };

    let trig_def = format!("LiveTrig_{lid}");
    let goal_def = format!("LiveGoal_{lid}");
    let _ = writeln!(
        out,
        "/-- Liveness property `{}` ({:?}): {} -/\n\
         def {trig_def} (__m : Machine) : Prop := {trig_prop}\n\
         def {goal_def} (__m : Machine) : Prop := {goal_prop}\n",
        lv.id, mode, lv.description
    );

    // First check Class 2: Unbounded `Nat` Countdown via `rank_leads_to`!
    if mode != FairnessMode::None
        && let Some(cd) = detect_unbounded_nat_countdown(ir, lv, ctors, fair_groups)
    {
        emit_countdown_liveness_proof(
            out,
            ir,
            &lid,
            &trig_def,
            &goal_def,
            fair_ty,
            mode,
            ctors,
            fair_groups,
            &cd,
            simp_list,
        );
        return;
    }

    // Class 1: General Stratified WF1 / SF1 Synthesis over abstract `IndInv` buckets
    let mut goal_buckets: BTreeSet<usize> = BTreeSet::new();
    let mut trig_buckets: BTreeSet<usize> = BTreeSet::new();
    for (bi, sidxs) in bucket_states.iter().enumerate() {
        let all_goal = !sidxs.is_empty()
            && sidxs.iter().all(|&si| {
                eval_expr(&lv.goal, ir, &reachable_hints[si].fields, &BTreeMap::new(), None)
                    .is_ok_and(|v| v == Value::Bool(true))
            });
        if all_goal {
            goal_buckets.insert(bi);
        }
        let any_trig = sidxs.iter().any(|&si| match &lv.trigger {
            None => true,
            Some(tr) => eval_expr(tr, ir, &reachable_hints[si].fields, &BTreeMap::new(), None)
                .is_ok_and(|v| v == Value::Bool(true)),
        });
        if any_trig {
            trig_buckets.insert(bi);
        }
    }

    // Compute `!goal` buckets reachable from `trig_buckets`
    let mut bad_buckets: BTreeSet<usize> = BTreeSet::new();
    let mut q: VecDeque<usize> = VecDeque::new();
    for &tb in &trig_buckets {
        if !goal_buckets.contains(&tb) && bad_buckets.insert(tb) {
            q.push_back(tb);
        }
    }
    while let Some(u) = q.pop_front() {
        for &(_, v, _) in &bucket_edges[u] {
            if !goal_buckets.contains(&v) && bad_buckets.insert(v) {
                q.push_back(v);
            }
        }
    }

    // Determine which fair actions are enabled at EVERY concrete state inside each bucket
    let fair_idx_by_key: BTreeMap<&str, usize> = fair_groups
        .iter()
        .enumerate()
        .map(|(i, fg)| (fg.key.as_str(), i))
        .collect();
    let hint_cfg = CheckConfig::default();
    let mut bucket_enabled_fair: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); buckets.len()];
    for (bi, sidxs) in bucket_states.iter().enumerate() {
        if sidxs.is_empty() {
            continue;
        }
        let mut common: Option<BTreeSet<usize>> = None;
        for &si in sidxs {
            let st = &reachable_hints[si];
            let mut en = BTreeSet::new();
            for (ev, _, nxt) in next_transitions(ir, st, &hint_cfg).unwrap_or_default() {
                if nxt != *st
                    && let Some(fk) = runtime_event_to_fair_key(&ev)
                    && let Some(&fi) = fair_idx_by_key.get(fk.as_str())
                {
                    en.insert(fi);
                }
            }
            common = Some(match common {
                None => en,
                Some(prev) => prev.intersection(&en).copied().collect(),
            });
        }
        if let Some(cset) = common {
            bucket_enabled_fair[bi] = cset;
        }
    }

    let _ = state_to_bucket;
    let synthesized = synthesize_strata(
        &bad_buckets,
        &goal_buckets,
        bucket_edges,
        &bucket_enabled_fair,
        mode,
        0,
    );

    let Some(strata) = synthesized else {
        // Honest Anti-Vacuity: unprovable/false liveness property — emit the exact target
        // theorem statement WITHOUT `sorry` so the official Lean 4 kernel REJECTS it!
        let _ = writeln!(
            out,
            "-- No sound well-founded {mode:?} ranking exists for `{}` (livelock / deadlock / insufficient fairness).\n\
             -- Emitting honest non-sorry theorem obligation so the official Lean 4 kernel rejects it.\n\
             theorem unbounded_liveness_{lid} :\n\
             \x20   ∀ τ : Nat → Machine, ValidTrace τ → {fair_ty} τ → LeadsTo {trig_def} {goal_def} τ := by\n\
             \x20 intro τ hv hfair t0 hp0\n\
             \x20 exact ⟨t0, Nat.le_refl _, by simp_all [{trig_def}, {goal_def}]⟩\n",
            lv.id
        );
        return;
    };

    // Emit bottom-up stratum lemmas and linear chain theorems!
    let mut cur_lower = goal_def.clone();
    let mut prev_chain = format!("chain_{lid}_base");
    let _ = writeln!(
        out,
        "private theorem {prev_chain} (τ : Nat → Machine) (_hv : ValidTrace τ) (_hfair : {fair_ty} τ) :\n\
         \x20   ∀ t, {goal_def} (τ t) → ∃ t' ≥ t, {goal_def} (τ t') :=\n\
         \x20 fun t h => ⟨t, Nat.le_refl _, h⟩\n"
    );
    let mut stratum_defs_all = Vec::new();
    let mut lower_defs_all = Vec::new();
    let mut top_unfolds: Vec<String> = vec![goal_def.clone()];
    for (si, st) in strata.iter().enumerate() {
        let pfx = format!("s{si}");
        let slemma = emit_stratum_lemma(
            out,
            ir,
            &lid,
            &pfx,
            st,
            &cur_lower,
            &top_unfolds,
            mode,
            ctors,
            fair_groups,
            buckets,
            simp_list,
        );
        let sdef = format!("Stratum_{lid}_{pfx}");
        let next_lower = format!("Lower_{lid}_{pfx}");
        let next_chain = format!("chain_{lid}_{pfx}");
        let _ = writeln!(
            out,
            "private def {next_lower} (__m : Machine) : Prop :=\n  {sdef} __m ∨ {cur_lower} __m\n"
        );
        let _ = writeln!(
            out,
            "private theorem {next_chain} (τ : Nat → Machine) (hv : ValidTrace τ) (hfair : {fair_ty} τ) :\n\
             \x20   ∀ t, {next_lower} (τ t) → ∃ t' ≥ t, {goal_def} (τ t') := by\n\
             \x20 intro t h\n\
             \x20 rcases h with hst | hlow\n\
             \x20 · obtain ⟨t1, h1, hlow1⟩ := {slemma} τ hv hfair t hst\n\
             \x20   obtain ⟨t2, h2, hq⟩ := {prev_chain} τ hv hfair t1 hlow1\n\
             \x20   exact ⟨t2, Nat.le_trans h1 h2, hq⟩\n\
             \x20 · exact {prev_chain} τ hv hfair t hlow\n"
        );
        stratum_defs_all.push(sdef.clone());
        lower_defs_all.push(next_lower.clone());
        top_unfolds.push(sdef);
        top_unfolds.push(next_lower.clone());
        cur_lower = next_lower;
        prev_chain = next_chain;
    }

    // Main theorem: `IndInv (τ t0) ∧ LiveTrig (τ t0) → cur_lower (τ t0)` -> `prev_chain`!
    let mut extra_defs = String::new();
    for d in &stratum_defs_all {
        let _ = write!(extra_defs, ", {d}");
    }
    for d in &lower_defs_all {
        let _ = write!(extra_defs, ", {d}");
    }
    let all_cps = ir.all_checkpoints();
    let mut ind_defs = String::from("IndInv, IndInv_Idle");
    for (_, cp) in &all_cps {
        let _ = write!(ind_defs, ", IndInv_{}", cp.label);
    }
    let _ = writeln!(
        out,
        "/-- Main UNBOUNDED Fair Liveness Theorem for `{}` (zero `sorryAx`, holds for all Nat/String values). -/\n\
         theorem unbounded_liveness_{lid} :\n\
         \x20   ∀ τ : Nat → Machine, ValidTrace τ → {fair_ty} τ → LeadsTo {trig_def} {goal_def} τ := by\n\
         \x20 intro τ hv hfair t0 hp0\n\
         \x20 have hinv0 := trace_ind τ hv t0\n\
         \x20 have htop : {cur_lower} (τ t0) := by\n\
         \x20   rcases hmeq : τ t0 with ⟨__s, __fr⟩\n\
         \x20   rw [hmeq] at hinv0 hp0\n\
         \x20   cases __fr <;> dsimp only [{ind_defs}, {trig_def}] at hinv0 hp0\n\
         \x20   all_goals (repeat (any_goals rcases hinv0 with hinv0 | hinv0))\n\
         \x20   all_goals first | (simp_all [{goal_def}{extra_defs}{simp_list}]; (try omega); done) | grind\n\
         \x20 exact {prev_chain} τ hv hfair t0 htop\n",
        lv.id
    );
}

#[allow(clippy::too_many_arguments)]
fn emit_countdown_liveness_proof(
    out: &mut String,
    ir: &IrModule,
    lid: &str,
    trig_def: &str,
    goal_def: &str,
    fair_ty: &str,
    mode: FairnessMode,
    ctors: &[LeanCtorRecord],
    fair_groups: &[FairActionGroup],
    cd: &CountdownPlan,
    simp_list: &str,
) {
    let fid = lean_ident(&cd.field_name);
    let dec_fg = &fair_groups[cd.dec_fair_idx];
    let fin_fg = &fair_groups[cd.finish_fair_idx];
    let rank_def = format!("rank_{lid}");

    let _ = writeln!(
        out,
        "/-- Well-founded unbounded Nat countdown ranking function for `{lid}` (field `{}`). -/\n\
         def {rank_def} (__m : Machine) : Nat :=\n\
         \x20 __m.state.{fid} + 1\n",
        cd.field_name
    );

    let _ = writeln!(
        out,
        "/-- Main UNBOUNDED Nat-Countdown Fair Liveness Theorem for `{lid}` (holds for ALL arbitrary Nat!). -/\n\
         theorem unbounded_liveness_{lid} :\n\
         \x20   ∀ τ : Nat → Machine, ValidTrace τ → {fair_ty} τ → LeadsTo {trig_def} {goal_def} τ := by\n\
         \x20 intro τ hv hfair t0 hp0\n\
         \x20 have hInv := trace_ind τ hv"
    );
    emit_fair_hyp_extract(
        out,
        "  ",
        cd.dec_fair_idx,
        fair_groups.len(),
        mode,
        true,
        "hWF_dec",
    );
    emit_fair_hyp_extract(
        out,
        "  ",
        cd.finish_fair_idx,
        fair_groups.len(),
        mode,
        true,
        "hWF_fin",
    );
    let _ = writeln!(
        out,
        "  by_cases hq0 : {goal_def} (τ t0)\n\
         \x20 · exact ⟨t0, Nat.le_refl _, hq0⟩\n\
         \x20 · refine rank_leads_to τ IndInv (fun __m => {trig_def} __m ∧ ¬ {goal_def} __m) {goal_def} {rank_def} hInv\n\
         \x20     (by intro __m _ _ hr; dsimp only [{rank_def}] at hr; omega)\n\
         \x20     (by\n\
         \x20       intro t ⟨htrig, hng⟩ _\n\
         \x20       by_cases hz : (τ t).state.{fid} = 0\n\
         \x20       · have hfin := wf1_progress τ IndInv\n\
         \x20           (fun __m => {trig_def} __m ∧ ¬ {goal_def} __m ∧ __m.state.{fid} = 0)\n\
         \x20           {goal_def} {} hInv hv.2 hWF_fin\n\
         \x20           (by intro __m __m' hinv ⟨htr, hng1, hz1⟩ hs; cases hs <;> first | (simp_all [{trig_def}, {goal_def}{simp_list}]; (try omega); done) | grind)\n\
         \x20           (by\n\
         \x20             intro __m hinv ⟨htr, hng1, hz1⟩\n\
         \x20             dsimp only [{trig_def}, {goal_def}] at htr hng1",
        fin_fg.def_name
    );
    emit_enabled_proof_for_fair_group(out, "              ", ir, ctors, fin_fg, simp_list);
    let _ = writeln!(
        out,
        "            )\n\
         \x20           (by intro __m __m' hinv ⟨htr, hng1, hz1⟩ ha; dsimp only [{}] at ha; repeat (any_goals rcases ha with ha | ha); all_goals (repeat (any_goals rcases ha with ⟨_, ha⟩)); all_goals first | (simp_all [{goal_def}{simp_list}]; (try omega); done) | grind)\n\
         \x20           t ⟨htrig, hng, hz⟩\n\
         \x20         obtain ⟨t', ht', hq⟩ := hfin\n\
         \x20         exact ⟨t', ht', Or.inr hq⟩\n\
         \x20       · let k := (τ t).state.{fid}\n\
         \x20         have hkpos : k > 0 := Nat.pos_of_ne_zero hz\n\
         \x20         have hdec := wf1_progress τ IndInv\n\
         \x20           (fun __m => {trig_def} __m ∧ ¬ {goal_def} __m ∧ __m.state.{fid} = k)\n\
         \x20           (fun __m => ({trig_def} __m ∧ ¬ {goal_def} __m ∧ __m.state.{fid} < k) ∨ {goal_def} __m)\n\
         \x20           {} hInv hv.2 hWF_dec\n\
         \x20           (by intro __m __m' hinv ⟨htr, hng1, hk1⟩ hs; cases hs <;> first | (simp_all [{trig_def}, {goal_def}{simp_list}]; (try omega); done) | grind)\n\
         \x20           (by\n\
         \x20             intro __m hinv ⟨htr, hng1, hk1⟩\n\
         \x20             dsimp only [{trig_def}, {goal_def}] at htr hng1",
        fin_fg.def_name, dec_fg.def_name
    );
    emit_enabled_proof_for_fair_group(out, "              ", ir, ctors, dec_fg, simp_list);
    let _ = writeln!(
        out,
        "            )\n\
         \x20           (by intro __m __m' hinv ⟨htr, hng1, hk1⟩ ha; dsimp only [{}] at ha; repeat (any_goals rcases ha with ha | ha); all_goals (repeat (any_goals rcases ha with ⟨_, ha⟩)); all_goals first | (simp_all [{trig_def}, {goal_def}{simp_list}]; (try omega); done) | grind)\n\
         \x20           t ⟨htrig, hng, rfl⟩\n\
         \x20         obtain ⟨t', ht', hres⟩ := hdec\n\
         \x20         rcases hres with ⟨htr', hng', hlt⟩ | hq\n\
         \x20         · exact ⟨t', ht', Or.inl ⟨⟨htr', hng'⟩, by dsimp only [{rank_def}]; omega⟩⟩\n\
         \x20         · exact ⟨t', ht', Or.inr hq⟩)\n\
         \x20     t0 ⟨hp0, hq0⟩\n",
        dec_fg.def_name
    );
}
