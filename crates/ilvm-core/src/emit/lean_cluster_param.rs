//! Parameterized `∀ N : Nat` Distributed Cluster & Majority-Quorum Consensus Lean 4 Emitter.
//!
//! Pure, zero-I/O, zero-external-dependency, `#![forbid(unsafe_code)]`.
//!
//! Provides two machine-checked, zero-Mathlib, zero-`sorryAx` parameterized proof modes:
//!
//! 1. **General Symbolic `Fin N` Lifting (`emit_lean_cluster_parameterized`)**:
//!    Lifts any ILVM `cluster` module into `ClusterState (N : Nat)` over `Fin N` nodes with
//!    unbounded `Nat`/`String`/`opaque` node fields, unbounded per-route message soup, and all
//!    enabled adversarial faults (drop, dup, reorder, partition, crash-restart).
//!    - Proves **unrestricted `∀ (N : Nat) (c : ClusterState N), Reachable c → SafetyInv c`**
//!      for protocols whose safety relies on `AllNodes`, `LocalInv`, `QuorumSupport(min ≤ 2)`,
//!      non-pigeonhole `Agreement`, and `CALM`.
//!    - Automatically derives tight symbolic bounds (`N ≤ 2` / `N ≤ 3`) for fixed 1-peer-vote
//!      `AtMostOne` protocols, and proves unrestricted `∀ (N : Nat)` CALM monotonicity.
//!
//! 2. **Parameterized Multi-Term Majority-Quorum Raft Consensus (`emit_lean_param_raft_quorum`)**:
//!    Driven directly by the `.ilvm` module's `durable` fields (`term`, `voted_in_term`), `Role`
//!    enum, and adversarial fault config (`cfg.faults`). Emits:
//!    - Constructive zero-Mathlib `countFin` + `quorum_intersection`:
//!      `∀ (N : Nat) (Q1 Q2 : Fin N → Bool), 2 * countFin N Q1 > N → 2 * countFin N Q2 > N → ∃ v, Q1 v ∧ Q2 v`
//!    - `unbounded_param_raft_election_safety`:
//!      `∀ (N : Nat) (c : ClusterState N), Reachable c → ∀ n1 n2 : Fin N, role n1 = Leader → role n2 = Leader → term n1 = term n2 → n1 = n2`
//!    - `unbounded_param_raft_quorum_support`: every Leader holds a strict majority of durable votes
//!    - `unbounded_param_calm_monotonic_term`: `∀ (N : Nat) (c c' : ClusterState N), Step c c' → ∀ n, term n ≤ term' n`
//!
//! Anti-vacuity guarantee:
//! - If `voted_in_term` is omitted from `durable` in the `.ilvm` spec (Raft §5.2 volatile-vote
//!   bug), `node_crash` wipes `voted_for := fun _ => none` and Lean 4 rejects `step_preserves_ind`.
//! - If `strict_majority` is `false` (`2 * countFin N Q ≥ N`), Lean 4 rejects `quorum_intersection`.
//! - If `force_unbounded_n` is `true` on a 1-peer-vote spec (`distributed_leader_lease`), Lean 4
//!   rejects unrestricted `∀ N : Nat` because `N = 4` has a split-brain counterexample.

use std::collections::BTreeSet;
use std::fmt::Write;

use crate::ast::ClusterInvariantKind;
use crate::distributed::ClusterCheckConfig;
use crate::emit::lean_cluster::emit_lean_cluster_param_general;
use crate::ir::{IrModule, to_pascal_case};

/// Options controlling parameterized `∀ N : Nat` distributed proof generation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParamClusterOptions {
    /// If `true`, forbids tightening `N ≤ k` pigeonhole bounds on general cluster specs
    /// (used for anti-vacuity verification that 1-peer-vote protocols are rejected for arbitrary `N`).
    pub force_unbounded_n: bool,
    /// For majority-quorum Raft emission, require strict majority `2 * votes > N` (`true`, sound)
    /// vs. weakened `2 * votes ≥ N` (`false`, anti-vacuity negative that Lean 4 must reject).
    pub strict_majority: bool,
}

impl Default for ParamClusterOptions {
    fn default() -> Self {
        Self {
            force_unbounded_n: false,
            strict_majority: true,
        }
    }
}

/// Emit a complete standalone Lean 4 parameterized `∀ N : Nat` proof for any ILVM `cluster` spec.
pub fn emit_lean_cluster_parameterized(ir: &IrModule, cfg: &ClusterCheckConfig) -> String {
    emit_lean_cluster_parameterized_with_options(ir, cfg, ParamClusterOptions::default())
}

/// Emit a parameterized `∀ N : Nat` Lean 4 proof with explicit options (e.g., anti-vacuity testing).
pub fn emit_lean_cluster_parameterized_with_options(
    ir: &IrModule,
    cfg: &ClusterCheckConfig,
    opts: ParamClusterOptions,
) -> String {
    emit_lean_cluster_param_general(ir, cfg, opts.force_unbounded_n)
}

/// Detect whether an ILVM cluster module models Raft-style leader election eligible for
/// automatic lifting into full parameterized multi-term majority-quorum consensus (`∀ N, ∀ term`).
pub fn is_raft_majority_quorum_eligible(ir: &IrModule) -> bool {
    let Some(cluster) = &ir.cluster else {
        return false;
    };
    let has_role_enum = ir.enums.get("Role").is_some_and(|vs| {
        vs.iter().any(|v| v == "Follower")
            && vs.iter().any(|v| v == "Candidate")
            && vs.iter().any(|v| v == "Leader")
    });
    let has_role_field = ir.fields.iter().any(|f| f.name == "role");
    let has_term_field = ir.fields.iter().any(|f| f.name == "term");
    let has_vote_field = ir
        .fields
        .iter()
        .any(|f| f.name == "voted_in_term" || f.name == "voted_for");
    let has_at_most_one = cluster
        .invariants
        .iter()
        .any(|inv| matches!(inv.kind, ClusterInvariantKind::AtMostOne { .. }));
    has_role_enum && has_role_field && has_term_field && has_vote_field && has_at_most_one
}

/// Emit a complete standalone, zero-Mathlib, zero-`sorryAx` Lean 4 proof of **Parameterized
/// Multi-Term Majority-Quorum Raft Election Safety** for **ARBITRARY `N : Nat` AND ARBITRARY
/// UNBOUNDED `term : Nat`** under ALL 5 adversarial faults.
///
/// Crucially, crash durability is derived directly from `ir.cluster.durable_fields`:
/// - `voted_for` survives crash iff `voted_in_term` (or `voted_for`) is declared `durable`
///   (or `monotonic`) in `ir`. If omitted, `node_crash` wipes `voted_for := fun _ => none`
///   and Lean 4's kernel **rejects** `step_preserves_ind` (Raft §5.2 split-brain!).
/// - `term` survives crash iff `term` is declared `durable` or `monotonic` in `ir`. If omitted,
///   `node_crash` wipes `term := 0` and Lean 4's kernel **rejects** `unbounded_param_calm_monotonic_term`.
/// - Quorum intersection requires strict majority (`2 * countFin N Q > N`) when
///   `strict_majority == true`; setting `strict_majority == false` emits `2 * countFin N Q ≥ N`,
///   which Lean 4's kernel **rejects** (even-`N` split-brain!).
pub fn emit_lean_param_raft_quorum(
    ir: &IrModule,
    cfg: &ClusterCheckConfig,
    strict_majority: bool,
) -> String {
    let mut durable_set: BTreeSet<String> = ir
        .fields
        .iter()
        .filter(|f| f.monotonic)
        .map(|f| f.name.clone())
        .collect();
    if let Some(cl) = &ir.cluster {
        for df in &cl.durable_fields {
            durable_set.insert(df.clone());
        }
    }
    let vote_durable =
        durable_set.contains("voted_in_term") || durable_set.contains("voted_for");
    let term_durable = durable_set.contains("term");
    let has_crash = cfg.faults.crash_restart;
    let has_partition = cfg.faults.partition;

    let cmp_op = if strict_majority { ">" } else { "≥" };
    let ns = format!("{}ParamRaftQuorumV{}", to_pascal_case(&ir.name), ir.version);

    let mut out = String::new();
    let _ = writeln!(
        out,
        "-- @generated by ILVM (Intent-Level Virtual Machine) — Parameterized ∀ N Majority-Quorum Raft `{}` v{}",
        ir.name, ir.version
    );
    let _ = writeln!(
        out,
        "-- Arbitrary symbolic node count (∀ N : Nat), arbitrary unbounded election term (∀ term : Nat),"
    );
    let _ = writeln!(
        out,
        "-- unbounded message soup (drop/dup/reorder), partition={has_partition}, crash_restart={has_crash}."
    );
    let _ = writeln!(
        out,
        "-- Extracted durability from ILVM spec: term_durable={term_durable}, vote_durable={vote_durable}, strict_majority={strict_majority}."
    );
    let _ = writeln!(out, "set_option maxHeartbeats 1200000");
    let _ = writeln!(out, "set_option maxRecDepth 4000");
    let _ = writeln!(out, "set_option linter.unusedVariables false");
    let _ = writeln!(out, "set_option linter.unusedSimpArgs false");
    let _ = writeln!(out, "namespace {ns}");
    let _ = writeln!(out);

    // 1. Constructive zero-Mathlib `countFin` + `quorum_intersection`
    let _ = writeln!(
        out,
        "/-- Exact cardinality of a decidable subset `P : Fin N → Bool` (zero Mathlib). -/\n\
         def countFin : (N : Nat) → (Fin N → Bool) → Nat\n\
         \x20 | 0, _ => 0\n\
         \x20 | n + 1, P =>\n\
         \x20   (if P ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) +\n\
         \x20   countFin n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)\n\n\
         private theorem countFin_disjoint :\n\
         \x20   ∀ (N : Nat) (Q1 Q2 : Fin N → Bool),\n\
         \x20     (∀ v : Fin N, ¬(Q1 v = true ∧ Q2 v = true)) →\n\
         \x20     countFin N Q1 + countFin N Q2 ≤ N\n\
         \x20 | 0, _, _, _ => by simp [countFin]\n\
         \x20 | n + 1, Q1, Q2, hdisj => by\n\
         \x20     simp only [countFin]\n\
         \x20     have hlast := hdisj ⟨n, Nat.lt_succ_self n⟩\n\
         \x20     have hsub : ∀ i : Fin n,\n\
         \x20         ¬(Q1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = true ∧\n\
         \x20           Q2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = true) :=\n\
         \x20       fun i => hdisj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩\n\
         \x20     have ih := countFin_disjoint n\n\
         \x20       (fun i => Q1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)\n\
         \x20       (fun i => Q2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)\n\
         \x20       hsub\n\
         \x20     cases hq1 : Q1 ⟨n, Nat.lt_succ_self n⟩ <;>\n\
         \x20     cases hq2 : Q2 ⟨n, Nat.lt_succ_self n⟩ <;> simp_all <;> omega\n\n\
         /-- Pure Pigeonhole Majority Quorum Intersection for ARBITRARY `N : Nat`. -/\n\
         theorem quorum_intersection (N : Nat) (Q1 Q2 : Fin N → Bool)\n\
         \x20   (h1 : 2 * countFin N Q1 {cmp_op} N) (h2 : 2 * countFin N Q2 {cmp_op} N) :\n\
         \x20   ∃ v : Fin N, Q1 v = true ∧ Q2 v = true := by\n\
         \x20 by_cases h : ∃ v : Fin N, Q1 v = true ∧ Q2 v = true\n\
         \x20 · exact h\n\
         \x20 · exfalso\n\
         \x20   have hdisj : ∀ v : Fin N, ¬(Q1 v = true ∧ Q2 v = true) := fun v hv => h ⟨v, hv⟩\n\
         \x20   have hle := countFin_disjoint N Q1 Q2 hdisj\n\
         \x20   omega\n"
    );

    // 2. Role, NodeState, ClusterState, helpers
    let _ = writeln!(
        out,
        "inductive Role where\n\
         \x20 | Follower\n\
         \x20 | Candidate\n\
         \x20 | Leader\n\
         \x20 deriving DecidableEq, Repr\n\n\
         structure NodeState (N : Nat) where\n\
         \x20 role : Role\n\
         \x20 term : Nat\n\
         \x20 voted_for : Nat → Option (Fin N)\n\
         \x20 votes_rcvd : Fin N → Bool\n\
         \x20 crashed : Bool\n\n\
         @[simp] def initialNodeState (N : Nat) : NodeState N := {{\n\
         \x20 role := Role.Follower\n\
         \x20 term := 0\n\
         \x20 voted_for := fun _ => none\n\
         \x20 votes_rcvd := fun _ => false\n\
         \x20 crashed := false\n\
         }}\n\n\
         structure ClusterState (N : Nat) where\n\
         \x20 nodes : Fin N → NodeState N\n\
         \x20 part : Fin N → Bool\n\
         \x20 sent_req : Fin N → Nat → Prop\n\
         \x20 sent_grant : Fin N → Fin N → Nat → Prop\n\n\
         def updateNode {{N : Nat}} (nodes : Fin N → NodeState N) (n : Fin N) (s : NodeState N) :\n\
         \x20   Fin N → NodeState N :=\n\
         \x20 fun k => if k = n then s else nodes k\n\n\
         @[simp] theorem updateNode_same {{N : Nat}} (nodes : Fin N → NodeState N) (n : Fin N) (s : NodeState N) :\n\
         \x20   updateNode nodes n s n = s := by simp [updateNode]\n\n\
         @[simp] theorem updateNode_other {{N : Nat}} (nodes : Fin N → NodeState N) (n k : Fin N) (s : NodeState N)\n\
         \x20   (h : k ≠ n) : updateNode nodes n s k = nodes k := by simp [updateNode, h]\n\n\
         def updateVoteLog {{N : Nat}} (vf : Nat → Option (Fin N)) (t : Nat) (cand : Fin N) :\n\
         \x20   Nat → Option (Fin N) :=\n\
         \x20 fun t' => if t' = t then some cand else vf t'\n\n\
         @[simp] theorem updateVoteLog_same {{N : Nat}} (vf : Nat → Option (Fin N)) (t : Nat) (cand : Fin N) :\n\
         \x20   updateVoteLog vf t cand t = some cand := by simp [updateVoteLog]\n\n\
         @[simp] theorem updateVoteLog_other {{N : Nat}} (vf : Nat → Option (Fin N)) (t t' : Nat) (cand : Fin N)\n\
         \x20   (h : t' ≠ t) : updateVoteLog vf t cand t' = vf t' := by simp [updateVoteLog, h]\n\n\
         def addVote {{N : Nat}} (votes : Fin N → Bool) (voter : Fin N) : Fin N → Bool :=\n\
         \x20 fun k => if k = voter then true else votes k\n\n\
         @[simp] def initialCluster (N : Nat) : ClusterState N := {{\n\
         \x20 nodes := fun _ => initialNodeState N\n\
         \x20 part := fun _ => false\n\
         \x20 sent_req := fun _ _ => False\n\
         \x20 sent_grant := fun _ _ _ => False\n\
         }}\n"
    );

    // 3. Transition relation `Step` (honestly reflects `durable_fields` on `node_crash`!)
    let mut crash_fields = vec![
        "role := Role.Follower".to_string(),
        "votes_rcvd := fun _ => false".to_string(),
        "crashed := true".to_string(),
    ];
    if !term_durable {
        crash_fields.push("term := 0".to_string());
    }
    if !vote_durable {
        crash_fields.push("voted_for := fun _ => none".to_string());
    }
    let crash_update = crash_fields.join(", ");

    let _ = writeln!(
        out,
        "/-- Parameterized Multi-Term Raft transition relation over `Fin N` and unbounded `term : Nat`. -/\n\
         inductive Step {{N : Nat}} : ClusterState N → ClusterState N → Prop where\n\
         \x20 | start_election (c : ClusterState N) (n : Fin N) (new_t : Nat)\n\
         \x20     (hup : (c.nodes n).crashed = false)\n\
         \x20     (hgt : new_t > (c.nodes n).term)\n\
         \x20     (hfresh : (c.nodes n).voted_for new_t = none) :\n\
         \x20     Step c {{ c with\n\
         \x20       nodes := updateNode c.nodes n {{ (c.nodes n) with\n\
         \x20         role := Role.Candidate, term := new_t,\n\
         \x20         voted_for := updateVoteLog (c.nodes n).voted_for new_t n,\n\
         \x20         votes_rcvd := fun v => decide (v = n) }}\n\
         \x20       sent_req := fun s t => c.sent_req s t ∨ (s = n ∧ t = new_t) }}\n\
         \x20 | recv_vote_req_grant (c : ClusterState N) (voter cand : Fin N) (t : Nat)\n\
         \x20     (hup : (c.nodes voter).crashed = false)\n\
         \x20     (hreq : c.sent_req cand t)\n\
         \x20     (hpart : c.part voter = c.part cand)\n\
         \x20     (hgt : t > (c.nodes voter).term)\n\
         \x20     (hfresh : (c.nodes voter).voted_for t = none) :\n\
         \x20     Step c {{ c with\n\
         \x20       nodes := updateNode c.nodes voter {{ (c.nodes voter) with\n\
         \x20         role := Role.Follower, term := t,\n\
         \x20         voted_for := updateVoteLog (c.nodes voter).voted_for t cand,\n\
         \x20         votes_rcvd := fun _ => false }}\n\
         \x20       sent_grant := fun v k t' => c.sent_grant v k t' ∨ (v = voter ∧ k = cand ∧ t' = t) }}\n\
         \x20 | recv_vote_grant_collect (c : ClusterState N) (cand voter : Fin N) (t : Nat)\n\
         \x20     (hup : (c.nodes cand).crashed = false)\n\
         \x20     (hrole : (c.nodes cand).role = Role.Candidate)\n\
         \x20     (hterm : (c.nodes cand).term = t)\n\
         \x20     (hgrant : c.sent_grant voter cand t)\n\
         \x20     (hpart : c.part voter = c.part cand) :\n\
         \x20     Step c {{ c with\n\
         \x20       nodes := updateNode c.nodes cand {{ (c.nodes cand) with\n\
         \x20         votes_rcvd := addVote (c.nodes cand).votes_rcvd voter }} }}\n\
         \x20 | become_leader (c : ClusterState N) (cand : Fin N)\n\
         \x20     (hup : (c.nodes cand).crashed = false)\n\
         \x20     (hrole : (c.nodes cand).role = Role.Candidate)\n\
         \x20     (hmaj : 2 * countFin N (c.nodes cand).votes_rcvd {cmp_op} N) :\n\
         \x20     Step c {{ c with\n\
         \x20       nodes := updateNode c.nodes cand {{ (c.nodes cand) with role := Role.Leader }} }}\n\
         \x20 | step_down (c : ClusterState N) (n : Fin N) (higher_t : Nat)\n\
         \x20     (hup : (c.nodes n).crashed = false)\n\
         \x20     (hgt : higher_t > (c.nodes n).term) :\n\
         \x20     Step c {{ c with\n\
         \x20       nodes := updateNode c.nodes n {{ (c.nodes n) with\n\
         \x20         role := Role.Follower, term := higher_t, votes_rcvd := fun _ => false }} }}"
    );
    if has_partition {
        let _ = writeln!(
            out,
            "  | net_partition (c : ClusterState N) (new_part : Fin N → Bool) :\n\
             \x20     Step c {{ c with part := new_part }}\n\
             \x20 | net_heal (c : ClusterState N) :\n\
             \x20     Step c {{ c with part := fun _ => false }}"
        );
    }
    if has_crash {
        let _ = writeln!(
            out,
            "  | node_crash (c : ClusterState N) (n : Fin N) :\n\
             \x20     Step c {{ c with\n\
             \x20       nodes := updateNode c.nodes n {{ (c.nodes n) with {crash_update} }} }}\n\
             \x20 | node_restart (c : ClusterState N) (n : Fin N)\n\
             \x20     (hcr : (c.nodes n).crashed = true) :\n\
             \x20     Step c {{ c with\n\
             \x20       nodes := updateNode c.nodes n {{ (c.nodes n) with crashed := false }} }}"
        );
    }
    let _ = writeln!(out);

    // 4. Reachable + Inductive Invariant
    let _ = writeln!(
        out,
        "inductive Reachable {{N : Nat}} : ClusterState N → Prop where\n\
         \x20 | init : Reachable (initialCluster N)\n\
         \x20 | step {{c c' : ClusterState N}} : Reachable c → Step c c' → Reachable c'\n\n\
         def GrantRecorded {{N : Nat}} (c : ClusterState N) : Prop :=\n\
         \x20 ∀ (v k : Fin N) (t : Nat), c.sent_grant v k t → (c.nodes v).voted_for t = some k\n\n\
         def SelfVoteRecorded {{N : Nat}} (c : ClusterState N) : Prop :=\n\
         \x20 ∀ (n : Fin N), (c.nodes n).role ≠ Role.Follower →\n\
         \x20   (c.nodes n).voted_for (c.nodes n).term = some n\n\n\
         def VotesBacked {{N : Nat}} (c : ClusterState N) : Prop :=\n\
         \x20 ∀ (cand v : Fin N), (c.nodes cand).role ≠ Role.Follower →\n\
         \x20   (c.nodes cand).votes_rcvd v = true →\n\
         \x20   (c.nodes v).voted_for (c.nodes cand).term = some cand\n\n\
         def LeaderHasMajority {{N : Nat}} (c : ClusterState N) : Prop :=\n\
         \x20 ∀ (n : Fin N), (c.nodes n).role = Role.Leader →\n\
         \x20   2 * countFin N (c.nodes n).votes_rcvd {cmp_op} N\n\n\
         def IndInv {{N : Nat}} (c : ClusterState N) : Prop :=\n\
         \x20 GrantRecorded c ∧ SelfVoteRecorded c ∧ VotesBacked c ∧ LeaderHasMajority c\n\n\
         theorem init_ind (N : Nat) : IndInv (initialCluster N) := by\n\
         \x20 refine ⟨?_, ?_, ?_, ?_⟩\n\
         \x20 · intro v k t h; simp [initialCluster] at h\n\
         \x20 · intro n h; simp [initialCluster, initialNodeState] at h\n\
         \x20 · intro cand v h _; simp [initialCluster, initialNodeState] at h\n\
         \x20 · intro n h; simp [initialCluster, initialNodeState] at h\n"
    );

    // 5. step_preserves_ind
    let _ = writeln!(
        out,
        "theorem step_preserves_ind {{N : Nat}} :\n\
         \x20   ∀ (c c' : ClusterState N), IndInv c → Step c c' → IndInv c' := by\n\
         \x20 intro c c' ⟨hGR, hSV, hVB, hLM⟩ hstep\n\
         \x20 cases hstep with\n\
         \x20 | start_election n new_t hup hgt hfresh =>\n\
         \x20   refine ⟨?_, ?_, ?_, ?_⟩\n\
         \x20   · intro v k t hg; dsimp only at hg ⊢\n\
         \x20     by_cases hvn : v = n\n\
         \x20     · rw [hvn]; simp only [updateNode_same]\n\
         \x20       by_cases ht : t = new_t\n\
         \x20       · rw [hvn, ht] at hg; have := hGR n k new_t hg; rw [hfresh] at this; cases this\n\
         \x20       · rw [updateVoteLog_other _ _ _ _ ht]; rw [hvn] at hg; exact hGR n k t hg\n\
         \x20     · rw [updateNode_other _ _ _ _ hvn]; exact hGR v k t hg\n\
         \x20   · intro m hne; dsimp only at hne ⊢\n\
         \x20     by_cases hmn : m = n\n\
         \x20     · rw [hmn]; simp only [updateNode_same, updateVoteLog_same]\n\
         \x20     · rw [updateNode_other _ _ _ _ hmn] at hne ⊢; exact hSV m hne\n\
         \x20   · intro cand v hne hv; dsimp only at hne hv ⊢\n\
         \x20     by_cases hcn : cand = n\n\
         \x20     · rw [hcn] at hv ⊢; simp only [updateNode_same] at hv ⊢\n\
         \x20       have hvn : v = n := of_decide_eq_true hv\n\
         \x20       rw [hvn]; simp only [updateNode_same, updateVoteLog_same]\n\
         \x20     · rw [updateNode_other _ _ _ _ hcn] at hne hv ⊢\n\
         \x20       by_cases hvn : v = n\n\
         \x20       · rw [hvn]; simp only [updateNode_same]\n\
         \x20         by_cases ht : (c.nodes cand).term = new_t\n\
         \x20         · have hprev := hVB cand v hne hv; rw [hvn, ht, hfresh] at hprev; cases hprev\n\
         \x20         · rw [updateVoteLog_other _ _ _ _ ht]; simpa [hvn] using hVB cand v hne hv\n\
         \x20       · rw [updateNode_other _ _ _ _ hvn]; exact hVB cand v hne hv\n\
         \x20   · intro m hl; dsimp only at hl ⊢\n\
         \x20     by_cases hmn : m = n\n\
         \x20     · rw [hmn] at hl; simp [updateNode_same] at hl\n\
         \x20     · rw [updateNode_other _ _ _ _ hmn] at hl ⊢; exact hLM m hl\n\
         \x20 | recv_vote_req_grant voter cand t hup hreq hpart hgt hfresh =>\n\
         \x20   refine ⟨?_, ?_, ?_, ?_⟩\n\
         \x20   · intro v k t' hg; dsimp only at hg ⊢\n\
         \x20     rcases hg with hg | ⟨rfl, rfl, rfl⟩\n\
         \x20     · by_cases hvv : v = voter\n\
         \x20       · rw [hvv]; simp only [updateNode_same]\n\
         \x20         by_cases ht : t' = t\n\
         \x20         · rw [hvv, ht] at hg; have := hGR voter k t hg; rw [hfresh] at this; cases this\n\
         \x20         · rw [updateVoteLog_other _ _ _ _ ht]; rw [hvv] at hg; exact hGR voter k t' hg\n\
         \x20       · rw [updateNode_other _ _ _ _ hvv]; exact hGR v k t' hg\n\
         \x20     · simp only [updateNode_same, updateVoteLog_same]\n\
         \x20   · intro m hne; dsimp only at hne ⊢\n\
         \x20     by_cases hmv : m = voter\n\
         \x20     · rw [hmv] at hne; simp [updateNode_same] at hne\n\
         \x20     · rw [updateNode_other _ _ _ _ hmv] at hne ⊢; exact hSV m hne\n\
         \x20   · intro k v hne hv; dsimp only at hne hv ⊢\n\
         \x20     by_cases hkv : k = voter\n\
         \x20     · rw [hkv] at hne; simp [updateNode_same] at hne\n\
         \x20     · rw [updateNode_other _ _ _ _ hkv] at hne hv ⊢\n\
         \x20       by_cases hvv : v = voter\n\
         \x20       · rw [hvv]; simp only [updateNode_same]\n\
         \x20         by_cases ht : (c.nodes k).term = t\n\
         \x20         · have hprev := hVB k v hne hv; rw [hvv, ht, hfresh] at hprev; cases hprev\n\
         \x20         · rw [updateVoteLog_other _ _ _ _ ht]; simpa [hvv] using hVB k v hne hv\n\
         \x20       · rw [updateNode_other _ _ _ _ hvv]; exact hVB k v hne hv\n\
         \x20   · intro m hl; dsimp only at hl ⊢\n\
         \x20     by_cases hmv : m = voter\n\
         \x20     · rw [hmv] at hl; simp [updateNode_same] at hl\n\
         \x20     · rw [updateNode_other _ _ _ _ hmv] at hl ⊢; exact hLM m hl\n\
         \x20 | recv_vote_grant_collect cand voter t hup hrole hterm hgrant hpart =>\n\
         \x20   refine ⟨?_, ?_, ?_, ?_⟩\n\
         \x20   · intro v k t' hg; dsimp only at hg ⊢\n\
         \x20     by_cases hvc : v = cand\n\
         \x20     · rw [hvc] at hg ⊢; simp only [updateNode_same]; exact hGR cand k t' hg\n\
         \x20     · rw [updateNode_other _ _ _ _ hvc]; exact hGR v k t' hg\n\
         \x20   · intro m hne; dsimp only at hne ⊢\n\
         \x20     by_cases hmc : m = cand\n\
         \x20     · rw [hmc] at hne ⊢; simp only [updateNode_same] at hne ⊢; exact hSV cand hne\n\
         \x20     · rw [updateNode_other _ _ _ _ hmc] at hne ⊢; exact hSV m hne\n\
         \x20   · intro k v hne hv; dsimp only at hne hv ⊢\n\
         \x20     by_cases hvc : v = cand\n\
         \x20     · rw [hvc]; simp only [updateNode_same]\n\
         \x20       by_cases hkc : k = cand\n\
         \x20       · rw [hkc] at hne hv ⊢; simp only [updateNode_same, addVote] at hne hv ⊢\n\
         \x20         by_cases hvv : v = voter\n\
         \x20         · have hcv : voter = cand := hvv.symm.trans hvc\n\
         \x20           have hg := hGR voter cand t hgrant\n\
         \x20           rw [hterm]\n\
         \x20           exact hcv ▸ hg\n\
         \x20         · simp [hvv] at hv; simpa [hvc] using hVB cand v hne hv\n\
         \x20       · rw [updateNode_other _ _ _ _ hkc] at hne hv ⊢; simpa [hvc] using hVB k v hne hv\n\
         \x20     · rw [updateNode_other _ _ _ _ hvc]\n\
         \x20       by_cases hkc : k = cand\n\
         \x20       · rw [hkc] at hne hv ⊢; simp only [updateNode_same, addVote] at hne hv ⊢\n\
         \x20         by_cases hvv : v = voter\n\
         \x20         · rw [hvv, hterm]; exact hGR voter cand t hgrant\n\
         \x20         · simp [hvv] at hv; exact hVB cand v hne hv\n\
         \x20       · rw [updateNode_other _ _ _ _ hkc] at hne hv ⊢; exact hVB k v hne hv\n\
         \x20   · intro m hl; dsimp only at hl ⊢\n\
         \x20     by_cases hmc : m = cand\n\
         \x20     · rw [hmc] at hl; simp [updateNode_same, hrole] at hl\n\
         \x20     · rw [updateNode_other _ _ _ _ hmc] at hl ⊢; exact hLM m hl\n\
         \x20 | become_leader cand hup hrole hmaj =>\n\
         \x20   refine ⟨?_, ?_, ?_, ?_⟩\n\
         \x20   · intro v k t hg; dsimp only at hg ⊢\n\
         \x20     by_cases hvc : v = cand\n\
         \x20     · rw [hvc] at hg ⊢; simp only [updateNode_same]; exact hGR cand k t hg\n\
         \x20     · rw [updateNode_other _ _ _ _ hvc]; exact hGR v k t hg\n\
         \x20   · intro m hne; dsimp only at hne ⊢\n\
         \x20     by_cases hmc : m = cand\n\
         \x20     · rw [hmc]; simp only [updateNode_same]; exact hSV cand (by rw [hrole]; decide)\n\
         \x20     · rw [updateNode_other _ _ _ _ hmc] at hne ⊢; exact hSV m hne\n\
         \x20   · intro k v hne hv; dsimp only at hne hv ⊢\n\
         \x20     by_cases hvc : v = cand\n\
         \x20     · rw [hvc]; simp only [updateNode_same]\n\
         \x20       by_cases hkc : k = cand\n\
         \x20       · rw [hkc] at hv ⊢; simp only [updateNode_same] at hv ⊢\n\
         \x20         simpa [hvc] using hVB cand v (by rw [hrole]; decide) hv\n\
         \x20       · rw [updateNode_other _ _ _ _ hkc] at hne hv ⊢; simpa [hvc] using hVB k v hne hv\n\
         \x20     · rw [updateNode_other _ _ _ _ hvc]\n\
         \x20       by_cases hkc : k = cand\n\
         \x20       · rw [hkc] at hv ⊢; simp only [updateNode_same] at hv ⊢\n\
         \x20         exact hVB cand v (by rw [hrole]; decide) hv\n\
         \x20       · rw [updateNode_other _ _ _ _ hkc] at hne hv ⊢; exact hVB k v hne hv\n\
         \x20   · intro m hl; dsimp only at hl ⊢\n\
         \x20     by_cases hmc : m = cand\n\
         \x20     · rw [hmc]; simp only [updateNode_same]; exact hmaj\n\
         \x20     · rw [updateNode_other _ _ _ _ hmc] at hl ⊢; exact hLM m hl\n\
         \x20 | step_down n higher_t hup hgt =>\n\
         \x20   refine ⟨?_, ?_, ?_, ?_⟩\n\
         \x20   · intro v k t hg; dsimp only at hg ⊢\n\
         \x20     by_cases hvn : v = n\n\
         \x20     · rw [hvn] at hg ⊢; simp only [updateNode_same]; exact hGR n k t hg\n\
         \x20     · rw [updateNode_other _ _ _ _ hvn]; exact hGR v k t hg\n\
         \x20   · intro m hne; dsimp only at hne ⊢\n\
         \x20     by_cases hmn : m = n\n\
         \x20     · rw [hmn] at hne; simp [updateNode_same] at hne\n\
         \x20     · rw [updateNode_other _ _ _ _ hmn] at hne ⊢; exact hSV m hne\n\
         \x20   · intro k v hne hv; dsimp only at hne hv ⊢\n\
         \x20     by_cases hkn : k = n\n\
         \x20     · rw [hkn] at hne; simp [updateNode_same] at hne\n\
         \x20     · rw [updateNode_other _ _ _ _ hkn] at hne hv ⊢\n\
         \x20       by_cases hvn : v = n\n\
         \x20       · rw [hvn]; simp only [updateNode_same]; simpa [hvn] using hVB k v hne hv\n\
         \x20       · rw [updateNode_other _ _ _ _ hvn]; exact hVB k v hne hv\n\
         \x20   · intro m hl; dsimp only at hl ⊢\n\
         \x20     by_cases hmn : m = n\n\
         \x20     · rw [hmn] at hl; simp [updateNode_same] at hl\n\
         \x20     · rw [updateNode_other _ _ _ _ hmn] at hl ⊢; exact hLM m hl"
    );
    if has_partition {
        let _ = writeln!(
            out,
            "  | net_partition new_part => exact ⟨hGR, hSV, hVB, hLM⟩\n\
             \x20 | net_heal => exact ⟨hGR, hSV, hVB, hLM⟩"
        );
    }
    if has_crash {
        let _ = writeln!(
            out,
            "  | node_crash n =>\n\
             \x20   refine ⟨?_, ?_, ?_, ?_⟩\n\
             \x20   · intro v k t hg; dsimp only at hg ⊢\n\
             \x20     by_cases hvn : v = n\n\
             \x20     · rw [hvn] at hg ⊢; simp only [updateNode_same]; exact hGR n k t hg\n\
             \x20     · rw [updateNode_other _ _ _ _ hvn]; exact hGR v k t hg\n\
             \x20   · intro m hne; dsimp only at hne ⊢\n\
             \x20     by_cases hmn : m = n\n\
             \x20     · rw [hmn] at hne; simp [updateNode_same] at hne\n\
             \x20     · rw [updateNode_other _ _ _ _ hmn] at hne ⊢; exact hSV m hne\n\
             \x20   · intro k v hne hv; dsimp only at hne hv ⊢\n\
             \x20     by_cases hkn : k = n\n\
             \x20     · rw [hkn] at hne; simp [updateNode_same] at hne\n\
             \x20     · rw [updateNode_other _ _ _ _ hkn] at hne hv ⊢\n\
             \x20       by_cases hvn : v = n\n\
             \x20       · rw [hvn]; simp only [updateNode_same]; simpa [hvn] using hVB k v hne hv\n\
             \x20       · rw [updateNode_other _ _ _ _ hvn]; exact hVB k v hne hv\n\
             \x20   · intro m hl; dsimp only at hl ⊢\n\
             \x20     by_cases hmn : m = n\n\
             \x20     · rw [hmn] at hl; simp [updateNode_same] at hl\n\
             \x20     · rw [updateNode_other _ _ _ _ hmn] at hl ⊢; exact hLM m hl\n\
             \x20 | node_restart n hcr =>\n\
             \x20   refine ⟨?_, ?_, ?_, ?_⟩\n\
             \x20   · intro v k t hg; dsimp only at hg ⊢\n\
             \x20     by_cases hvn : v = n\n\
             \x20     · rw [hvn] at hg ⊢; simp only [updateNode_same]; exact hGR n k t hg\n\
             \x20     · rw [updateNode_other _ _ _ _ hvn]; exact hGR v k t hg\n\
             \x20   · intro m hne; dsimp only at hne ⊢\n\
             \x20     by_cases hmn : m = n\n\
             \x20     · rw [hmn] at hne ⊢; simp only [updateNode_same] at hne ⊢; exact hSV n hne\n\
             \x20     · rw [updateNode_other _ _ _ _ hmn] at hne ⊢; exact hSV m hne\n\
             \x20   · intro k v hne hv; dsimp only at hne hv ⊢\n\
             \x20     by_cases hvn : v = n\n\
             \x20     · rw [hvn]; simp only [updateNode_same]\n\
             \x20       by_cases hkn : k = n\n\
             \x20       · rw [hkn] at hne hv ⊢; simp only [updateNode_same] at hne hv ⊢; simpa [hvn] using hVB n v hne hv\n\
             \x20       · rw [updateNode_other _ _ _ _ hkn] at hne hv ⊢; simpa [hvn] using hVB k v hne hv\n\
             \x20     · rw [updateNode_other _ _ _ _ hvn]\n\
             \x20       by_cases hkn : k = n\n\
             \x20       · rw [hkn] at hne hv ⊢; simp only [updateNode_same] at hne hv ⊢; exact hVB n v hne hv\n\
             \x20       · rw [updateNode_other _ _ _ _ hkn] at hne hv ⊢; exact hVB k v hne hv\n\
             \x20   · intro m hl; dsimp only at hl ⊢\n\
             \x20     by_cases hmn : m = n\n\
             \x20     · rw [hmn] at hl ⊢; simp only [updateNode_same] at hl ⊢; exact hLM n hl\n\
             \x20     · rw [updateNode_other _ _ _ _ hmn] at hl ⊢; exact hLM m hl"
        );
    }
    let _ = writeln!(out);

    // 6. Main Parameterized Safety, Quorum Support, and CALM Monotonicity Theorems
    let _ = writeln!(
        out,
        "theorem reachable_ind {{N : Nat}} : ∀ c : ClusterState N, Reachable c → IndInv c := by\n\
         \x20 intro c h\n\
         \x20 induction h with\n\
         \x20 | init => exact init_ind N\n\
         \x20 | step _ hstep ih => exact step_preserves_ind _ _ ih hstep\n\n\
         /-- Main Theorem 1: Parameterized Multi-Term Raft Election Safety for ALL `N : Nat` and ALL `term : Nat`. -/\n\
         theorem unbounded_param_raft_election_safety :\n\
         \x20   ∀ (N : Nat) (c : ClusterState N), Reachable c →\n\
         \x20     ∀ (n1 n2 : Fin N),\n\
         \x20       (c.nodes n1).role = Role.Leader →\n\
         \x20       (c.nodes n2).role = Role.Leader →\n\
         \x20       (c.nodes n1).term = (c.nodes n2).term →\n\
         \x20       n1 = n2 := by\n\
         \x20 intro N c hr n1 n2 hl1 hl2 ht\n\
         \x20 obtain ⟨_, _, hVB, hLM⟩ := reachable_ind c hr\n\
         \x20 have hm1 := hLM n1 hl1\n\
         \x20 have hm2 := hLM n2 hl2\n\
         \x20 obtain ⟨v, hv1, hv2⟩ := quorum_intersection N (c.nodes n1).votes_rcvd (c.nodes n2).votes_rcvd hm1 hm2\n\
         \x20 have h1 := hVB n1 v (by rw [hl1]; decide) hv1\n\
         \x20 have h2 := hVB n2 v (by rw [hl2]; decide) hv2\n\
         \x20 rw [ht] at h1\n\
         \x20 rw [h1] at h2\n\
         \x20 exact Option.some.inj h2\n\n\
         /-- Main Theorem 2: Every elected Leader is backed by a strict majority of durable votes for ALL `N : Nat`. -/\n\
         theorem unbounded_param_raft_quorum_support :\n\
         \x20   ∀ (N : Nat) (c : ClusterState N), Reachable c →\n\
         \x20     ∀ (n : Fin N), (c.nodes n).role = Role.Leader →\n\
         \x20       2 * countFin N (c.nodes n).votes_rcvd {cmp_op} N ∧\n\
         \x20       ∀ (v : Fin N), (c.nodes n).votes_rcvd v = true →\n\
         \x20         (c.nodes v).voted_for (c.nodes n).term = some n := by\n\
         \x20 intro N c hr n hl\n\
         \x20 obtain ⟨_, _, hVB, hLM⟩ := reachable_ind c hr\n\
         \x20 exact ⟨hLM n hl, fun v hv => hVB n v (by rw [hl]; decide) hv⟩\n\n\
         /-- Main Theorem 3: Parameterized CALM monotonicity of `term` across ALL `N : Nat` and ALL faults. -/\n\
         theorem unbounded_param_calm_monotonic_term :\n\
         \x20   ∀ (N : Nat) (c c' : ClusterState N), Step c c' →\n\
         \x20     ∀ (n : Fin N), (c.nodes n).term ≤ (c'.nodes n).term := by\n\
         \x20 intro N c c' hstep n\n\
         \x20 cases hstep with\n\
         \x20 | start_election m new_t _ hgt _ =>\n\
         \x20   dsimp only\n\
         \x20   by_cases h : n = m\n\
         \x20   · rw [h]; simp only [updateNode_same]; omega\n\
         \x20   · rw [updateNode_other _ _ _ _ h]; exact Nat.le_refl _\n\
         \x20 | recv_vote_req_grant voter _ t _ _ _ hgt _ =>\n\
         \x20   dsimp only\n\
         \x20   by_cases h : n = voter\n\
         \x20   · rw [h]; simp only [updateNode_same]; omega\n\
         \x20   · rw [updateNode_other _ _ _ _ h]; exact Nat.le_refl _\n\
         \x20 | recv_vote_grant_collect cand _ _ _ _ _ _ _ =>\n\
         \x20   dsimp only\n\
         \x20   by_cases h : n = cand\n\
         \x20   · rw [h]; simp only [updateNode_same]; exact Nat.le_refl _\n\
         \x20   · rw [updateNode_other _ _ _ _ h]; exact Nat.le_refl _\n\
         \x20 | become_leader cand _ _ _ =>\n\
         \x20   dsimp only\n\
         \x20   by_cases h : n = cand\n\
         \x20   · rw [h]; simp only [updateNode_same]; exact Nat.le_refl _\n\
         \x20   · rw [updateNode_other _ _ _ _ h]; exact Nat.le_refl _\n\
         \x20 | step_down m higher_t _ hgt =>\n\
         \x20   dsimp only\n\
         \x20   by_cases h : n = m\n\
         \x20   · rw [h]; simp only [updateNode_same]; omega\n\
         \x20   · rw [updateNode_other _ _ _ _ h]; exact Nat.le_refl _"
    );
    if has_partition {
        let _ = writeln!(
            out,
            "  | net_partition _ => exact Nat.le_refl _\n\
             \x20 | net_heal => exact Nat.le_refl _"
        );
    }
    if has_crash {
        let _ = writeln!(
            out,
            "  | node_crash m =>\n\
             \x20   dsimp only\n\
             \x20   by_cases h : n = m\n\
             \x20   · rw [h]; simp only [updateNode_same]; exact Nat.le_refl _\n\
             \x20   · rw [updateNode_other _ _ _ _ h]; exact Nat.le_refl _\n\
             \x20 | node_restart m _ =>\n\
             \x20   dsimp only\n\
             \x20   by_cases h : n = m\n\
             \x20   · rw [h]; simp only [updateNode_same]; exact Nat.le_refl _\n\
             \x20   · rw [updateNode_other _ _ _ _ h]; exact Nat.le_refl _"
        );
    }
    let _ = writeln!(out, "\nend {ns}");
    out
}
