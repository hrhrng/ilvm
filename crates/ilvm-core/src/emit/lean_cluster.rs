//! Unbounded Multi-Node Distributed `cluster N { ... }` Lean 4 (`v4.36+`) Proof Emitter.
//!
//! Pure, zero-I/O, zero-external-dependency (`BTreeMap`/`BTreeSet`/`VecDeque` only),
//! `#![forbid(unsafe_code)]`.
//!
//! Models **true unbounded** distributed cluster semantics directly verifiable by the official
//! Lean 4 kernel (zero Mathlib, zero `sorryAx`, zero `max_u64`/`max_in_flight`/`max_dup` caps):
//! - `N` nodes (`NodeId`), unbounded `Nat`/`String`/`opaque` node fields, `CheckpointFrame`,
//!   `crashed : Bool`, optional `reply_to : Option NodeId`, optional `part : NodeId → Bool`
//! - **Unbounded per-route message soup** (`sent_<target_flow> : NodeId → NodeId → Args → Prop`):
//!   messages are never consumed on delivery, soundly capturing unbounded drop, infinite
//!   duplication, arbitrary reordering, arbitrary network bipartitions/heals, and arbitrary
//!   crash-restarts (wiping volatile fields while preserving `durable` and `monotonic` fields).
//! - Automatically synthesizes factorized distributed inductive invariants from a fast pure
//!   $S_N$-symmetry-reduced monotonic-set hint BFS (untrusted; the official Lean 4 kernel
//!   independently checks every inductive obligation from scratch):
//!     1. `NodeInv (n : NodeId) (s : NodeState)` — unbounded node-symmetric state shapes
//!     2. `MsgInv_<flow>` — per-route sender invariants & payload constraints
//!     3. `SenderUnique_<flow>` — automatic per-sender target uniqueness (e.g. Raft one-vote-per-term)
//!     4. `PendingExcl_<flow>_<cp>` — inductive checkpoint-to-wire exclusion invariant
//!     5. `BackingInv_<k>` — peer-message backing invariants (for `at_most_one` & `quorum_support`)
//! - Machine-checked zero-`sorry` theorems:
//!     * `init_ind : IndInv initialCluster`
//!     * `ind_implies_safety : ∀ c, IndInv c → SafetyInv c`
//!     * `step_preserves_ind : ∀ c c', IndInv c → Step c c' → IndInv c'`
//!     * `unbounded_cluster_safety : ∀ c, Reachable c → SafetyInv c`
//!     * `unbounded_calm_monotonic_<f>` (for monotonic `u64` fields across all nodes & faults)

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write;

use crate::ast::{
    ClusterDecl, ClusterInvariantDecl, ClusterInvariantKind, ClusterRouteDecl, EffectKind, Expr,
    RouteDelivery, TypeExpr,
};
use crate::checker::{
    CheckConfig, MachineState, Value, build_initial_state, canonical_frames, eval_expr,
    exceeds_u64_bound, exec_actions, invoke_flow_with_args, next_transitions,
    run_effect_apply_tracked,
};
use crate::distributed::{
    ClusterCheckConfig, ClusterState, NetMessage, check_cluster_invariants, generate_permutations,
    is_routed_receiver_call,
};
use crate::emit::lean::{
    LeanEnv, apply_effect_lean, collect_finite_collections, collect_relational_u64_pairs,
    collect_safety_relevant_u64_thresholds, cp_frame_binders, emit_balanced_or, emit_lean_map_struct,
    emit_lean_prop_expr, emit_lean_set_struct, emit_lean_val_expr, emit_val_abs_constraints,
    flatten_lean_actions, format_frame_ctor_expr, is_apply_idempotent, is_finite_type, lean_ident,
    lean_type, max_u64_const_in_module, render_finite_value_lit, render_next_frame,
    render_state_update,
};
use crate::ir::{IrAction, IrModule, to_pascal_case};

// ---------------------------------------------------------------------------
// Internal Data Structures
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct RoutedTarget {
    flow_name: String,
    field_name: String, // sent_<flow_name>
    param_types: Vec<TypeExpr>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct HintClusterState {
    nodes: Vec<MachineState>,
    crashed: Vec<bool>,
    reply_to: Vec<Option<usize>>,
    sent: BTreeSet<NetMessage>,
}

struct HintBfsResult {
    states: Vec<HintClusterState>,
    safe: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum AbsArgVal {
    Exact(String),
    GeNat(u64),
    Any,
}

#[derive(Debug, Clone)]
struct MinedMsgInv {
    route_idx: usize,
    is_empty: bool,
    /// Disjuncts: each is a conjunction of `abs_args` + sender field constraints (on `c.nodes src`).
    disjuncts: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PendingExclKind {
    ReplySameTarget,
    UnicastForbid,
}

#[derive(Debug, Clone)]
struct MinedPendingExcl {
    def_name: String,
    hyp_name: String,
    route_idx: usize,
    cp_label: String,
    kind: PendingExclKind,
    live_locals: Vec<(String, TypeExpr)>,
    parg_types: Vec<TypeExpr>,
}

#[derive(Debug, Clone)]
struct BackingRouteItem {
    route_idx: usize,
    abs_args: Vec<AbsArgVal>,
}

#[derive(Debug, Clone)]
struct MinedBackingInv {
    def_name: String,
    hyp_name: String,
    field_name: String,
    value_lit: String,
    value_raw: Value,
    items: Vec<BackingRouteItem>,
}

#[derive(Debug, Clone)]
enum IndConjunct {
    NodeInv,
    MsgInv {
        route_idx: usize,
        def_name: String,
        hyp_name: String,
    },
    SenderUnique {
        route_idx: usize,
        def_name: String,
        hyp_name: String,
    },
    PendingExcl {
        excl_idx: usize,
        def_name: String,
        hyp_name: String,
    },
    Backing {
        back_idx: usize,
        def_name: String,
        hyp_name: String,
    },
}

#[derive(Debug, Clone)]
enum StepKind {
    NetPartition,
    NetHeal,
    NodeCrash,
    NodeRestart,
    ClockDrift,
    LocalFlow { dst_frame: String },
    Deliver { route_idx: usize, dst_frame: String },
    LocalCheckpoint { dst_frame: String },
    RoutedCheckpointNoSend { dst_frame: String },
    RoutedCheckpointSend {
        route_idx: usize,
        cp_label: String,
        delivery: RouteDelivery,
        dst_frame: String,
        live_local_names: Vec<String>,
        parg_names: Vec<String>,
    },
}

#[derive(Debug, Clone)]
struct ClusterStepCtor {
    name: String,
    kind: StepKind,
    /// Actor node variable name (`__n` or `__dst`), if this step updates a node.
    actor_var: Option<String>,
    /// All explicit constructor binders `(name, lean_type)` (excluding `c : ClusterState`).
    binders: Vec<(String, String)>,
    /// Named premises `(hyp_name, prop_expr)`.
    premises: Vec<(String, String)>,
    /// Next cluster state expression.
    next_cluster_expr: String,
    /// Fields updated on `actor_var`'s `state` (field name -> Lean RHS expression).
    /// Used for fast structural preservation of `BackingInv` and `unbounded_calm_monotonic`.
    updated_fields: BTreeMap<String, String>,
    /// If true, this constructor resets all non-durable fields to `initialState` (`node_crash`).
    resets_volatile: bool,
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

/// Emit a complete standalone Lean 4 unbounded distributed cluster proof for `ilvm cluster-check`.
pub fn emit_lean_cluster(ir: &IrModule, cfg: &ClusterCheckConfig) -> String {
    emit_lean_cluster_inner(ir, cfg, false, false)
}

/// Emit a complete standalone Lean 4 **parameterized `∀ N : Nat`** distributed cluster proof
/// over symbolic `Fin N` nodes (`ClusterState (N : Nat)`).
pub(crate) fn emit_lean_cluster_param_general(
    ir: &IrModule,
    cfg: &ClusterCheckConfig,
    force_unbounded_n: bool,
) -> String {
    emit_lean_cluster_inner(ir, cfg, true, force_unbounded_n)
}

fn emit_lean_cluster_inner(
    ir: &IrModule,
    cfg: &ClusterCheckConfig,
    param_mode: bool,
    force_unbounded_n: bool,
) -> String {
    let default_cluster = ClusterDecl {
        node_count: cfg.node_count_override.unwrap_or(2).max(2),
        routes: Vec::new(),
        durable_fields: Vec::new(),
        invariants: Vec::new(),
        liveness: Vec::new(),
        span: crate::ast::Span { line: 1, col: 1 },
    };
    let cluster = ir.cluster.as_ref().unwrap_or(&default_cluster);
    let node_count = cfg.node_count_override.unwrap_or(cluster.node_count).max(2);

    let durable_set: BTreeSet<String> = cluster
        .durable_fields
        .iter()
        .cloned()
        .chain(
            ir.fields
                .iter()
                .filter(|f| f.monotonic)
                .map(|f| f.name.clone()),
        )
        .collect();

    let route_by_effect: BTreeMap<&str, &ClusterRouteDecl> = cluster
        .routes
        .iter()
        .map(|r| (r.effect.as_str(), r))
        .collect();
    let routed_receiver_flows: BTreeSet<&str> = cluster
        .routes
        .iter()
        .map(|r| r.target_flow.as_str())
        .collect();

    // Unique sorted routed target flows
    let mut routed_targets: Vec<RoutedTarget> = Vec::new();
    let mut route_idx_by_flow: BTreeMap<String, usize> = BTreeMap::new();
    for rf_name in &routed_receiver_flows {
        if let Some(rf) = ir.flows.iter().find(|f| f.name == *rf_name) {
            let idx = routed_targets.len();
            route_idx_by_flow.insert(rf.name.clone(), idx);
            routed_targets.push(RoutedTarget {
                flow_name: rf.name.clone(),
                field_name: format!("sent_{}", lean_ident(&rf.name)),
                param_types: rf.params.iter().map(|p| p.ty.clone()).collect(),
            });
        }
    }

    let has_reply = cluster
        .routes
        .iter()
        .any(|r| r.delivery == RouteDelivery::Reply);
    let has_crash = cfg.faults.crash_restart;
    let has_partition = cfg.faults.partition;

    let all_cps = ir.all_checkpoints();
    let has_quorum = all_cps.iter().any(|(_, cp)| cp.quorum.is_some());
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

    // 1. Run pure S_N-symmetry-reduced monotonic-set hint BFS
    let hint_max_u64 = max_cluster_u64_const(ir, cluster)
        .saturating_add(1)
        .clamp(2, 6);
    let hint_res = run_monotonic_hint_bfs(
        ir,
        cluster,
        node_count,
        &durable_set,
        &route_by_effect,
        &routed_receiver_flows,
        cfg,
        hint_max_u64,
    );

    let rel_pairs = collect_cluster_relational_u64_pairs(ir, cluster);
    let mut rel_fields: BTreeSet<String> = BTreeSet::new();
    for (a, b) in &rel_pairs {
        rel_fields.insert(a.clone());
        rel_fields.insert(b.clone());
    }
    let u64_thresh = collect_cluster_u64_thresholds(ir, cluster, &rel_fields);
    let arg_thresh = max_cluster_u64_const(ir, cluster).min(hint_max_u64.saturating_sub(1));

    // 2. Mine factorized distributed inductive invariants from hints
    let node_shapes_by_frame = mine_node_shapes_by_frame(
        ir,
        &hint_res.states,
        &cp_arg_types,
        &u64_thresh,
        &rel_pairs,
        has_crash,
        has_reply,
    );

    let mined_msgs: Vec<MinedMsgInv> = if hint_res.safe {
        routed_targets
            .iter()
            .enumerate()
            .map(|(ridx, rt)| {
                mine_msg_inv(
                    ir,
                    &hint_res.states,
                    ridx,
                    rt,
                    &u64_thresh,
                    &rel_pairs,
                    arg_thresh,
                )
            })
            .collect()
    } else {
        Vec::new()
    };

    let mut sender_unique_routes: BTreeSet<usize> = if hint_res.safe && node_count >= 3 {
        mine_sender_unique_routes(&hint_res.states, &routed_targets, &cluster.routes)
    } else {
        BTreeSet::new()
    };

    let mined_pending_excls: Vec<MinedPendingExcl> = if hint_res.safe {
        mine_pending_excls(
            ir,
            &hint_res.states,
            &route_by_effect,
            &route_idx_by_flow,
            &sender_unique_routes,
            &cp_arg_types,
        )
    } else {
        Vec::new()
    };
    // Only keep SenderUnique for routes that have a backing PendingExcl for every sending checkpoint
    let pe_routes: BTreeSet<usize> = mined_pending_excls.iter().map(|pe| pe.route_idx).collect();
    sender_unique_routes.retain(|ridx| pe_routes.contains(ridx));

    let mined_backings: Vec<MinedBackingInv> = if hint_res.safe {
        mine_node_msg_backings(
            ir,
            &hint_res.states,
            &routed_targets,
            &route_idx_by_flow,
            &routed_receiver_flows,
            arg_thresh,
        )
    } else {
        Vec::new()
    };

    // Build ordered list of inductive conjuncts
    let mut conjuncts: Vec<IndConjunct> = vec![IndConjunct::NodeInv];
    for mi in &mined_msgs {
        let rt = &routed_targets[mi.route_idx];
        conjuncts.push(IndConjunct::MsgInv {
            route_idx: mi.route_idx,
            def_name: format!("MsgInv_{}", lean_ident(&rt.flow_name)),
            hyp_name: format!("hMsg_{}", lean_ident(&rt.flow_name)),
        });
    }
    for &ridx in &sender_unique_routes {
        let rt = &routed_targets[ridx];
        conjuncts.push(IndConjunct::SenderUnique {
            route_idx: ridx,
            def_name: format!("SenderUnique_{}", lean_ident(&rt.flow_name)),
            hyp_name: format!("hUniq_{}", lean_ident(&rt.flow_name)),
        });
    }
    for (ei, pe) in mined_pending_excls.iter().enumerate() {
        conjuncts.push(IndConjunct::PendingExcl {
            excl_idx: ei,
            def_name: pe.def_name.clone(),
            hyp_name: pe.hyp_name.clone(),
        });
    }
    for (bi, bk) in mined_backings.iter().enumerate() {
        conjuncts.push(IndConjunct::Backing {
            back_idx: bi,
            def_name: bk.def_name.clone(),
            hyp_name: bk.hyp_name.clone(),
        });
    }

    // 3. Emit Lean 4 file
    let mut out = String::new();
    let ns = if param_mode {
        format!("{}ClusterParamV{}", to_pascal_case(&ir.name), ir.version)
    } else {
        format!("{}ClusterV{}", to_pascal_case(&ir.name), ir.version)
    };
    let state_ty = &ir.state_name;
    let nid_ty = if param_mode { "Fin N" } else { "NodeId" };
    let nstate_ty = if param_mode && has_reply {
        "NodeState N"
    } else {
        "NodeState"
    };
    let cstate_ty = if param_mode {
        "ClusterState N"
    } else {
        "ClusterState"
    };
    let init_node_expr = if param_mode && has_reply {
        "initialNodeState N"
    } else {
        "initialNodeState"
    };
    let init_cluster_expr = if param_mode {
        "initialCluster N"
    } else {
        "initialCluster"
    };

    // Determine exact symbolic node-count bound needed for `ind_implies_safety` in `param_mode`.
    // Protocols using only `AllNodes`, `LocalInv`, `QuorumSupport(min<=2)`, non-pigeonhole
    // `Agreement`, and `CALM` require ZERO upper bound (`None` -> unrestricted `∀ N : Nat`)!
    let param_n_bound: Option<usize> = if !param_mode || force_unbounded_n {
        None
    } else {
        let mut needed: Option<usize> = None;
        for cinv in &cluster.invariants {
            match &cinv.kind {
                ClusterInvariantKind::AtMostOne { pred } => {
                    if let Some(bk) =
                        find_backing_implied_by_pred(ir, pred, &mined_backings, &hint_res.states)
                        && bk.items.len() == 1
                    {
                        let ridx = bk.items[0].route_idx;
                        if node_count == 2 {
                            needed = Some(needed.map_or(2, |x| x.min(2)));
                        } else if node_count == 3 && sender_unique_routes.contains(&ridx) {
                            needed = Some(needed.map_or(3, |x| x.min(3)));
                        }
                    }
                }
                ClusterInvariantKind::Agreement { guard, .. } => {
                    if node_count == 2
                        && let Some(bk) =
                            find_backing_implied_by_pred(ir, guard, &mined_backings, &hint_res.states)
                        && bk.items.len() == 1
                    {
                        needed = Some(needed.map_or(2, |x| x.min(2)));
                    }
                }
                _ => {}
            }
        }
        needed
    };

    if param_mode {
        let _ = writeln!(
            out,
            "-- @generated by ILVM (Intent-Level Virtual Machine) — parameterized ∀ N cluster `{}` v{}",
            ir.name, ir.version
        );
        let _ = writeln!(
            out,
            "-- Parameterized Lean 4 distributed formal model (symbolic Fin N nodes + unbounded Nat + unbounded message soup)"
        );
    } else {
        let _ = writeln!(
            out,
            "-- @generated by ILVM (Intent-Level Virtual Machine) — distributed cluster `{}` v{} ({} nodes)",
            ir.name, ir.version, node_count
        );
        let _ = writeln!(
            out,
            "-- Unbounded Lean 4 distributed formal model (unbounded Nat + unbounded monotonic per-route message soup)"
        );
    }
    let _ = writeln!(
        out,
        "-- Faults: unbounded drop/duplicate/reorder, partition={}, crash_restart={}",
        has_partition, has_crash
    );
    let _ = writeln!(out, "set_option maxHeartbeats 1200000");
    let _ = writeln!(out, "set_option maxRecDepth 4000");
    let _ = writeln!(out, "set_option linter.unusedVariables false");
    let _ = writeln!(out, "set_option linter.unusedSimpArgs false");
    let _ = writeln!(out, "namespace {ns}");
    let _ = writeln!(out);

    // 3.1 NodeId & pure pigeonhole lemmas
    if param_mode {
        let _ = writeln!(
            out,
            "private theorem pigeonhole_le2 {{N : Nat}} (hN : N ≤ 2) (n1 n2 p1 : Fin N)\n\
             \x20   (h12 : n1 ≠ n2) (hp1a : p1 ≠ n1) (hp1b : p1 ≠ n2) : False := by\n\
             \x20 have h1 : n1.val ≠ n2.val := fun h => h12 (Fin.ext h)\n\
             \x20 have h2 : p1.val ≠ n1.val := fun h => hp1a (Fin.ext h)\n\
             \x20 have h3 : p1.val ≠ n2.val := fun h => hp1b (Fin.ext h)\n\
             \x20 have := n1.isLt; have := n2.isLt; have := p1.isLt\n\
             \x20 omega\n\n\
             private theorem node_le2_other {{N : Nat}} (hN : N ≤ 2) (n1 n2 p : Fin N)\n\
             \x20   (h12 : n1 ≠ n2) (hp : p ≠ n1) : p = n2 := by\n\
             \x20 apply Fin.ext\n\
             \x20 have h1 : n1.val ≠ n2.val := fun h => h12 (Fin.ext h)\n\
             \x20 have h2 : p.val ≠ n1.val := fun h => hp (Fin.ext h)\n\
             \x20 have := n1.isLt; have := n2.isLt; have := p.isLt\n\
             \x20 omega\n\n\
             private theorem pigeonhole_le3 {{N : Nat}} (hN : N ≤ 3) (n1 n2 p1 p2 : Fin N)\n\
             \x20   (h12 : n1 ≠ n2) (hp1a : p1 ≠ n1) (hp1b : p1 ≠ n2)\n\
             \x20   (hp2a : p2 ≠ n1) (hp2b : p2 ≠ n2) : p1 = p2 := by\n\
             \x20 apply Fin.ext\n\
             \x20 have h1 : n1.val ≠ n2.val := fun h => h12 (Fin.ext h)\n\
             \x20 have h2 : p1.val ≠ n1.val := fun h => hp1a (Fin.ext h)\n\
             \x20 have h3 : p1.val ≠ n2.val := fun h => hp1b (Fin.ext h)\n\
             \x20 have h4 : p2.val ≠ n1.val := fun h => hp2a (Fin.ext h)\n\
             \x20 have h5 : p2.val ≠ n2.val := fun h => hp2b (Fin.ext h)\n\
             \x20 have := n1.isLt; have := n2.isLt; have := p1.isLt; have := p2.isLt\n\
             \x20 omega\n"
        );
    } else {
        let _ = writeln!(out, "inductive NodeId where");
        for ni in 0..node_count {
            let _ = writeln!(out, "  | N{ni}");
        }
        let _ = writeln!(out, "  deriving DecidableEq, Repr");
        let _ = writeln!(out);

        if node_count == 2 {
            let _ = writeln!(
                out,
                "private theorem pigeonhole2 (n1 n2 p1 : NodeId)\n\
                 \x20   (h12 : n1 ≠ n2) (hp1a : p1 ≠ n1) (hp1b : p1 ≠ n2) : False := by\n\
                 \x20 cases n1 <;> cases n2 <;> cases p1 <;> simp_all\n\n\
                 private theorem node2_other (n1 n2 p : NodeId)\n\
                 \x20   (h12 : n1 ≠ n2) (hp : p ≠ n1) : p = n2 := by\n\
                 \x20 cases n1 <;> cases n2 <;> cases p <;> simp_all\n"
            );
        } else if node_count == 3 {
            let _ = writeln!(
                out,
                "private theorem pigeonhole3 (n1 n2 p1 p2 : NodeId)\n\
                 \x20   (h12 : n1 ≠ n2) (hp1a : p1 ≠ n1) (hp1b : p1 ≠ n2)\n\
                 \x20   (hp2a : p2 ≠ n1) (hp2b : p2 ≠ n2) : p1 = p2 := by\n\
                 \x20 cases n1 <;> cases n2 <;> cases p1 <;> cases p2 <;> simp_all\n"
            );
        }
    }

    // 3.2 Opaques, Enums, Structs, Finite Collections, Pure Helper Functions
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
        emit_lean_set_struct(&mut out, ename, &ir.enums[ename]);
    }
    for (k_enum, v_ty) in &map_types {
        emit_lean_map_struct(&mut out, k_enum, &ir.enums[k_enum], v_ty, ir);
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

    // 3.3 Node state struct & initialState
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

    // 3.4 CheckpointFrame, NodeState, ClusterState, updateNode, initialCluster
    if has_quorum {
        let _ = writeln!(out, "inductive QStatus where");
        let _ = writeln!(out, "  | Pending");
        let _ = writeln!(out, "  | Ok");
        let _ = writeln!(out, "  | Rejected");
        let _ = writeln!(out, "  | Ambiguous");
        let _ = writeln!(out, "  deriving DecidableEq, Repr");
        let _ = writeln!(out);
    }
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

    if param_mode && has_reply {
        let _ = writeln!(out, "structure NodeState (N : Nat) where");
    } else {
        let _ = writeln!(out, "structure NodeState where");
    }
    let _ = writeln!(out, "  state : {state_ty}");
    let _ = writeln!(out, "  frame : CheckpointFrame");
    if has_crash {
        let _ = writeln!(out, "  crashed : Bool");
    }
    if has_reply {
        let _ = writeln!(out, "  reply_to : Option ({nid_ty})");
    }
    let _ = writeln!(out, "  deriving DecidableEq, Repr");
    let _ = writeln!(out);

    if param_mode && has_reply {
        let _ = writeln!(out, "@[simp] def initialNodeState (N : Nat) : NodeState N := {{");
    } else {
        let _ = writeln!(out, "@[simp] def initialNodeState : NodeState := {{");
    }
    let _ = writeln!(out, "  state := initialState");
    let _ = writeln!(out, "  frame := CheckpointFrame.Idle");
    if has_crash {
        let _ = writeln!(out, "  crashed := false");
    }
    if has_reply {
        let _ = writeln!(out, "  reply_to := none");
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    if param_mode {
        let _ = writeln!(out, "structure ClusterState (N : Nat) where");
    } else {
        let _ = writeln!(out, "structure ClusterState where");
    }
    let _ = writeln!(out, "  nodes : {nid_ty} → {nstate_ty}");
    if has_partition {
        let _ = writeln!(out, "  part : {nid_ty} → Bool");
    }
    for rt in &routed_targets {
        let mut ty = format!("{nid_ty} → {nid_ty} → ");
        for pt in &rt.param_types {
            let _ = write!(ty, "{} → ", lean_type(pt, ir));
        }
        ty.push_str("Prop");
        let _ = writeln!(out, "  {} : {ty}", rt.field_name);
    }
    let _ = writeln!(out);

    let impl_n = if param_mode { " {N : Nat}" } else { "" };
    let _ = writeln!(
        out,
        "def updateNode{impl_n} (nodes : {nid_ty} → {nstate_ty}) (n : {nid_ty}) (s : {nstate_ty}) : {nid_ty} → {nstate_ty} :=\n\
         \x20 fun k => if k = n then s else nodes k\n\n\
         @[simp] theorem updateNode_same{impl_n} (nodes : {nid_ty} → {nstate_ty}) (n : {nid_ty}) (s : {nstate_ty}) :\n\
         \x20   updateNode nodes n s n = s := by simp [updateNode]\n\n\
         @[simp] theorem updateNode_other{impl_n} (nodes : {nid_ty} → {nstate_ty}) (n k : {nid_ty}) (s : {nstate_ty})\n\
         \x20   (h : k ≠ n) : updateNode nodes n s k = nodes k := by simp [updateNode, h]\n"
    );

    if param_mode {
        let _ = writeln!(out, "@[simp] def initialCluster (N : Nat) : ClusterState N := {{");
    } else {
        let _ = writeln!(out, "@[simp] def initialCluster : ClusterState := {{");
    }
    let _ = writeln!(out, "  nodes := fun _ => {init_node_expr}");
    if has_partition {
        let _ = writeln!(out, "  part := fun _ => false");
    }
    for rt in &routed_targets {
        let mut blanks = String::from("_ _");
        for _ in &rt.param_types {
            blanks.push_str(" _");
        }
        let _ = writeln!(out, "  {} := fun {blanks} => False", rt.field_name);
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    // 3.5 SafetyInv (all node-local invariants + all cluster invariants)
    let mut safety_conjs: Vec<String> = Vec::new();
    for inv in &ir.invariants {
        let env_s = LeanEnv::for_state(ir, "__s");
        let prop_e = emit_lean_prop_expr(&inv.expr, ir, &env_s);
        let _ = writeln!(
            out,
            "/-- Local invariant {}: {} -/\ndef LocalInv_{} (__s : {state_ty}) : Prop :=\n  {prop_e}\n",
            inv.id, inv.description, inv.id
        );
        if has_crash {
            safety_conjs.push(format!(
                "(∀ n : {nid_ty}, (c.nodes n).crashed = false → LocalInv_{} (c.nodes n).state)",
                inv.id
            ));
        } else {
            safety_conjs.push(format!(
                "(∀ n : {nid_ty}, LocalInv_{} (c.nodes n).state)",
                inv.id
            ));
        }
    }
    for cinv in &cluster.invariants {
        let def_body = emit_cluster_invariant_prop(ir, cinv, node_count, has_crash, param_mode);
        let _ = writeln!(
            out,
            "/-- Cluster invariant {}: {} -/\ndef ClusterInv_{}{impl_n} (c : {cstate_ty}) : Prop :=\n  {def_body}\n",
            cinv.id, cinv.description, cinv.id
        );
        safety_conjs.push(format!("ClusterInv_{} c", cinv.id));
    }
    let safety_body = if safety_conjs.is_empty() {
        "True".to_string()
    } else {
        safety_conjs.join("\n  ∧ ")
    };
    let _ = writeln!(
        out,
        "def SafetyInv{impl_n} (c : {cstate_ty}) : Prop :=\n  {safety_body}\n"
    );

    // 3.6 Build and emit unbounded `inductive Step : ClusterState → ClusterState → Prop`
    let step_ctors = build_cluster_step_ctors(
        ir,
        &durable_set,
        &route_by_effect,
        &routed_receiver_flows,
        &routed_targets,
        &route_idx_by_flow,
        &cp_arg_types,
        has_crash,
        has_partition,
        has_reply,
    );

    let _ = writeln!(
        out,
        "/-- Unbounded multi-node distributed transition relation (all adversarial network & crash faults). -/"
    );
    let _ = writeln!(
        out,
        "inductive Step{impl_n} : {cstate_ty} → {cstate_ty} → Prop where"
    );
    for sc in &step_ctors {
        let mut sig = format!("(c : {cstate_ty})");
        for (bname, bty) in &sc.binders {
            let mapped_bty = if param_mode && bty == "NodeId" {
                "Fin N"
            } else {
                bty.as_str()
            };
            let _ = write!(sig, " ({bname} : {mapped_bty})");
        }
        for (hname, hprop) in &sc.premises {
            let _ = write!(sig, "\n      ({hname} : {hprop})");
        }
        let _ = writeln!(
            out,
            "  | {} {sig} :\n      Step c {}",
            sc.name, sc.next_cluster_expr
        );
    }
    let _ = writeln!(out);

    let _ = writeln!(out, "inductive Reachable{impl_n} : {cstate_ty} → Prop where");
    let _ = writeln!(out, "  | init : Reachable ({init_cluster_expr})");
    let _ = writeln!(
        out,
        "  | step {{c c' : {cstate_ty}}} : Reachable c → Step c c' → Reachable c'\n"
    );

    // 3.7 Emit Factorized Inductive Invariant `IndInv` (frame-indexed NodeInv — zero `∃`!)
    let has_cps = !all_cps.is_empty();
    let idle_body = node_shapes_by_frame
        .get("Idle")
        .filter(|v| !v.is_empty())
        .map(|v| emit_balanced_or(v))
        .unwrap_or_else(|| "False".to_string());
    if !has_cps {
        let _ = writeln!(
            out,
            "def NodeInv{impl_n} (__n : {nid_ty}) (__ns : {nstate_ty}) : Prop :=\n  {idle_body}\n"
        );
    } else {
        let _ = writeln!(
            out,
            "def NodeInv{impl_n} (__n : {nid_ty}) (__ns : {nstate_ty}) : Prop :="
        );
        let _ = writeln!(out, "  match __ns.frame with");
        let _ = writeln!(out, "  | CheckpointFrame.Idle => {idle_body}");
        for (_, cp) in &all_cps {
            let mut pat_args = Vec::new();
            for li in 0..cp.live_locals.len() {
                pat_args.push(format!("__nl_{li}"));
            }
            if let Some(qspec) = &cp.quorum {
                for bi in 0..qspec.branches.len() {
                    pat_args.push(format!("__nq_{bi}"));
                }
            } else if let Some(atys) = cp_arg_types.get(&cp.label) {
                for ai in 0..atys.len() {
                    pat_args.push(format!("__np_{ai}"));
                }
            }
            let fpat = format_frame_ctor_expr(ir.version, &cp.label, &pat_args);
            let body = node_shapes_by_frame
                .get(&cp.label)
                .filter(|v| !v.is_empty())
                .map(|v| emit_balanced_or(v))
                .unwrap_or_else(|| "False".to_string());
            let _ = writeln!(out, "  | {fpat} => {body}");
        }
        let _ = writeln!(out);
    }

    for mi in &mined_msgs {
        let rt = &routed_targets[mi.route_idx];
        let def_name = format!("MsgInv_{}", lean_ident(&rt.flow_name));
        let mut binders = format!("(__src __dst : {nid_ty})");
        let mut call_args = String::from("__src __dst");
        for (ai, pt) in rt.param_types.iter().enumerate() {
            let _ = write!(binders, " (__a_{ai} : {})", lean_type(pt, ir));
            let _ = write!(call_args, " __a_{ai}");
        }
        if mi.is_empty {
            let _ = writeln!(
                out,
                "def {def_name}{impl_n} (c : {cstate_ty}) : Prop :=\n  ∀ {binders}, ¬ c.{} {call_args}\n",
                rt.field_name
            );
        } else {
            let body = emit_balanced_or(&mi.disjuncts);
            let _ = writeln!(
                out,
                "def {def_name}{impl_n} (c : {cstate_ty}) : Prop :=\n  ∀ {binders}, c.{} {call_args} → __src ≠ __dst ∧ ({body})\n",
                rt.field_name
            );
        }
    }

    for &ridx in &sender_unique_routes {
        let rt = &routed_targets[ridx];
        let def_name = format!("SenderUnique_{}", lean_ident(&rt.flow_name));
        let mut binders = format!("(__src __dst1 __dst2 : {nid_ty})");
        let mut args_tail = String::new();
        for (ai, pt) in rt.param_types.iter().enumerate() {
            let _ = write!(binders, " (__a_{ai} : {})", lean_type(pt, ir));
            let _ = write!(args_tail, " __a_{ai}");
        }
        let _ = writeln!(
            out,
            "def {def_name}{impl_n} (c : {cstate_ty}) : Prop :=\n  ∀ {binders}, c.{} __src __dst1{args_tail} → c.{} __src __dst2{args_tail} → __dst1 = __dst2\n",
            rt.field_name, rt.field_name
        );
    }

    for pe in &mined_pending_excls {
        let rt = &routed_targets[pe.route_idx];
        let mut fargs = Vec::new();
        let mut extra_binders = String::new();
        for (li, (_, lty)) in pe.live_locals.iter().enumerate() {
            let vn = format!("__pl_{li}");
            let _ = write!(extra_binders, " ({vn} : {})", lean_type(lty, ir));
            fargs.push(vn);
        }
        let mut parg_call = String::new();
        for (ai, aty) in pe.parg_types.iter().enumerate() {
            let vn = format!("__pa_{ai}");
            let _ = write!(extra_binders, " ({vn} : {})", lean_type(aty, ir));
            fargs.push(vn.clone());
            let _ = write!(parg_call, " {vn}");
        }
        let fctor = format_frame_ctor_expr(ir.version, &pe.cp_label, &fargs);
        match pe.kind {
            PendingExclKind::ReplySameTarget => {
                let _ = writeln!(
                    out,
                    "def {}{impl_n} (c : {cstate_ty}) : Prop :=\n  ∀ (__src __dst1 __dst2 : {nid_ty}){extra_binders},\n    (c.nodes __src).frame = {fctor} →\n    (c.nodes __src).reply_to = some __dst1 →\n    c.{} __src __dst2{parg_call} → __dst1 = __dst2\n",
                    pe.def_name, rt.field_name
                );
            }
            PendingExclKind::UnicastForbid => {
                let _ = writeln!(
                    out,
                    "def {}{impl_n} (c : {cstate_ty}) : Prop :=\n  ∀ (__src __dst2 : {nid_ty}){extra_binders},\n    (c.nodes __src).frame = {fctor} →\n    ¬ c.{} __src __dst2{parg_call}\n",
                    pe.def_name, rt.field_name
                );
            }
        }
    }

    for bk in &mined_backings {
        let fid = lean_ident(&bk.field_name);
        let msg_disj = emit_backing_msg_disj(ir, &routed_targets, &bk.items, "c", "__p", "__n");
        let _ = writeln!(
            out,
            "def {}{impl_n} (c : {cstate_ty}) : Prop :=\n  ∀ (__n : {nid_ty}), (c.nodes __n).state.{fid} = {} → ∃ __p : {nid_ty}, __p ≠ __n ∧ ({msg_disj})\n",
            bk.def_name, bk.value_lit
        );
    }

    let ind_terms: Vec<String> = conjuncts
        .iter()
        .map(|cj| match cj {
            IndConjunct::NodeInv => format!("(∀ __n : {nid_ty}, NodeInv __n (c.nodes __n))"),
            IndConjunct::MsgInv { def_name, .. }
            | IndConjunct::SenderUnique { def_name, .. }
            | IndConjunct::PendingExcl { def_name, .. }
            | IndConjunct::Backing { def_name, .. } => format!("{def_name} c"),
        })
        .collect();
    let _ = writeln!(
        out,
        "def IndInv{impl_n} (c : {cstate_ty}) : Prop :=\n  {}\n",
        ind_terms.join("\n  ∧ ")
    );

    // 3.8 Theorem: init_ind
    emit_init_ind_proof(
        &mut out,
        param_mode,
        &conjuncts,
        &mined_msgs,
        &routed_targets,
        &mined_pending_excls,
    );

    // 3.9 Theorem: ind_implies_safety
    emit_ind_implies_safety_proof(
        &mut out,
        ir,
        cluster,
        node_count,
        param_mode,
        param_n_bound,
        force_unbounded_n,
        has_crash,
        has_cps,
        &conjuncts,
        &routed_targets,
        &sender_unique_routes,
        &mined_backings,
        &hint_res.states,
    );

    // 3.10 Theorem: step_preserves_ind
    emit_step_preserves_ind_proof(
        &mut out,
        param_mode,
        &durable_set,
        has_cps,
        &step_ctors,
        &conjuncts,
        &routed_targets,
        &mined_msgs,
        &mined_pending_excls,
        &mined_backings,
    );

    // 3.11 Theorems: reachable_ind & unbounded_cluster_safety
    if param_mode {
        let _ = writeln!(
            out,
            "theorem reachable_ind {{N : Nat}} : ∀ c : ClusterState N, Reachable c → IndInv c := by\n\
             \x20 intro c h\n\
             \x20 induction h with\n\
             \x20 | init => exact init_ind N\n\
             \x20 | step _ hstep ih => exact step_preserves_ind _ _ ih hstep\n"
        );
        if let Some(k) = param_n_bound {
            let _ = writeln!(
                out,
                "theorem unbounded_param_cluster_safety : ∀ (N : Nat), N ≤ {k} → ∀ c : ClusterState N, Reachable c → SafetyInv c := by\n\
                 \x20 intro N hN c h\n\
                 \x20 exact ind_implies_safety hN c (reachable_ind c h)\n"
            );
        } else {
            let _ = writeln!(
                out,
                "theorem unbounded_param_cluster_safety : ∀ (N : Nat) (c : ClusterState N), Reachable c → SafetyInv c := by\n\
                 \x20 intro N c h\n\
                 \x20 exact ind_implies_safety c (reachable_ind c h)\n"
            );
        }
    } else {
        let _ = writeln!(
            out,
            "theorem reachable_ind : ∀ c, Reachable c → IndInv c := by\n\
             \x20 intro c h\n\
             \x20 induction h with\n\
             \x20 | init => exact init_ind\n\
             \x20 | step _ hstep ih => exact step_preserves_ind _ _ ih hstep\n"
        );
        let _ = writeln!(
            out,
            "theorem unbounded_cluster_safety : ∀ c, Reachable c → SafetyInv c := by\n\
             \x20 intro c h\n\
             \x20 exact ind_implies_safety c (reachable_ind c h)\n"
        );
    }

    // 3.12 Theorems: unbounded_calm_monotonic_<f> for monotonic U64 fields
    if hint_res.safe {
        emit_cluster_monotonic_theorems(
            &mut out,
            ir,
            param_mode,
            has_cps,
            &step_ctors,
            &conjuncts,
            &routed_targets,
        );
    }

    let _ = writeln!(out, "end {ns}");
    out
}

// ---------------------------------------------------------------------------
// Monotonic-Set Hint BFS ($S_N$ Symmetry-Reduced)
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn run_monotonic_hint_bfs(
    ir: &IrModule,
    cluster: &ClusterDecl,
    node_count: usize,
    durable_set: &BTreeSet<String>,
    route_by_effect: &BTreeMap<&str, &ClusterRouteDecl>,
    routed_receiver_flows: &BTreeSet<&str>,
    cfg: &ClusterCheckConfig,
    hint_max_u64: u64,
) -> HintBfsResult {
    let Ok(node_init) = build_initial_state(ir) else {
        return HintBfsResult {
            states: Vec::new(),
            safe: false,
        };
    };
    let raw_init = HintClusterState {
        nodes: vec![node_init.clone(); node_count],
        crashed: vec![false; node_count],
        reply_to: vec![None; node_count],
        sent: BTreeSet::new(),
    };
    let perms = if node_count <= 6 {
        generate_permutations(node_count)
    } else {
        Vec::new()
    };
    let init = canonicalize_hint_state(&raw_init, &perms);

    if !is_hint_state_safe(ir, &cluster.invariants, &init) {
        return HintBfsResult {
            states: vec![init],
            safe: false,
        };
    }

    let node_cfg = CheckConfig {
        max_states: 2_000,
        max_u64_bound: hint_max_u64,
        max_concurrent_frames: 1,
        ..CheckConfig::default()
    };
    const MAX_HINT_STATES: usize = 4_000;

    let mut visited: BTreeSet<HintClusterState> = BTreeSet::new();
    let mut states: Vec<HintClusterState> = Vec::new();
    let mut queue: VecDeque<HintClusterState> = VecDeque::new();
    visited.insert(init.clone());
    states.push(init.clone());
    queue.push_back(init);

    while let Some(st) = queue.pop_front() {
        if states.len() >= MAX_HINT_STATES {
            break;
        }
        let mut nexts: Vec<HintClusterState> = Vec::new();

        // 1. Per-node transitions
        for ni in 0..node_count {
            if st.crashed[ni] {
                let mut nxt = st.clone();
                nxt.crashed[ni] = false;
                nexts.push(nxt);
                continue;
            }
            let node = &st.nodes[ni];
            if let Some(frame) = node.primary_frame()
                && frame.quorum_branches.is_empty()
                && let Some(route) = route_by_effect.get(frame.pending_effect.as_str())
                && let Some((_, cp)) = ir.find_checkpoint(&frame.checkpoint)
                && let Some(eff) = ir.effects.get(&frame.pending_effect)
            {
                let peer_targets: Vec<Vec<usize>> = match route.delivery {
                    RouteDelivery::Broadcast => {
                        vec![(0..node_count).filter(|&j| j != ni).collect()]
                    }
                    RouteDelivery::Unicast => {
                        (0..node_count).filter(|&j| j != ni).map(|j| vec![j]).collect()
                    }
                    RouteDelivery::Reply => match st.reply_to[ni] {
                        Some(target) if target != ni => vec![vec![target]],
                        _ => vec![Vec::new()],
                    },
                };
                // Ok
                for peers in &peer_targets {
                    let mut fields = node.fields.clone();
                    let mut locals = frame.locals.clone();
                    let mut idemp = node.applied_idempotent_ops.clone();
                    if run_effect_apply_tracked(ir, eff, &frame.pending_args, &mut fields, &mut idemp)
                        .is_ok()
                    {
                        if let Some((bname, _)) = &cp.bind {
                            locals.insert(bname.clone(), Value::Unit);
                        }
                        if let Ok(next_frame) =
                            exec_actions(ir, &frame.flow, &cp.on_ok, &mut fields, &mut locals)
                            && !exceeds_u64_bound(&fields, hint_max_u64)
                        {
                            let mut nxt = st.clone();
                            let still_parked = next_frame.is_some();
                            nxt.nodes[ni] = MachineState {
                                fields,
                                active_frames: canonical_frames(&[], next_frame),
                                applied_idempotent_ops: idemp,
                            };
                            if !still_parked {
                                nxt.reply_to[ni] = None;
                            }
                            for &to in peers {
                                nxt.sent.insert(NetMessage {
                                    from: ni,
                                    to,
                                    flow: route.target_flow.clone(),
                                    args: frame.pending_args.clone(),
                                });
                            }
                            nexts.push(nxt);
                        }
                    }
                }
                // Rejected & Ambiguous(applied=false)
                for acts in [&cp.on_rejected, &cp.on_ambiguous] {
                    let mut fields = node.fields.clone();
                    let mut locals = frame.locals.clone();
                    if let Ok(next_frame) =
                        exec_actions(ir, &frame.flow, acts, &mut fields, &mut locals)
                        && !exceeds_u64_bound(&fields, hint_max_u64)
                    {
                        let mut nxt = st.clone();
                        let still_parked = next_frame.is_some();
                        nxt.nodes[ni] = MachineState {
                            fields,
                            active_frames: canonical_frames(&[], next_frame),
                            applied_idempotent_ops: node.applied_idempotent_ops.clone(),
                        };
                        if !still_parked {
                            nxt.reply_to[ni] = None;
                        }
                        nexts.push(nxt);
                    }
                }
                // Ambiguous(applied=true)
                if eff.kind == EffectKind::Mutating {
                    for peers in &peer_targets {
                        let mut fields = node.fields.clone();
                        let mut locals = frame.locals.clone();
                        let mut idemp = node.applied_idempotent_ops.clone();
                        if run_effect_apply_tracked(
                            ir,
                            eff,
                            &frame.pending_args,
                            &mut fields,
                            &mut idemp,
                        )
                        .is_ok()
                            && let Ok(next_frame) = exec_actions(
                                ir,
                                &frame.flow,
                                &cp.on_ambiguous,
                                &mut fields,
                                &mut locals,
                            )
                            && !exceeds_u64_bound(&fields, hint_max_u64)
                        {
                            let mut nxt = st.clone();
                            let still_parked = next_frame.is_some();
                            nxt.nodes[ni] = MachineState {
                                fields,
                                active_frames: canonical_frames(&[], next_frame),
                                applied_idempotent_ops: idemp,
                            };
                            if !still_parked {
                                nxt.reply_to[ni] = None;
                            }
                            for &to in peers {
                                nxt.sent.insert(NetMessage {
                                    from: ni,
                                    to,
                                    flow: route.target_flow.clone(),
                                    args: frame.pending_args.clone(),
                                });
                            }
                            nexts.push(nxt);
                        }
                    }
                }
            } else if let Ok(local_steps) = next_transitions(ir, node, &node_cfg) {
                for (ev, _, next_node) in local_steps {
                    if is_routed_receiver_call(&ev, routed_receiver_flows) {
                        continue;
                    }
                    let mut nxt = st.clone();
                    let still_parked = !next_node.is_idle();
                    nxt.nodes[ni] = next_node;
                    if !still_parked {
                        nxt.reply_to[ni] = None;
                    }
                    nexts.push(nxt);
                }
            }

            // Crash
            if cfg.faults.crash_restart {
                let mut crashed_node = node_init.clone();
                for fname in durable_set {
                    if let Some(v) = node.fields.get(fname) {
                        crashed_node.fields.insert(fname.clone(), v.clone());
                    }
                }
                crashed_node.applied_idempotent_ops = node.applied_idempotent_ops.clone();
                let mut nxt = st.clone();
                nxt.nodes[ni] = crashed_node;
                nxt.crashed[ni] = true;
                nxt.reply_to[ni] = None;
                nexts.push(nxt);
            }
        }

        // 2. Monotonic network delivery (sent set never shrinks!)
        for msg in &st.sent {
            if !st.crashed[msg.to] && st.nodes[msg.to].is_idle() {
                if let Ok(Some(updated_node)) =
                    invoke_flow_with_args(ir, &st.nodes[msg.to], &msg.flow, &msg.args, hint_max_u64)
                {
                    let mut nxt = st.clone();
                    let parked = !updated_node.is_idle();
                    nxt.nodes[msg.to] = updated_node;
                    nxt.reply_to[msg.to] = if parked { Some(msg.from) } else { None };
                    nexts.push(nxt);
                }
            }
        }

        for raw_nxt in nexts {
            if !is_hint_state_safe(ir, &cluster.invariants, &raw_nxt) {
                return HintBfsResult {
                    states,
                    safe: false,
                };
            }
            let canon = canonicalize_hint_state(&raw_nxt, &perms);
            if visited.insert(canon.clone()) {
                states.push(canon.clone());
                queue.push_back(canon);
                if states.len() >= MAX_HINT_STATES {
                    break;
                }
            }
        }
    }

    HintBfsResult { states, safe: true }
}

fn is_hint_state_safe(
    ir: &IrModule,
    cluster_invs: &[ClusterInvariantDecl],
    st: &HintClusterState,
) -> bool {
    let cs = ClusterState {
        nodes: st.nodes.clone(),
        crashed: st.crashed.clone(),
        partition_group: vec![false; st.nodes.len()],
        reply_to: st.reply_to.clone(),
        in_flight: BTreeMap::new(),
    };
    matches!(check_cluster_invariants(ir, cluster_invs, &cs), Ok(None))
}

fn canonicalize_hint_state(st: &HintClusterState, perms: &[Vec<usize>]) -> HintClusterState {
    let n = st.nodes.len();
    if perms.is_empty() || n <= 1 {
        return st.clone();
    }
    let mut best: Option<HintClusterState> = None;
    for perm in perms {
        let mut inv = vec![0usize; n];
        for (old_i, &new_i) in perm.iter().enumerate() {
            inv[new_i] = old_i;
        }
        let nodes: Vec<MachineState> = (0..n).map(|ni| st.nodes[inv[ni]].clone()).collect();
        let crashed: Vec<bool> = (0..n).map(|ni| st.crashed[inv[ni]]).collect();
        let reply_to: Vec<Option<usize>> = (0..n)
            .map(|ni| st.reply_to[inv[ni]].map(|p| perm[p]))
            .collect();
        let mut sent = BTreeSet::new();
        for m in &st.sent {
            sent.insert(NetMessage {
                from: perm[m.from],
                to: perm[m.to],
                flow: m.flow.clone(),
                args: m.args.clone(),
            });
        }
        let cand = HintClusterState {
            nodes,
            crashed,
            reply_to,
            sent,
        };
        if best.as_ref().is_none_or(|b| cand < *b) {
            best = Some(cand);
        }
    }
    best.unwrap_or_else(|| st.clone())
}

// ---------------------------------------------------------------------------
// Cluster Threshold & Relational Pair Mining
// ---------------------------------------------------------------------------

fn max_cluster_u64_const(ir: &IrModule, cluster: &ClusterDecl) -> u64 {
    let mut m = max_u64_const_in_module(ir);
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
    for cinv in &cluster.invariants {
        match &cinv.kind {
            ClusterInvariantKind::AllNodes { pred } | ClusterInvariantKind::AtMostOne { pred } => {
                scan(pred);
            }
            ClusterInvariantKind::Agreement { guard, value } => {
                scan(guard);
                scan(value);
            }
            ClusterInvariantKind::QuorumSupport { guard, witness, .. } => {
                scan(guard);
                scan(witness);
            }
        }
    }
    m
}

fn collect_cluster_u64_thresholds(
    ir: &IrModule,
    cluster: &ClusterDecl,
    rel_fields: &BTreeSet<String>,
) -> BTreeMap<String, u64> {
    let mut thresh = collect_safety_relevant_u64_thresholds(ir, rel_fields);
    let u64_fields: BTreeSet<&str> = ir
        .fields
        .iter()
        .filter(|f| f.ty == TypeExpr::U64)
        .map(|f| f.name.as_str())
        .collect();
    let mut scan_expr = |e: &Expr| {
        let mut stack = vec![e];
        while let Some(cur) = stack.pop() {
            match cur {
                Expr::Binary { left, right, .. } => {
                    if let (Expr::Ident(f), Expr::U64(c)) | (Expr::U64(c), Expr::Ident(f)) =
                        (left.as_ref(), right.as_ref())
                        && u64_fields.contains(f.as_str())
                        && *c <= 16
                    {
                        let entry = thresh.entry(f.clone()).or_insert(0);
                        if *c > *entry {
                            *entry = *c;
                        }
                    }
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
                _ => {}
            }
        }
    };
    for cinv in &cluster.invariants {
        match &cinv.kind {
            ClusterInvariantKind::AllNodes { pred } | ClusterInvariantKind::AtMostOne { pred } => {
                scan_expr(pred);
            }
            ClusterInvariantKind::Agreement { guard, value } => {
                scan_expr(guard);
                scan_expr(value);
            }
            ClusterInvariantKind::QuorumSupport { guard, witness, .. } => {
                scan_expr(guard);
                scan_expr(witness);
            }
        }
    }
    // Also ensure every monotonic u64 field that is assigned a constant `f = c` has `c` in `thresh`,
    // so `unbounded_calm_monotonic_<f>` has the exact bound `f ≤ c` even when no invariant mentions `f`.
    for f in &ir.fields {
        if f.ty == TypeExpr::U64 && f.monotonic {
            let mut max_assigned = 0u64;
            let mut scan_acts = |acts: &[IrAction]| {
                let mut stack: Vec<&IrAction> = acts.iter().collect();
                while let Some(a) = stack.pop() {
                    match a {
                        IrAction::Assign { field, expr } if field == &f.name => {
                            if let Expr::U64(c) = expr
                                && *c <= 16
                                && *c > max_assigned
                            {
                                max_assigned = *c;
                            }
                        }
                        IrAction::If {
                            then_actions,
                            else_actions,
                            ..
                        } => {
                            stack.extend(then_actions.iter());
                            stack.extend(else_actions.iter());
                        }
                        _ => {}
                    }
                }
            };
            for flow in &ir.flows {
                scan_acts(&flow.start);
                for cp in &flow.checkpoints {
                    scan_acts(&cp.on_ok);
                    scan_acts(&cp.on_rejected);
                    scan_acts(&cp.on_ambiguous);
                    for intr in &cp.interrupts {
                        scan_acts(&intr.actions);
                    }
                }
            }
            if max_assigned > 0 {
                let entry = thresh.entry(f.name.clone()).or_insert(0);
                if max_assigned > *entry {
                    *entry = max_assigned;
                }
            }
        }
    }
    // Also ensure every monotonic u64 field referenced in any routed flow guard has a threshold
    // if it appears compared to a param/constant
    let max_c = max_cluster_u64_const(ir, cluster);
    for f in &ir.fields {
        if f.ty == TypeExpr::U64 && max_c > 0 && !thresh.contains_key(&f.name) {
            // Check if field is referenced anywhere in cluster invariants or routed flows
            let referenced = cluster.invariants.iter().any(|ci| match &ci.kind {
                ClusterInvariantKind::AllNodes { pred }
                | ClusterInvariantKind::AtMostOne { pred } => expr_mentions_ident(pred, &f.name),
                ClusterInvariantKind::Agreement { guard, value } => {
                    expr_mentions_ident(guard, &f.name) || expr_mentions_ident(value, &f.name)
                }
                ClusterInvariantKind::QuorumSupport { guard, witness, .. } => {
                    expr_mentions_ident(guard, &f.name) || expr_mentions_ident(witness, &f.name)
                }
            });
            if referenced {
                thresh.insert(f.name.clone(), max_c);
            }
        }
    }
    thresh
}

fn collect_cluster_relational_u64_pairs(
    ir: &IrModule,
    cluster: &ClusterDecl,
) -> BTreeSet<(String, String)> {
    let mut pairs = collect_relational_u64_pairs(ir);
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
                    if let (Expr::Ident(a), Expr::Ident(b)) = (left.as_ref(), right.as_ref())
                        && a != b
                        && u64_fields.contains(a.as_str())
                        && u64_fields.contains(b.as_str())
                    {
                        let p = if a < b {
                            (a.clone(), b.clone())
                        } else {
                            (b.clone(), a.clone())
                        };
                        pairs.insert(p);
                    }
                    stack.push(left);
                    stack.push(right);
                }
                Expr::Unary { expr, .. } => stack.push(expr),
                _ => {}
            }
        }
    };
    for cinv in &cluster.invariants {
        match &cinv.kind {
            ClusterInvariantKind::AllNodes { pred } | ClusterInvariantKind::AtMostOne { pred } => {
                scan(pred);
            }
            ClusterInvariantKind::Agreement { guard, value } => {
                scan(guard);
                scan(value);
            }
            ClusterInvariantKind::QuorumSupport { guard, witness, .. } => {
                scan(guard);
                scan(witness);
            }
        }
    }
    pairs
}

fn expr_mentions_ident(e: &Expr, name: &str) -> bool {
    match e {
        Expr::Ident(n) => n == name,
        Expr::Binary { left, right, .. } => {
            expr_mentions_ident(left, name) || expr_mentions_ident(right, name)
        }
        Expr::Unary { expr, .. } | Expr::Some(expr) | Expr::Secret(expr) => {
            expr_mentions_ident(expr, name)
        }
        Expr::FieldAccess { receiver, .. } => expr_mentions_ident(receiver, name),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_mentions_ident(cond, name)
                || expr_mentions_ident(then_expr, name)
                || expr_mentions_ident(else_expr, name)
        }
        Expr::FnCall { args, .. } => args.iter().any(|a| expr_mentions_ident(a, name)),
        Expr::MethodCall { receiver, args, .. } => {
            expr_mentions_ident(receiver, name) || args.iter().any(|a| expr_mentions_ident(a, name))
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Factorized Distributed Invariant Mining (ZERO Hardcoding)
// ---------------------------------------------------------------------------

fn mine_node_shapes_by_frame(
    ir: &IrModule,
    hint_states: &[HintClusterState],
    cp_arg_types: &BTreeMap<String, Vec<TypeExpr>>,
    u64_thresh: &BTreeMap<String, u64>,
    rel_pairs: &BTreeSet<(String, String)>,
    has_crash: bool,
    has_reply: bool,
) -> BTreeMap<String, Vec<String>> {
    let mut by_frame: BTreeMap<String, BTreeSet<Vec<String>>> = BTreeMap::new();
    for st in hint_states {
        for (ni, node) in st.nodes.iter().enumerate() {
            let mut conjs: Vec<String> = Vec::new();
            let frame_key = if let Some(fr) = node.primary_frame() {
                if let Some((_, cp)) = ir.find_checkpoint(&fr.checkpoint) {
                    for (li, (lname, lty)) in cp.live_locals.iter().enumerate() {
                        let vn = format!("__nl_{li}");
                        if let Some(lval) = fr.locals.get(lname) {
                            emit_val_abs_constraints(&vn, "", lval, lty, ir, u64_thresh, &mut conjs);
                            if *lty == TypeExpr::U64
                                && let Value::U64(v) = lval
                            {
                                let max_t = u64_thresh.values().copied().max().unwrap_or(1);
                                if *v <= max_t {
                                    conjs.push(format!("{vn} = {v}"));
                                } else {
                                    conjs.push(format!("{vn} ≥ {}", max_t + 1));
                                }
                            }
                        }
                    }
                    if let Some(atys) = cp_arg_types.get(&cp.label) {
                        for (ai, (aval, aty)) in
                            fr.pending_args.iter().zip(atys.iter()).enumerate()
                        {
                            let vn = format!("__np_{ai}");
                            emit_val_abs_constraints(
                                &vn,
                                "",
                                aval,
                                aty,
                                ir,
                                u64_thresh,
                                &mut conjs,
                            );
                            if *aty == TypeExpr::U64
                                && let Value::U64(v) = aval
                            {
                                let max_t = u64_thresh.values().copied().max().unwrap_or(1);
                                if *v <= max_t {
                                    conjs.push(format!("{vn} = {v}"));
                                } else {
                                    conjs.push(format!("{vn} ≥ {}", max_t + 1));
                                }
                            }
                        }
                    }
                    cp.label.clone()
                } else {
                    "Idle".to_string()
                }
            } else {
                "Idle".to_string()
            };

            if has_crash {
                conjs.push(format!("__ns.crashed = {}", st.crashed[ni]));
            }
            if has_reply {
                match st.reply_to[ni] {
                    None => conjs.push("__ns.reply_to = none".to_string()),
                    Some(peer) if peer != ni => {
                        conjs.push("__ns.reply_to ≠ none".to_string());
                        conjs.push("__ns.reply_to ≠ some __n".to_string());
                    }
                    Some(_) => {
                        conjs.push("__ns.reply_to = some __n".to_string());
                    }
                }
            }

            // State fields
            for f in &ir.fields {
                if let Some(val) = node.fields.get(&f.name) {
                    let lhs = format!("__ns.state.{}", lean_ident(&f.name));
                    emit_val_abs_constraints(&lhs, &f.name, val, &f.ty, ir, u64_thresh, &mut conjs);
                }
            }

            // Relational U64 pairs
            for (fa, fb) in rel_pairs {
                if let (Some(Value::U64(va)), Some(Value::U64(vb))) =
                    (node.fields.get(fa), node.fields.get(fb))
                {
                    let la = format!("__ns.state.{}", lean_ident(fa));
                    let lb = format!("__ns.state.{}", lean_ident(fb));
                    if va == vb {
                        conjs.push(format!("{la} = {lb}"));
                    } else if va < vb {
                        conjs.push(format!("{la} < {lb}"));
                    } else {
                        conjs.push(format!("{lb} < {la}"));
                    }
                }
            }

            by_frame.entry(frame_key).or_default().insert(conjs);
        }
    }

    by_frame
        .into_iter()
        .map(|(fk, shapes)| {
            let rendered = shapes
                .into_iter()
                .map(|cs| {
                    if cs.is_empty() {
                        "True".to_string()
                    } else {
                        format!("({})", cs.join(" ∧ "))
                    }
                })
                .collect();
            (fk, rendered)
        })
        .collect()
}

fn abstract_msg_args(
    args: &[Value],
    param_types: &[TypeExpr],
    ir: &IrModule,
    arg_thresh: u64,
) -> Vec<AbsArgVal> {
    args.iter()
        .zip(param_types.iter())
        .map(|(v, ty)| match (v, ty) {
            (Value::U64(n), TypeExpr::U64) => {
                if *n <= arg_thresh {
                    AbsArgVal::Exact(n.to_string())
                } else {
                    AbsArgVal::GeNat(arg_thresh + 1)
                }
            }
            (Value::Bool(b), TypeExpr::Bool) => AbsArgVal::Exact(b.to_string()),
            (Value::Enum { enum_name, variant }, _) => {
                AbsArgVal::Exact(format!("{enum_name}.{variant}"))
            }
            (Value::None, TypeExpr::Option(_)) => AbsArgVal::Exact("none".to_string()),
            (Value::Some(inner), TypeExpr::Option(inner_ty)) if is_finite_type(inner_ty, ir) => {
                match render_finite_value_lit(inner, inner_ty, ir) {
                    Some(lit) => AbsArgVal::Exact(format!("some ({lit})")),
                    None => AbsArgVal::Any,
                }
            }
            _ => AbsArgVal::Any,
        })
        .collect()
}

fn mine_msg_inv(
    ir: &IrModule,
    hint_states: &[HintClusterState],
    route_idx: usize,
    rt: &RoutedTarget,
    u64_thresh: &BTreeMap<String, u64>,
    rel_pairs: &BTreeSet<(String, String)>,
    arg_thresh: u64,
) -> MinedMsgInv {
    // Group observed sender MachineStates by abstracted message args
    let mut by_abs_args: BTreeMap<Vec<AbsArgVal>, Vec<&MachineState>> = BTreeMap::new();
    for st in hint_states {
        for m in &st.sent {
            if m.flow == rt.flow_name {
                let abs = abstract_msg_args(&m.args, &rt.param_types, ir, arg_thresh);
                by_abs_args.entry(abs).or_default().push(&st.nodes[m.from]);
            }
        }
    }

    if by_abs_args.is_empty() {
        return MinedMsgInv {
            route_idx,
            is_empty: true,
            disjuncts: Vec::new(),
        };
    }

    let mut disjuncts = Vec::new();
    for (abs_args, sender_nodes) in by_abs_args {
        let mut conjs: Vec<String> = Vec::new();
        for (ai, aa) in abs_args.iter().enumerate() {
            match aa {
                AbsArgVal::Exact(lit) => conjs.push(format!("__a_{ai} = {lit}")),
                AbsArgVal::GeNat(lb) => conjs.push(format!("__a_{ai} ≥ {lb}")),
                AbsArgVal::Any => {}
            }
        }
        // For every field f of sender, collect all abstract predicates observed on `c.nodes __src`
        for f in &ir.fields {
            let lhs = format!("(c.nodes __src).state.{}", lean_ident(&f.name));
            let mut observed_preds: BTreeSet<String> = BTreeSet::new();
            let mut any_unconstrained = false;
            for sn in &sender_nodes {
                if let Some(v) = sn.fields.get(&f.name) {
                    let mut tmp = Vec::new();
                    emit_val_abs_constraints(&lhs, &f.name, v, &f.ty, ir, u64_thresh, &mut tmp);
                    if tmp.is_empty() {
                        any_unconstrained = true;
                        break;
                    }
                    observed_preds.insert(tmp.join(" ∧ "));
                }
            }
            if any_unconstrained || observed_preds.is_empty() {
                continue;
            }
            // Skip trivial tautologies over finite domains (e.g. Bool taking both true & false,
            // or Enum taking all its variants)
            let is_full_domain = match &f.ty {
                TypeExpr::Bool => observed_preds.len() >= 2,
                TypeExpr::Named(en) => ir
                    .enums
                    .get(en)
                    .is_some_and(|vs| observed_preds.len() >= vs.len()),
                _ => false,
            };
            if !is_full_domain {
                if observed_preds.len() == 1 {
                    conjs.push(observed_preds.into_iter().next().unwrap());
                } else {
                    let items: Vec<String> = observed_preds
                        .into_iter()
                        .map(|p| format!("({p})"))
                        .collect();
                    conjs.push(format!("({})", emit_balanced_or(&items)));
                }
            }
        }

        // Also check relational u64 pairs holding across ALL observed senders for this abs_args
        for (fa, fb) in rel_pairs {
            let mut all_eq = true;
            let mut all_le = true;
            let mut all_ge = true;
            for sn in &sender_nodes {
                if let (Some(Value::U64(va)), Some(Value::U64(vb))) =
                    (sn.fields.get(fa), sn.fields.get(fb))
                {
                    if va != vb {
                        all_eq = false;
                    }
                    if va > vb {
                        all_le = false;
                    }
                    if va < vb {
                        all_ge = false;
                    }
                } else {
                    all_eq = false;
                    all_le = false;
                    all_ge = false;
                }
            }
            let la = format!("(c.nodes __src).state.{}", lean_ident(fa));
            let lb = format!("(c.nodes __src).state.{}", lean_ident(fb));
            if all_eq {
                conjs.push(format!("{la} = {lb}"));
            } else if all_le {
                conjs.push(format!("{la} ≤ {lb}"));
            } else if all_ge {
                conjs.push(format!("{lb} ≤ {la}"));
            }
        }

        if conjs.is_empty() {
            disjuncts.push("True".to_string());
        } else {
            disjuncts.push(format!("({})", conjs.join(" ∧ ")));
        }
    }

    MinedMsgInv {
        route_idx,
        is_empty: false,
        disjuncts,
    }
}

fn mine_sender_unique_routes(
    hint_states: &[HintClusterState],
    routed_targets: &[RoutedTarget],
    cluster_routes: &[ClusterRouteDecl],
) -> BTreeSet<usize> {
    let mut unique = BTreeSet::new();
    for (ridx, rt) in routed_targets.iter().enumerate() {
        // Never emit SenderUnique on a Broadcast route (it intentionally targets all peers!)
        if cluster_routes
            .iter()
            .any(|r| r.target_flow == rt.flow_name && r.delivery == RouteDelivery::Broadcast)
        {
            continue;
        }
        let mut saw_any = false;
        let mut violated = false;
        for st in hint_states {
            let mut seen_dst: BTreeMap<(usize, Vec<Value>), usize> = BTreeMap::new();
            for m in &st.sent {
                if m.flow == rt.flow_name {
                    saw_any = true;
                    let key = (m.from, m.args.clone());
                    if let Some(&prev_to) = seen_dst.get(&key) {
                        if prev_to != m.to {
                            violated = true;
                            break;
                        }
                    } else {
                        seen_dst.insert(key, m.to);
                    }
                }
            }
            if violated {
                break;
            }
        }
        if saw_any && !violated {
            unique.insert(ridx);
        }
    }
    unique
}

fn mine_pending_excls(
    ir: &IrModule,
    hint_states: &[HintClusterState],
    route_by_effect: &BTreeMap<&str, &ClusterRouteDecl>,
    route_idx_by_flow: &BTreeMap<String, usize>,
    sender_unique_routes: &BTreeSet<usize>,
    cp_arg_types: &BTreeMap<String, Vec<TypeExpr>>,
) -> Vec<MinedPendingExcl> {
    let mut out = Vec::new();
    for (_, cp) in ir.all_checkpoints() {
        if cp.quorum.is_some() {
            continue;
        }
        let Some(route) = route_by_effect.get(cp.effect.as_str()) else {
            continue;
        };
        let Some(&ridx) = route_idx_by_flow.get(&route.target_flow) else {
            continue;
        };
        if !sender_unique_routes.contains(&ridx) {
            continue;
        }
        let kind = match route.delivery {
            RouteDelivery::Reply => {
                // Check: whenever node src is parked at cp with reply_to=Some(dst1),
                // every sent (src, dst2, rf, args==pending_args) has dst1 == dst2.
                let mut ok = true;
                for st in hint_states {
                    for (src, node) in st.nodes.iter().enumerate() {
                        if let Some(fr) = node.primary_frame()
                            && fr.checkpoint == cp.label
                            && let Some(dst1) = st.reply_to[src]
                        {
                            for m in &st.sent {
                                if m.flow == route.target_flow
                                    && m.from == src
                                    && m.args == fr.pending_args
                                    && m.to != dst1
                                {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if !ok {
                            break;
                        }
                    }
                    if !ok {
                        break;
                    }
                }
                if ok {
                    Some(PendingExclKind::ReplySameTarget)
                } else {
                    None
                }
            }
            RouteDelivery::Unicast => {
                let mut ok = true;
                for st in hint_states {
                    for (src, node) in st.nodes.iter().enumerate() {
                        if let Some(fr) = node.primary_frame()
                            && fr.checkpoint == cp.label
                        {
                            for m in &st.sent {
                                if m.flow == route.target_flow
                                    && m.from == src
                                    && m.args == fr.pending_args
                                {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if !ok {
                            break;
                        }
                    }
                    if !ok {
                        break;
                    }
                }
                if ok {
                    Some(PendingExclKind::UnicastForbid)
                } else {
                    None
                }
            }
            RouteDelivery::Broadcast => None,
        };
        if let Some(kind) = kind {
            let suffix = format!("{}_{}", lean_ident(&route.target_flow), lean_ident(&cp.label));
            out.push(MinedPendingExcl {
                def_name: format!("PendingExcl_{suffix}"),
                hyp_name: format!("hPend_{suffix}"),
                route_idx: ridx,
                cp_label: cp.label.clone(),
                kind,
                live_locals: cp.live_locals.clone(),
                parg_types: cp_arg_types.get(&cp.label).cloned().unwrap_or_default(),
            });
        }
    }
    out
}

fn mine_node_msg_backings(
    ir: &IrModule,
    hint_states: &[HintClusterState],
    routed_targets: &[RoutedTarget],
    route_idx_by_flow: &BTreeMap<String, usize>,
    routed_receiver_flows: &BTreeSet<&str>,
    arg_thresh: u64,
) -> Vec<MinedBackingInv> {
    if routed_targets.is_empty() || hint_states.is_empty() {
        return Vec::new();
    }
    let Ok(init_node) = build_initial_state(ir) else {
        return Vec::new();
    };

    let mut out = Vec::new();
    for f in &ir.fields {
        if !is_finite_type(&f.ty, ir) {
            continue;
        }
        let Some(init_val) = init_node.fields.get(&f.name) else {
            continue;
        };
        // Collect all non-initial reachable values of field f
        let mut non_init_vals: BTreeSet<Value> = BTreeSet::new();
        for st in hint_states {
            for node in &st.nodes {
                if let Some(v) = node.fields.get(&f.name)
                    && v != init_val
                {
                    non_init_vals.insert(v.clone());
                }
            }
        }
        for val in non_init_vals {
            let Some(val_lit) = render_finite_value_lit(&val, &f.ty, ir) else {
                continue;
            };
            // Structural inductive check: ONLY mine backing for `(f = val)` if EVERY flow/checkpoint
            // that can assign `f` to `val` (or non-constant) is a routed receiver flow!
            // (And no non-routed local flow or checkpoint ever assigns `f` to `val`.)
            let Some(writer_routes) =
                structural_routed_writers_for_field_val(ir, &f.name, &val, routed_receiver_flows, route_idx_by_flow)
            else {
                continue;
            };
            if writer_routes.is_empty() {
                continue;
            }
            // Collect all (route_idx, abs_args) that actually back `(f = val)` in hints
            // First try each single (ridx, abs_args) from writer_routes; if none alone suffices,
            // take the union of observed (ridx, abs_args) within writer_routes.
            let mut single_match: Option<BackingRouteItem> = None;
            let mut all_obs_items: BTreeSet<(usize, Vec<AbsArgVal>)> = BTreeSet::new();
            for st in hint_states {
                for (ni, node) in st.nodes.iter().enumerate() {
                    if node.fields.get(&f.name) == Some(&val) {
                        for m in &st.sent {
                            if m.to == ni
                                && m.from != ni
                                && let Some(&ridx) = route_idx_by_flow.get(&m.flow)
                                && writer_routes.contains(&ridx)
                            {
                                let abs = abstract_msg_args(
                                    &m.args,
                                    &routed_targets[ridx].param_types,
                                    ir,
                                    arg_thresh,
                                );
                                all_obs_items.insert((ridx, abs));
                            }
                        }
                    }
                }
            }
            if all_obs_items.is_empty() {
                continue;
            }
            // Verify EVERY (st, ni) with node.fields[f] == val is backed by at least one item
            for (ridx, abs) in &all_obs_items {
                let all_backed = hint_states.iter().all(|st| {
                    st.nodes.iter().enumerate().all(|(ni, node)| {
                        if node.fields.get(&f.name) != Some(&val) {
                            return true;
                        }
                        st.sent.iter().any(|m| {
                            m.to == ni
                                && m.from != ni
                                && route_idx_by_flow.get(&m.flow) == Some(ridx)
                                && abstract_msg_args(
                                    &m.args,
                                    &routed_targets[*ridx].param_types,
                                    ir,
                                    arg_thresh,
                                ) == *abs
                        })
                    })
                });
                if all_backed {
                    single_match = Some(BackingRouteItem {
                        route_idx: *ridx,
                        abs_args: abs.clone(),
                    });
                    break;
                }
            }

            let chosen_items: Vec<BackingRouteItem> = if let Some(sm) = single_match {
                vec![sm]
            } else {
                let all_backed = hint_states.iter().all(|st| {
                    st.nodes.iter().enumerate().all(|(ni, node)| {
                        if node.fields.get(&f.name) != Some(&val) {
                            return true;
                        }
                        st.sent.iter().any(|m| {
                            m.to == ni
                                && m.from != ni
                                && route_idx_by_flow.get(&m.flow).is_some_and(|ridx| {
                                    let abs = abstract_msg_args(
                                        &m.args,
                                        &routed_targets[*ridx].param_types,
                                        ir,
                                        arg_thresh,
                                    );
                                    all_obs_items.contains(&(*ridx, abs))
                                })
                        })
                    })
                });
                if all_backed {
                    all_obs_items
                        .into_iter()
                        .map(|(route_idx, abs_args)| BackingRouteItem { route_idx, abs_args })
                        .collect()
                } else {
                    Vec::new()
                }
            };

            if !chosen_items.is_empty() {
                let idx = out.len();
                out.push(MinedBackingInv {
                    def_name: format!("BackingInv_{idx}"),
                    hyp_name: format!("hBack_{idx}"),
                    field_name: f.name.clone(),
                    value_lit: val_lit,
                    value_raw: val,
                    items: chosen_items,
                });
            }
        }
    }
    out
}

/// Returns `Some(writer_route_indices)` if EVERY assignment to `field` that could produce `val`
/// occurs ONLY inside the entry (`flow.start`) of routed receiver flows (never inside local flows,
/// effect `apply` blocks, or checkpoints). This guarantees `BackingInv` is inductive by construction!
fn structural_routed_writers_for_field_val(
    ir: &IrModule,
    field: &str,
    val: &Value,
    routed_receiver_flows: &BTreeSet<&str>,
    route_idx_by_flow: &BTreeMap<String, usize>,
) -> Option<BTreeSet<usize>> {
    // Reject if any effect `apply` assigns `field` to something that could be `val`
    for eff in ir.effects.values() {
        for stmt in &eff.apply {
            if stmt_may_assign_val(stmt, field, val) {
                return None;
            }
        }
    }
    let mut writer_routes = BTreeSet::new();
    for flow in &ir.flows {
        let is_routed = routed_receiver_flows.contains(flow.name.as_str());
        if actions_may_assign_val(&flow.start, field, val) {
            if !is_routed {
                return None;
            }
            if let Some(&ridx) = route_idx_by_flow.get(&flow.name) {
                writer_routes.insert(ridx);
            }
        }
        // Checkpoints do not bind a fresh incoming message `src`, so reject if any checkpoint assigns `val`
        for cp in &flow.checkpoints {
            if actions_may_assign_val(&cp.on_ok, field, val)
                || actions_may_assign_val(&cp.on_rejected, field, val)
                || actions_may_assign_val(&cp.on_ambiguous, field, val)
                || cp
                    .interrupts
                    .iter()
                    .any(|i| actions_may_assign_val(&i.actions, field, val))
            {
                return None;
            }
        }
    }
    Some(writer_routes)
}

fn stmt_may_assign_val(stmt: &crate::ast::Stmt, field: &str, val: &Value) -> bool {
    match stmt {
        crate::ast::Stmt::Assign { field: f, expr, .. } if f == field => expr_may_eval_to(expr, val),
        crate::ast::Stmt::If {
            then_body,
            else_body,
            ..
        } => {
            then_body.iter().any(|s| stmt_may_assign_val(s, field, val))
                || else_body.iter().any(|s| stmt_may_assign_val(s, field, val))
        }
        _ => false,
    }
}

fn actions_may_assign_val(actions: &[IrAction], field: &str, val: &Value) -> bool {
    for act in actions {
        match act {
            IrAction::Assign { field: f, expr } if f == field => {
                if expr_may_eval_to(expr, val) {
                    return true;
                }
            }
            IrAction::If {
                then_actions,
                else_actions,
                ..
            } => {
                if actions_may_assign_val(then_actions, field, val)
                    || actions_may_assign_val(else_actions, field, val)
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn expr_may_eval_to(expr: &Expr, val: &Value) -> bool {
    match (expr, val) {
        (Expr::Bool(b), Value::Bool(vb)) => b == vb,
        (Expr::Ident(vname), Value::Enum { variant, .. }) => vname == variant,
        (Expr::U64(n), Value::U64(vn)) => n == vn,
        // Any non-literal expression could conservatively produce `val`
        (Expr::Bool(_), _) | (Expr::U64(_), _) => false,
        _ => true,
    }
}

fn emit_backing_msg_disj(
    ir: &IrModule,
    routed_targets: &[RoutedTarget],
    items: &[BackingRouteItem],
    c_var: &str,
    src_var: &str,
    dst_var: &str,
) -> String {
    let parts: Vec<String> = items
        .iter()
        .map(|it| {
            let rt = &routed_targets[it.route_idx];
            let mut ex_binders = Vec::new();
            let mut extra_conjs = Vec::new();
            let mut call_args = Vec::new();
            for (ai, (aa, pt)) in it.abs_args.iter().zip(rt.param_types.iter()).enumerate() {
                match aa {
                    AbsArgVal::Exact(lit) => call_args.push(format!("({lit})")),
                    AbsArgVal::GeNat(lb) => {
                        let vn = format!("__ba_{ai}");
                        ex_binders.push(format!("({vn} : {})", lean_type(pt, ir)));
                        extra_conjs.push(format!("{vn} ≥ {lb}"));
                        call_args.push(vn);
                    }
                    AbsArgVal::Any => {
                        let vn = format!("__ba_{ai}");
                        ex_binders.push(format!("({vn} : {})", lean_type(pt, ir)));
                        call_args.push(vn);
                    }
                }
            }
            let call = if call_args.is_empty() {
                format!("{c_var}.{} {src_var} {dst_var}", rt.field_name)
            } else {
                format!(
                    "{c_var}.{} {src_var} {dst_var} {}",
                    rt.field_name,
                    call_args.join(" ")
                )
            };
            if ex_binders.is_empty() {
                call
            } else {
                let mut body = extra_conjs;
                body.push(call);
                format!("(∃ {}, {})", ex_binders.join(" "), body.join(" ∧ "))
            }
        })
        .collect();
    emit_balanced_or(&parts)
}

// ---------------------------------------------------------------------------
// Cluster Safety Invariant Emitter
// ---------------------------------------------------------------------------

fn emit_cluster_invariant_prop(
    ir: &IrModule,
    cinv: &ClusterInvariantDecl,
    node_count: usize,
    has_crash: bool,
    param_mode: bool,
) -> String {
    let nid = if param_mode { "Fin N" } else { "NodeId" };
    let env_n = |v: &str| LeanEnv::for_state(ir, &format!("(c.nodes {v}).state"));
    let live_guard = |v: &str| {
        if has_crash {
            format!("(c.nodes {v}).crashed = false → ")
        } else {
            String::new()
        }
    };
    match &cinv.kind {
        ClusterInvariantKind::AllNodes { pred } => {
            let p = emit_lean_prop_expr(pred, ir, &env_n("n"));
            format!("∀ n : {nid}, {}({p})", live_guard("n"))
        }
        ClusterInvariantKind::AtMostOne { pred } => {
            let p1 = emit_lean_prop_expr(pred, ir, &env_n("n1"));
            let p2 = emit_lean_prop_expr(pred, ir, &env_n("n2"));
            format!(
                "∀ n1 n2 : {nid}, {}{}({p1}) → ({p2}) → n1 = n2",
                live_guard("n1"),
                live_guard("n2")
            )
        }
        ClusterInvariantKind::Agreement { guard, value } => {
            let g1 = emit_lean_prop_expr(guard, ir, &env_n("n1"));
            let g2 = emit_lean_prop_expr(guard, ir, &env_n("n2"));
            let v1 = emit_lean_val_expr(value, ir, &env_n("n1"), None);
            let v2 = emit_lean_val_expr(value, ir, &env_n("n2"), None);
            format!(
                "∀ n1 n2 : {nid}, {}{}({g1}) → ({g2}) → ({v1}) = ({v2})",
                live_guard("n1"),
                live_guard("n2")
            )
        }
        ClusterInvariantKind::QuorumSupport {
            guard,
            witness,
            min_nodes,
        } => {
            let g = emit_lean_prop_expr(guard, ir, &env_n("n"));
            let k = *min_nodes;
            let rhs = if k == 0 {
                "True".to_string()
            } else if !param_mode && k > node_count {
                "False".to_string()
            } else {
                let wvars: Vec<String> = (1..=k).map(|i| format!("w{i}")).collect();
                let mut conjs = Vec::new();
                for i in 0..k {
                    for j in (i + 1)..k {
                        conjs.push(format!("{} ≠ {}", wvars[i], wvars[j]));
                    }
                }
                for wv in &wvars {
                    let wp = emit_lean_prop_expr(witness, ir, &env_n(wv));
                    conjs.push(format!("({wp})"));
                }
                format!("∃ {} : {nid}, {}", wvars.join(" "), conjs.join(" ∧ "))
            };
            format!("∀ n : {nid}, {}({g}) → ({rhs})", live_guard("n"))
        }
    }
}

// ---------------------------------------------------------------------------
// Unbounded Cluster Step Constructors
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn build_cluster_step_ctors(
    ir: &IrModule,
    durable_set: &BTreeSet<String>,
    route_by_effect: &BTreeMap<&str, &ClusterRouteDecl>,
    routed_receiver_flows: &BTreeSet<&str>,
    routed_targets: &[RoutedTarget],
    route_idx_by_flow: &BTreeMap<String, usize>,
    cp_arg_types: &BTreeMap<String, Vec<TypeExpr>>,
    has_crash: bool,
    has_partition: bool,
    has_reply: bool,
) -> Vec<ClusterStepCtor> {
    let mut ctors = Vec::new();
    let mut used_names: BTreeSet<String> = BTreeSet::new();
    let mut fresh = |base: String| -> String {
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

    // Helper: build updated NodeState expression for `actor`
    let build_node_update = |actor: &str,
                             next_state: &str,
                             next_frame: &str,
                             reply_expr: Option<&str>|
     -> String {
        let mut parts = vec![
            format!("state := {next_state}"),
            format!("frame := {next_frame}"),
        ];
        if has_reply && let Some(re) = reply_expr {
            parts.push(format!("reply_to := {re}"));
        }
        format!("{{ c.nodes {actor} with {} }}", parts.join(", "))
    };

    // Helper: extract only fields that actually changed from `(c.nodes actor).state.<f>`
    let changed_fields_map = |actor: &str, fields: &BTreeMap<String, String>| -> BTreeMap<String, String> {
        let mut m = BTreeMap::new();
        for f in &ir.fields {
            let fid = lean_ident(&f.name);
            let orig = format!("(c.nodes {actor}).state.{fid}");
            if let Some(rhs) = fields.get(&f.name)
                && rhs != &orig
            {
                m.insert(f.name.clone(), rhs.clone());
            }
        }
        m
    };

    // 1. Crash & Restart
    if has_crash {
        let mut dur_updates = Vec::new();
        for f in &ir.fields {
            if durable_set.contains(&f.name) {
                let fid = lean_ident(&f.name);
                dur_updates.push(format!("{fid} := (c.nodes __n).state.{fid}"));
            }
        }
        let crashed_state = if dur_updates.is_empty() {
            "initialState".to_string()
        } else {
            format!("{{ initialState with {} }}", dur_updates.join(", "))
        };
        let mut crashed_node_fields = vec![
            format!("state := {crashed_state}"),
            "frame := CheckpointFrame.Idle".to_string(),
            "crashed := true".to_string(),
        ];
        if has_reply {
            crashed_node_fields.push("reply_to := none".to_string());
        }
        let crashed_node = format!("{{ c.nodes __n with {} }}", crashed_node_fields.join(", "));
        ctors.push(ClusterStepCtor {
            name: fresh("node_crash".to_string()),
            kind: StepKind::NodeCrash,
            actor_var: Some("__n".to_string()),
            binders: vec![("__n".to_string(), "NodeId".to_string())],
            premises: vec![("hcrash".to_string(), "(c.nodes __n).crashed = false".to_string())],
            next_cluster_expr: format!("{{ c with nodes := updateNode c.nodes __n {crashed_node} }}"),
            updated_fields: BTreeMap::new(),
            resets_volatile: true,
        });

        ctors.push(ClusterStepCtor {
            name: fresh("node_restart".to_string()),
            kind: StepKind::NodeRestart,
            actor_var: Some("__n".to_string()),
            binders: vec![("__n".to_string(), "NodeId".to_string())],
            premises: vec![("hcrash".to_string(), "(c.nodes __n).crashed = true".to_string())],
            next_cluster_expr: "{ c with nodes := updateNode c.nodes __n { c.nodes __n with crashed := false } }".to_string(),
            updated_fields: BTreeMap::new(),
            resets_volatile: false,
        });
    }

    // 2. Network Partition & Heal
    if has_partition {
        ctors.push(ClusterStepCtor {
            name: fresh("net_partition".to_string()),
            kind: StepKind::NetPartition,
            actor_var: None,
            binders: vec![("__n".to_string(), "NodeId".to_string())],
            premises: Vec::new(),
            next_cluster_expr: "{ c with part := fun __k => if __k = __n then true else c.part __k }".to_string(),
            updated_fields: BTreeMap::new(),
            resets_volatile: false,
        });
        ctors.push(ClusterStepCtor {
            name: fresh("net_heal".to_string()),
            kind: StepKind::NetHeal,
            actor_var: None,
            binders: Vec::new(),
            premises: Vec::new(),
            next_cluster_expr: "{ c with part := fun _ => false }".to_string(),
            updated_fields: BTreeMap::new(),
            resets_volatile: false,
        });
    }

    // 3. Lease `@clock` drift per live node
    for sf in &ir.fields {
        if sf.lease
            && let TypeExpr::Named(en) = &sf.ty
        {
            let fid = lean_ident(&sf.name);
            for (from_v, to_v) in [
                ("Valid", "Uncertain"),
                ("Valid", "Expired"),
                ("Uncertain", "Expired"),
            ] {
                let mut prems = Vec::new();
                if has_crash {
                    prems.push(("hlive".to_string(), "(c.nodes __n).crashed = false".to_string()));
                }
                prems.push((
                    "hlease".to_string(),
                    format!("(c.nodes __n).state.{fid} = {en}.{from_v}"),
                ));
                let mut uf = BTreeMap::new();
                uf.insert(sf.name.clone(), format!("{en}.{to_v}"));
                ctors.push(ClusterStepCtor {
                    name: fresh(format!("clock_{}_{from_v}_to_{to_v}", sf.name)),
                    kind: StepKind::ClockDrift,
                    actor_var: Some("__n".to_string()),
                    binders: vec![("__n".to_string(), "NodeId".to_string())],
                    premises: prems,
                    next_cluster_expr: format!(
                        "{{ c with nodes := updateNode c.nodes __n {{ c.nodes __n with state := {{ (c.nodes __n).state with {fid} := {en}.{to_v} }} }} }}"
                    ),
                    updated_fields: uf,
                    resets_volatile: false,
                });
            }
        }
    }

    // 4. Non-routed local flows (from Idle)
    for flow in &ir.flows {
        if routed_receiver_flows.contains(flow.name.as_str()) {
            continue;
        }
        let mut env = LeanEnv::for_state(ir, "(c.nodes __n).state");
        let mut base_binders = vec![("__n".to_string(), "NodeId".to_string())];
        for p in &flow.params {
            let pn = format!("__p_{}", p.name);
            env.locals.insert(p.name.clone(), pn.clone());
            env.local_types.insert(p.name.clone(), p.ty.clone());
            base_binders.push((pn, lean_type(&p.ty, ir)));
        }
        let mut base_guards = Vec::new();
        if let Some(req) = &flow.requires {
            base_guards.push(emit_lean_prop_expr(req, ir, &env));
        }
        let paths = flatten_lean_actions(ir, &flow.start, env, base_guards);
        for (pi, path) in paths.into_iter().enumerate() {
            let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
            let next_state_expr = render_state_update(ir, "(c.nodes __n).state", &path.fields);
            let reply_expr = if path.parked.is_none() {
                Some("none")
            } else {
                Some("none")
            };
            let next_node = build_node_update("__n", &next_state_expr, &next_frame_expr, reply_expr);
            let mut prems = Vec::new();
            if has_crash {
                prems.push(("hlive".to_string(), "(c.nodes __n).crashed = false".to_string()));
            }
            prems.push((
                "hframe".to_string(),
                "(c.nodes __n).frame = CheckpointFrame.Idle".to_string(),
            ));
            for (gi, g) in path.guards.iter().enumerate() {
                prems.push((format!("hg_{gi}"), g.clone()));
            }
            let uf = changed_fields_map("__n", &path.fields);
            ctors.push(ClusterStepCtor {
                name: fresh(format!("local_{}_p{pi}", flow.name)),
                kind: StepKind::LocalFlow { dst_frame },
                actor_var: Some("__n".to_string()),
                binders: base_binders.clone(),
                premises: prems,
                next_cluster_expr: format!("{{ c with nodes := updateNode c.nodes __n {next_node} }}"),
                updated_fields: uf,
                resets_volatile: false,
            });
        }
    }

    // 5. Routed receiver flows (`deliver_<flow>`)
    for (ridx, rt) in routed_targets.iter().enumerate() {
        let Some(flow) = ir.flows.iter().find(|f| f.name == rt.flow_name) else {
            continue;
        };
        let mut env = LeanEnv::for_state(ir, "(c.nodes __dst).state");
        let mut base_binders = vec![
            ("__src".to_string(), "NodeId".to_string()),
            ("__dst".to_string(), "NodeId".to_string()),
        ];
        let mut parg_vars = Vec::new();
        for p in &flow.params {
            let pn = format!("__p_{}", p.name);
            env.locals.insert(p.name.clone(), pn.clone());
            env.local_types.insert(p.name.clone(), p.ty.clone());
            base_binders.push((pn.clone(), lean_type(&p.ty, ir)));
            parg_vars.push(pn);
        }
        let sent_hyp = if parg_vars.is_empty() {
            format!("c.{} __src __dst", rt.field_name)
        } else {
            format!("c.{} __src __dst {}", rt.field_name, parg_vars.join(" "))
        };
        let mut base_guards = Vec::new();
        if let Some(req) = &flow.requires {
            base_guards.push(emit_lean_prop_expr(req, ir, &env));
        }
        let paths = flatten_lean_actions(ir, &flow.start, env, base_guards);
        for (pi, path) in paths.into_iter().enumerate() {
            let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
            let next_state_expr = render_state_update(ir, "(c.nodes __dst).state", &path.fields);
            let reply_expr = if path.parked.is_some() {
                Some("some __src")
            } else {
                Some("none")
            };
            let next_node =
                build_node_update("__dst", &next_state_expr, &next_frame_expr, reply_expr);
            let mut prems = vec![("hsent".to_string(), sent_hyp.clone())];
            if has_partition {
                prems.push(("hpart".to_string(), "c.part __src = c.part __dst".to_string()));
            }
            if has_crash {
                prems.push(("hlive".to_string(), "(c.nodes __dst).crashed = false".to_string()));
            }
            prems.push((
                "hframe".to_string(),
                "(c.nodes __dst).frame = CheckpointFrame.Idle".to_string(),
            ));
            for (gi, g) in path.guards.iter().enumerate() {
                prems.push((format!("hg_{gi}"), g.clone()));
            }
            let uf = changed_fields_map("__dst", &path.fields);
            ctors.push(ClusterStepCtor {
                name: fresh(format!("deliver_{}_p{pi}", flow.name)),
                kind: StepKind::Deliver {
                    route_idx: ridx,
                    dst_frame,
                },
                actor_var: Some("__dst".to_string()),
                binders: base_binders.clone(),
                premises: prems,
                next_cluster_expr: format!(
                    "{{ c with nodes := updateNode c.nodes __dst {next_node} }}"
                ),
                updated_fields: uf,
                resets_volatile: false,
            });
        }
    }

    // 6. Checkpoints (routed and non-routed)
    for (_, cp) in ir.all_checkpoints() {
        if cp.quorum.is_some() {
            continue;
        }
        let Some(eff) = ir.effects.get(&cp.effect) else {
            continue;
        };
        let fbinders = cp_frame_binders(ir, cp, cp_arg_types);
        let farg_names: Vec<String> = fbinders.iter().map(|(n, _)| n.clone()).collect();
        let src_frame_expr = format_frame_ctor_expr(ir.version, &cp.label, &farg_names);
        let pargs: Vec<String> = (0..eff.params.len()).map(|ai| format!("parg_{ai}")).collect();
        let live_local_names: Vec<String> = cp
            .live_locals
            .iter()
            .map(|(ln, _)| lean_ident(ln))
            .collect();

        let make_cp_env = || -> LeanEnv {
            let mut env = LeanEnv::for_state(ir, "(c.nodes __n).state");
            for (lname, lty) in &cp.live_locals {
                env.locals.insert(lname.clone(), lean_ident(lname));
                env.local_types.insert(lname.clone(), lty.clone());
            }
            env
        };

        if let Some(route) = route_by_effect.get(cp.effect.as_str())
            && let Some(&ridx) = route_idx_by_flow.get(&route.target_flow)
        {
            let rt = &routed_targets[ridx];
            // Outcomes that enqueue routed messages: Ok and (if Mutating) Ambiguous(applied=true)
            let mut send_outcomes: Vec<(&str, &Vec<IrAction>, bool)> =
                vec![("ok", &cp.on_ok, true)];
            if eff.kind == EffectKind::Mutating {
                send_outcomes.push(("amb1", &cp.on_ambiguous, false));
            }
            for (tag, acts, bind_unit) in send_outcomes {
                let mut env = apply_effect_lean(ir, eff, &pargs, make_cp_env());
                if bind_unit && let Some((bname, bty)) = &cp.bind {
                    env.locals.insert(bname.clone(), "()".to_string());
                    env.local_types.insert(bname.clone(), bty.clone());
                }
                let paths = flatten_lean_actions(ir, acts, env, Vec::new());
                for (pi, path) in paths.into_iter().enumerate() {
                    let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
                    let next_state_expr =
                        render_state_update(ir, "(c.nodes __n).state", &path.fields);
                    let reply_expr = if path.parked.is_none() {
                        Some("none")
                    } else {
                        None
                    };
                    let next_node =
                        build_node_update("__n", &next_state_expr, &next_frame_expr, reply_expr);
                    let uf = changed_fields_map("__n", &path.fields);

                    // Build sent_<flow> update lambda
                    let mut lam_vars = String::from("__ms __md");
                    let mut old_call = format!("c.{} __ms __md", rt.field_name);
                    let mut arg_eqs = Vec::new();
                    for (ai, pa) in pargs.iter().enumerate() {
                        let av = format!("__ma_{ai}");
                        let _ = write!(lam_vars, " {av}");
                        let _ = write!(old_call, " {av}");
                        arg_eqs.push(format!("{av} = {pa}"));
                    }

                    let mut binders = vec![("__n".to_string(), "NodeId".to_string())];
                    binders.extend(fbinders.clone());
                    let mut prems = Vec::new();
                    if has_crash {
                        prems.push((
                            "hlive".to_string(),
                            "(c.nodes __n).crashed = false".to_string(),
                        ));
                    }
                    prems.push((
                        "hframe".to_string(),
                        format!("(c.nodes __n).frame = {src_frame_expr}"),
                    ));

                    match route.delivery {
                        RouteDelivery::Broadcast => {
                            for (gi, g) in path.guards.iter().enumerate() {
                                prems.push((format!("hg_{gi}"), g.clone()));
                            }
                            let mut new_conjs =
                                vec!["__ms = __n".to_string(), "__md ≠ __n".to_string()];
                            new_conjs.extend(arg_eqs);
                            let sent_upd = format!(
                                "fun {lam_vars} => {old_call} ∨ ({})",
                                new_conjs.join(" ∧ ")
                            );
                            ctors.push(ClusterStepCtor {
                                name: fresh(format!("cp_{}_{tag}_p{pi}", cp.label)),
                                kind: StepKind::RoutedCheckpointSend {
                                    route_idx: ridx,
                                    cp_label: cp.label.clone(),
                                    delivery: RouteDelivery::Broadcast,
                                    dst_frame: dst_frame.clone(),
                                    live_local_names: live_local_names.clone(),
                                    parg_names: pargs.clone(),
                                },
                                actor_var: Some("__n".to_string()),
                                binders,
                                premises: prems,
                                next_cluster_expr: format!(
                                    "{{ c with nodes := updateNode c.nodes __n {next_node}, {} := {sent_upd} }}",
                                    rt.field_name
                                ),
                                updated_fields: uf,
                                resets_volatile: false,
                            });
                        }
                        RouteDelivery::Unicast => {
                            binders.push(("__target".to_string(), "NodeId".to_string()));
                            prems.push(("htarget".to_string(), "__target ≠ __n".to_string()));
                            for (gi, g) in path.guards.iter().enumerate() {
                                prems.push((format!("hg_{gi}"), g.clone()));
                            }
                            let mut new_conjs =
                                vec!["__ms = __n".to_string(), "__md = __target".to_string()];
                            new_conjs.extend(arg_eqs);
                            let sent_upd = format!(
                                "fun {lam_vars} => {old_call} ∨ ({})",
                                new_conjs.join(" ∧ ")
                            );
                            ctors.push(ClusterStepCtor {
                                name: fresh(format!("cp_{}_{tag}_p{pi}", cp.label)),
                                kind: StepKind::RoutedCheckpointSend {
                                    route_idx: ridx,
                                    cp_label: cp.label.clone(),
                                    delivery: RouteDelivery::Unicast,
                                    dst_frame: dst_frame.clone(),
                                    live_local_names: live_local_names.clone(),
                                    parg_names: pargs.clone(),
                                },
                                actor_var: Some("__n".to_string()),
                                binders,
                                premises: prems,
                                next_cluster_expr: format!(
                                    "{{ c with nodes := updateNode c.nodes __n {next_node}, {} := {sent_upd} }}",
                                    rt.field_name
                                ),
                                updated_fields: uf,
                                resets_volatile: false,
                            });
                        }
                        RouteDelivery::Reply => {
                            // Branch A: valid reply_to = some __target with __target ≠ __n
                            let mut b_send = binders.clone();
                            b_send.push(("__target".to_string(), "NodeId".to_string()));
                            let mut p_send = prems.clone();
                            p_send.push((
                                "hreply".to_string(),
                                "(c.nodes __n).reply_to = some __target".to_string(),
                            ));
                            p_send.push(("htarget".to_string(), "__target ≠ __n".to_string()));
                            for (gi, g) in path.guards.iter().enumerate() {
                                p_send.push((format!("hg_{gi}"), g.clone()));
                            }
                            let mut new_conjs =
                                vec!["__ms = __n".to_string(), "__md = __target".to_string()];
                            new_conjs.extend(arg_eqs);
                            let sent_upd = format!(
                                "fun {lam_vars} => {old_call} ∨ ({})",
                                new_conjs.join(" ∧ ")
                            );
                            ctors.push(ClusterStepCtor {
                                name: fresh(format!("cp_{}_{tag}_p{pi}", cp.label)),
                                kind: StepKind::RoutedCheckpointSend {
                                    route_idx: ridx,
                                    cp_label: cp.label.clone(),
                                    delivery: RouteDelivery::Reply,
                                    dst_frame: dst_frame.clone(),
                                    live_local_names: live_local_names.clone(),
                                    parg_names: pargs.clone(),
                                },
                                actor_var: Some("__n".to_string()),
                                binders: b_send,
                                premises: p_send,
                                next_cluster_expr: format!(
                                    "{{ c with nodes := updateNode c.nodes __n {next_node}, {} := {sent_upd} }}",
                                    rt.field_name
                                ),
                                updated_fields: uf.clone(),
                                resets_volatile: false,
                            });

                            // Branch B: reply_to = none ∨ reply_to = some __n (no message enqueued)
                            let mut p_none = prems;
                            p_none.push((
                                "hnoreply".to_string(),
                                "(c.nodes __n).reply_to = none ∨ (c.nodes __n).reply_to = some __n"
                                    .to_string(),
                            ));
                            for (gi, g) in path.guards.iter().enumerate() {
                                p_none.push((format!("hg_{gi}"), g.clone()));
                            }
                            ctors.push(ClusterStepCtor {
                                name: fresh(format!("cp_{}_{tag}_noreply_p{pi}", cp.label)),
                                kind: StepKind::RoutedCheckpointNoSend {
                                    dst_frame: dst_frame.clone(),
                                },
                                actor_var: Some("__n".to_string()),
                                binders,
                                premises: p_none,
                                next_cluster_expr: format!(
                                    "{{ c with nodes := updateNode c.nodes __n {next_node} }}"
                                ),
                                updated_fields: uf,
                                resets_volatile: false,
                            });
                        }
                    }
                }
            }

            // Outcomes that do NOT enqueue messages: Rejected & Ambiguous(applied=false)
            for (tag, acts) in [("rej", &cp.on_rejected), ("amb0", &cp.on_ambiguous)] {
                let paths = flatten_lean_actions(ir, acts, make_cp_env(), Vec::new());
                for (pi, path) in paths.into_iter().enumerate() {
                    let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
                    let next_state_expr =
                        render_state_update(ir, "(c.nodes __n).state", &path.fields);
                    let reply_expr = if path.parked.is_none() {
                        Some("none")
                    } else {
                        None
                    };
                    let next_node =
                        build_node_update("__n", &next_state_expr, &next_frame_expr, reply_expr);
                    let mut binders = vec![("__n".to_string(), "NodeId".to_string())];
                    binders.extend(fbinders.clone());
                    let mut prems = Vec::new();
                    if has_crash {
                        prems.push((
                            "hlive".to_string(),
                            "(c.nodes __n).crashed = false".to_string(),
                        ));
                    }
                    prems.push((
                        "hframe".to_string(),
                        format!("(c.nodes __n).frame = {src_frame_expr}"),
                    ));
                    for (gi, g) in path.guards.iter().enumerate() {
                        prems.push((format!("hg_{gi}"), g.clone()));
                    }
                    let uf = changed_fields_map("__n", &path.fields);
                    ctors.push(ClusterStepCtor {
                        name: fresh(format!("cp_{}_{tag}_p{pi}", cp.label)),
                        kind: StepKind::RoutedCheckpointNoSend { dst_frame },
                        actor_var: Some("__n".to_string()),
                        binders,
                        premises: prems,
                        next_cluster_expr: format!(
                            "{{ c with nodes := updateNode c.nodes __n {next_node} }}"
                        ),
                        updated_fields: uf,
                        resets_volatile: false,
                    });
                }
            }
        } else {
            // Non-routed local checkpoint
            let mut env_ok = apply_effect_lean(ir, eff, &pargs, make_cp_env());
            let mut ok_extra_binder: Option<(String, String)> = None;
            if let Some((bname, bty)) = &cp.bind {
                if *bty == TypeExpr::Unit {
                    env_ok.locals.insert(bname.clone(), "()".to_string());
                } else {
                    let rv = "__rv".to_string();
                    env_ok.locals.insert(bname.clone(), rv.clone());
                    ok_extra_binder = Some((rv, lean_type(bty, ir)));
                }
                env_ok.local_types.insert(bname.clone(), bty.clone());
            }
            for (pi, path) in flatten_lean_actions(ir, &cp.on_ok, env_ok, Vec::new())
                .into_iter()
                .enumerate()
            {
                let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
                let next_state_expr = render_state_update(ir, "(c.nodes __n).state", &path.fields);
                let reply_expr = if path.parked.is_none() {
                    Some("none")
                } else {
                    None
                };
                let next_node =
                    build_node_update("__n", &next_state_expr, &next_frame_expr, reply_expr);
                let mut binders = vec![("__n".to_string(), "NodeId".to_string())];
                binders.extend(fbinders.clone());
                if let Some(eb) = &ok_extra_binder {
                    binders.push(eb.clone());
                }
                let mut prems = Vec::new();
                if has_crash {
                    prems.push(("hlive".to_string(), "(c.nodes __n).crashed = false".to_string()));
                }
                prems.push((
                    "hframe".to_string(),
                    format!("(c.nodes __n).frame = {src_frame_expr}"),
                ));
                for (gi, g) in path.guards.iter().enumerate() {
                    prems.push((format!("hg_{gi}"), g.clone()));
                }
                let uf = changed_fields_map("__n", &path.fields);
                ctors.push(ClusterStepCtor {
                    name: fresh(format!("cp_{}_ok_p{pi}", cp.label)),
                    kind: StepKind::LocalCheckpoint { dst_frame },
                    actor_var: Some("__n".to_string()),
                    binders,
                    premises: prems,
                    next_cluster_expr: format!(
                        "{{ c with nodes := updateNode c.nodes __n {next_node} }}"
                    ),
                    updated_fields: uf,
                    resets_volatile: false,
                });
            }

            // Duplicate idempotent skip if non-idempotent apply
            if eff.idempotent_key.is_some()
                && !eff.apply.is_empty()
                && !is_apply_idempotent(&eff.apply)
            {
                let mut env_dup = make_cp_env();
                if let Some((bname, bty)) = &cp.bind {
                    if *bty == TypeExpr::Unit {
                        env_dup.locals.insert(bname.clone(), "()".to_string());
                    } else {
                        env_dup.locals.insert(bname.clone(), "__rv".to_string());
                    }
                    env_dup.local_types.insert(bname.clone(), bty.clone());
                }
                for (pi, path) in flatten_lean_actions(ir, &cp.on_ok, env_dup, Vec::new())
                    .into_iter()
                    .enumerate()
                {
                    let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
                    let next_state_expr =
                        render_state_update(ir, "(c.nodes __n).state", &path.fields);
                    let reply_expr = if path.parked.is_none() {
                        Some("none")
                    } else {
                        None
                    };
                    let next_node =
                        build_node_update("__n", &next_state_expr, &next_frame_expr, reply_expr);
                    let mut binders = vec![("__n".to_string(), "NodeId".to_string())];
                    binders.extend(fbinders.clone());
                    if let Some(eb) = &ok_extra_binder {
                        binders.push(eb.clone());
                    }
                    let mut prems = Vec::new();
                    if has_crash {
                        prems.push((
                            "hlive".to_string(),
                            "(c.nodes __n).crashed = false".to_string(),
                        ));
                    }
                    prems.push((
                        "hframe".to_string(),
                        format!("(c.nodes __n).frame = {src_frame_expr}"),
                    ));
                    for (gi, g) in path.guards.iter().enumerate() {
                        prems.push((format!("hg_{gi}"), g.clone()));
                    }
                    let uf = changed_fields_map("__n", &path.fields);
                    ctors.push(ClusterStepCtor {
                        name: fresh(format!("cp_{}_ok_dup_p{pi}", cp.label)),
                        kind: StepKind::LocalCheckpoint { dst_frame },
                        actor_var: Some("__n".to_string()),
                        binders,
                        premises: prems,
                        next_cluster_expr: format!(
                            "{{ c with nodes := updateNode c.nodes __n {next_node} }}"
                        ),
                        updated_fields: uf,
                        resets_volatile: false,
                    });
                }
            }

            // Rejected + Ambiguous(applied=false) + optional Ambiguous(applied=true)
            let mut other_outcomes: Vec<(&str, &Vec<IrAction>, bool, Option<(String, String)>)> =
                Vec::new();
            let rej_extra = cp
                .rejected_bind
                .as_ref()
                .map(|(_, rty)| ("__rc".to_string(), lean_type(rty, ir)));
            other_outcomes.push(("rej", &cp.on_rejected, false, rej_extra));
            other_outcomes.push(("amb0", &cp.on_ambiguous, false, None));
            if eff.kind == EffectKind::Mutating && !eff.apply.is_empty() {
                other_outcomes.push(("amb1", &cp.on_ambiguous, true, None));
            }
            for (tag, acts, do_apply, extra_b) in other_outcomes {
                let mut env = if do_apply {
                    apply_effect_lean(ir, eff, &pargs, make_cp_env())
                } else {
                    make_cp_env()
                };
                if tag == "rej"
                    && let Some((rbname, rbty)) = &cp.rejected_bind
                {
                    env.locals.insert(rbname.clone(), "__rc".to_string());
                    env.local_types.insert(rbname.clone(), rbty.clone());
                }
                for (pi, path) in flatten_lean_actions(ir, acts, env, Vec::new())
                    .into_iter()
                    .enumerate()
                {
                    let (dst_frame, next_frame_expr) = render_next_frame(ir.version, &path.parked);
                    let next_state_expr =
                        render_state_update(ir, "(c.nodes __n).state", &path.fields);
                    let reply_expr = if path.parked.is_none() {
                        Some("none")
                    } else {
                        None
                    };
                    let next_node =
                        build_node_update("__n", &next_state_expr, &next_frame_expr, reply_expr);
                    let mut binders = vec![("__n".to_string(), "NodeId".to_string())];
                    binders.extend(fbinders.clone());
                    if let Some(eb) = &extra_b {
                        binders.push(eb.clone());
                    }
                    let mut prems = Vec::new();
                    if has_crash {
                        prems.push((
                            "hlive".to_string(),
                            "(c.nodes __n).crashed = false".to_string(),
                        ));
                    }
                    prems.push((
                        "hframe".to_string(),
                        format!("(c.nodes __n).frame = {src_frame_expr}"),
                    ));
                    for (gi, g) in path.guards.iter().enumerate() {
                        prems.push((format!("hg_{gi}"), g.clone()));
                    }
                    let uf = changed_fields_map("__n", &path.fields);
                    ctors.push(ClusterStepCtor {
                        name: fresh(format!("cp_{}_{tag}_p{pi}", cp.label)),
                        kind: StepKind::LocalCheckpoint { dst_frame },
                        actor_var: Some("__n".to_string()),
                        binders,
                        premises: prems,
                        next_cluster_expr: format!(
                            "{{ c with nodes := updateNode c.nodes __n {next_node} }}"
                        ),
                        updated_fields: uf,
                        resets_volatile: false,
                    });
                }
            }
        }
    }

    ctors
}

// ---------------------------------------------------------------------------
// Proof Emitters
// ---------------------------------------------------------------------------

fn emit_rcases_ind(out: &mut String, indent: &str, conjuncts: &[IndConjunct]) {
    if conjuncts.len() == 1 {
        let _ = writeln!(out, "{indent}have hNode := hinv");
    } else {
        let names: Vec<&str> = conjuncts
            .iter()
            .map(|c| match c {
                IndConjunct::NodeInv => "hNode",
                IndConjunct::MsgInv { hyp_name, .. }
                | IndConjunct::SenderUnique { hyp_name, .. }
                | IndConjunct::PendingExcl { hyp_name, .. }
                | IndConjunct::Backing { hyp_name, .. } => hyp_name.as_str(),
            })
            .collect();
        let _ = writeln!(out, "{indent}rcases hinv with ⟨{}⟩", names.join(", "));
    }
}

fn emit_refine_conj(out: &mut String, indent: &str, count: usize) {
    if count > 1 {
        let qs = vec!["?_"; count].join(", ");
        let _ = writeln!(out, "{indent}refine ⟨{qs}⟩");
    }
}

fn emit_init_ind_proof(
    out: &mut String,
    param_mode: bool,
    conjuncts: &[IndConjunct],
    mined_msgs: &[MinedMsgInv],
    routed_targets: &[RoutedTarget],
    mined_pending_excls: &[MinedPendingExcl],
) {
    if param_mode {
        let _ = writeln!(out, "theorem init_ind (N : Nat) : IndInv (initialCluster N) := by");
    } else {
        let _ = writeln!(out, "theorem init_ind : IndInv initialCluster := by");
    }
    let _ = writeln!(out, "  dsimp only [IndInv]");
    emit_refine_conj(out, "  ", conjuncts.len());
    let bul = if conjuncts.len() > 1 { "  · " } else { "  " };
    let pad = if conjuncts.len() > 1 { "    " } else { "  " };

    for cj in conjuncts {
        match cj {
            IndConjunct::NodeInv => {
                let _ = writeln!(out, "{bul}intro __n");
                let _ = writeln!(
                    out,
                    "{pad}dsimp only [NodeInv, initialCluster, initialNodeState, initialState]"
                );
                let _ = writeln!(out, "{pad}grind");
            }
            IndConjunct::MsgInv {
                route_idx,
                def_name,
                ..
            } => {
                let is_empty = mined_msgs
                    .iter()
                    .find(|m| m.route_idx == *route_idx)
                    .is_some_and(|m| m.is_empty);
                let rt = &routed_targets[*route_idx];
                let mut vars = String::from("__src __dst");
                for ai in 0..rt.param_types.len() {
                    let _ = write!(vars, " __a_{ai}");
                }
                let _ = writeln!(out, "{bul}dsimp only [{def_name}]");
                let _ = writeln!(out, "{pad}intro {vars} hm");
                if is_empty {
                    let _ = writeln!(out, "{pad}simp [initialCluster] at hm");
                } else {
                    let _ = writeln!(out, "{pad}simp [initialCluster] at hm");
                }
            }
            IndConjunct::SenderUnique {
                route_idx,
                def_name,
                ..
            } => {
                let rt = &routed_targets[*route_idx];
                let mut vars = String::from("__src __dst1 __dst2");
                for ai in 0..rt.param_types.len() {
                    let _ = write!(vars, " __a_{ai}");
                }
                let _ = writeln!(out, "{bul}dsimp only [{def_name}]");
                let _ = writeln!(out, "{pad}intro {vars} hm1 _");
                let _ = writeln!(out, "{pad}simp [initialCluster] at hm1");
            }
            IndConjunct::PendingExcl {
                excl_idx, def_name, ..
            } => {
                let pe = &mined_pending_excls[*excl_idx];
                let mut vars = match pe.kind {
                    PendingExclKind::ReplySameTarget => String::from("__src __dst1 __dst2"),
                    PendingExclKind::UnicastForbid => String::from("__src __dst2"),
                };
                for li in 0..pe.live_locals.len() {
                    let _ = write!(vars, " __pl_{li}");
                }
                for ai in 0..pe.parg_types.len() {
                    let _ = write!(vars, " __pa_{ai}");
                }
                let _ = writeln!(out, "{bul}dsimp only [{def_name}]");
                let _ = writeln!(out, "{pad}intro {vars} hf");
                let _ = writeln!(out, "{pad}simp [initialCluster, initialNodeState] at hf");
            }
            IndConjunct::Backing { def_name, .. } => {
                let _ = writeln!(out, "{bul}dsimp only [{def_name}]");
                let _ = writeln!(out, "{pad}intro __n hv");
                let _ = writeln!(
                    out,
                    "{pad}simp [initialCluster, initialNodeState, initialState] at hv"
                );
            }
        }
    }
    let _ = writeln!(out);
}

fn ind_hyp_names(conjuncts: &[IndConjunct]) -> Vec<&str> {
    conjuncts
        .iter()
        .map(|c| match c {
            IndConjunct::NodeInv => "hNode",
            IndConjunct::MsgInv { hyp_name, .. }
            | IndConjunct::SenderUnique { hyp_name, .. }
            | IndConjunct::PendingExcl { hyp_name, .. }
            | IndConjunct::Backing { hyp_name, .. } => hyp_name.as_str(),
        })
        .collect()
}

fn emit_expand_hn_and_solve(
    out: &mut String,
    pad: &str,
    hn_var: &str,
    has_cps: bool,
    has_hframe: bool,
    unfold_goal: bool,
    clear_hyps: &[&str],
) {
    if !clear_hyps.is_empty() {
        let _ = writeln!(out, "{pad}clear {}", clear_hyps.join(" "));
    }
    if unfold_goal {
        let _ = writeln!(out, "{pad}try dsimp only [NodeInv, initialState] at {hn_var} ⊢");
    } else {
        let _ = writeln!(out, "{pad}try dsimp only [NodeInv, initialState] at {hn_var} ⊢");
    }
    if has_cps {
        if has_hframe {
            let _ = writeln!(out, "{pad}all_goals (rw [hframe] at {hn_var})");
            let _ = writeln!(out, "{pad}all_goals (try dsimp only at {hn_var})");
        } else {
            let _ = writeln!(out, "{pad}all_goals (split at {hn_var})");
        }
    }
    let _ = writeln!(
        out,
        "{pad}all_goals (repeat (any_goals rcases {hn_var} with {hn_var} | {hn_var}))"
    );
    let _ = writeln!(
        out,
        "{pad}all_goals (first | (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff]; (try omega); done) | grind)"
    );
}

#[allow(clippy::too_many_arguments)]
fn emit_ind_implies_safety_proof(
    out: &mut String,
    ir: &IrModule,
    cluster: &ClusterDecl,
    node_count: usize,
    param_mode: bool,
    param_n_bound: Option<usize>,
    force_unbounded_n: bool,
    has_crash: bool,
    has_cps: bool,
    conjuncts: &[IndConjunct],
    routed_targets: &[RoutedTarget],
    sender_unique_routes: &BTreeSet<usize>,
    mined_backings: &[MinedBackingInv],
    hint_states: &[HintClusterState],
) {
    let total_goals = ir.invariants.len() + cluster.invariants.len();
    if param_mode {
        if let Some(k) = param_n_bound {
            let _ = writeln!(
                out,
                "theorem ind_implies_safety {{N : Nat}} (hN : N ≤ {k}) : ∀ c : ClusterState N, IndInv c → SafetyInv c := by"
            );
        } else {
            let _ = writeln!(
                out,
                "theorem ind_implies_safety {{N : Nat}} : ∀ c : ClusterState N, IndInv c → SafetyInv c := by"
            );
        }
    } else {
        let _ = writeln!(out, "theorem ind_implies_safety : ∀ c, IndInv c → SafetyInv c := by");
    }
    let _ = writeln!(out, "  intro c hinv");
    if total_goals == 0 {
        let _ = writeln!(out, "  trivial\n");
        return;
    }
    let all_hyps = ind_hyp_names(conjuncts);
    let _ = writeln!(out, "  dsimp only [IndInv] at hinv");
    emit_rcases_ind(out, "  ", conjuncts);
    let _ = writeln!(out, "  dsimp only [SafetyInv]");
    emit_refine_conj(out, "  ", total_goals);
    let bul = if total_goals > 1 { "  · " } else { "  " };
    let pad = if total_goals > 1 { "    " } else { "  " };

    // 1. Local invariants
    for inv in &ir.invariants {
        let _ = writeln!(out, "{bul}intro __n{}", if has_crash { " hc" } else { "" });
        let _ = writeln!(out, "{pad}dsimp only [LocalInv_{}]", inv.id);
        let _ = writeln!(out, "{pad}have hn := hNode __n");
        emit_expand_hn_and_solve(out, pad, "hn", has_cps, false, false, &all_hyps);
    }

    // 2. Cluster invariants
    for cinv in &cluster.invariants {
        let _ = writeln!(out, "{bul}dsimp only [ClusterInv_{}]", cinv.id);
        match &cinv.kind {
            ClusterInvariantKind::AllNodes { .. } => {
                let _ = writeln!(out, "{pad}intro __n{}", if has_crash { " hc" } else { "" });
                let _ = writeln!(out, "{pad}have hn := hNode __n");
                emit_expand_hn_and_solve(out, pad, "hn", has_cps, false, false, &all_hyps);
            }
            ClusterInvariantKind::AtMostOne { pred } => {
                let _ = writeln!(
                    out,
                    "{pad}intro n1 n2{} hp1 hp2",
                    if has_crash { " hc1 hc2" } else { "" }
                );
                let matching_bk =
                    find_backing_implied_by_pred(ir, pred, mined_backings, hint_states);
                if let Some(bk) = matching_bk
                    && bk.items.len() == 1
                {
                    let it = &bk.items[0];
                    let ridx = it.route_idx;
                    let rt = &routed_targets[ridx];
                    let fid = lean_ident(&bk.field_name);
                    let has_uniq = sender_unique_routes.contains(&ridx);
                    let clear_str = all_hyps.join(" ");
                    let _ = writeln!(out, "{pad}by_cases hne : n1 = n2");
                    let _ = writeln!(out, "{pad}· exact hne");
                    let _ = writeln!(out, "{pad}·");
                    let pad2 = format!("{pad}  ");
                    let _ = writeln!(
                        out,
                        "{pad2}have hb1 : (c.nodes n1).state.{fid} = {} := by",
                        bk.value_lit
                    );
                    let _ = writeln!(out, "{pad2}  have hn := hNode n1");
                    emit_expand_hn_and_solve(
                        out,
                        &format!("{pad2}  "),
                        "hn",
                        has_cps,
                        false,
                        false,
                        &all_hyps,
                    );
                    let _ = writeln!(
                        out,
                        "{pad2}have hb2 : (c.nodes n2).state.{fid} = {} := by",
                        bk.value_lit
                    );
                    let _ = writeln!(out, "{pad2}  have hn := hNode n2");
                    emit_expand_hn_and_solve(
                        out,
                        &format!("{pad2}  "),
                        "hn",
                        has_cps,
                        false,
                        false,
                        &all_hyps,
                    );
                    let _ = writeln!(
                        out,
                        "{pad2}obtain ⟨p1, hp1n1, hm1⟩ := {} n1 hb1",
                        bk.hyp_name
                    );
                    let msg_hyp = format!("hMsg_{}", lean_ident(&rt.flow_name));
                    let (a1_call, a1_unpack) = unpack_backing_item_args(it, "1");
                    if !a1_unpack.is_empty() {
                        let _ = writeln!(out, "{pad2}{a1_unpack}");
                    }
                    let _ = writeln!(
                        out,
                        "{pad2}have hmi1 := {msg_hyp} p1 n1{a1_call} hm1"
                    );
                    let _ = writeln!(out, "{pad2}have hp1n2 : p1 ≠ n2 := by");
                    let _ = writeln!(
                        out,
                        "{pad2}  intro heq; rw [heq] at hmi1; clear {clear_str}; first | (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff]; (try omega); done) | grind"
                    );
                    if node_count == 2 && (!param_mode || (!force_unbounded_n && param_n_bound.is_some_and(|b| b <= 2))) {
                        if param_mode {
                            let _ = writeln!(out, "{pad2}exact False.elim (pigeonhole_le2 hN n1 n2 p1 hne hp1n1 hp1n2)");
                        } else {
                            let _ = writeln!(out, "{pad2}exact False.elim (pigeonhole2 n1 n2 p1 hne hp1n1 hp1n2)");
                        }
                    } else if node_count == 3 && has_uniq && (!param_mode || (!force_unbounded_n && param_n_bound.is_some_and(|b| b <= 3))) {
                        let uniq_hyp = format!("hUniq_{}", lean_ident(&rt.flow_name));
                        let _ = writeln!(
                            out,
                            "{pad2}obtain ⟨p2, hp2n2, hm2⟩ := {} n2 hb2",
                            bk.hyp_name
                        );
                        let (a2_call, a2_unpack) = unpack_backing_item_args(it, "2");
                        if !a2_unpack.is_empty() {
                            let _ = writeln!(out, "{pad2}{a2_unpack}");
                        }
                        let _ = writeln!(
                            out,
                            "{pad2}have hmi2 := {msg_hyp} p2 n2{a2_call} hm2"
                        );
                        let _ = writeln!(out, "{pad2}have hp2n1 : p2 ≠ n1 := by");
                        let _ = writeln!(
                            out,
                            "{pad2}  intro heq; rw [heq] at hmi2; clear {clear_str}; first | (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff]; (try omega); done) | grind"
                        );
                        if param_mode {
                            let _ = writeln!(
                                out,
                                "{pad2}have hp12 : p1 = p2 := pigeonhole_le3 hN n1 n2 p1 p2 hne hp1n1 hp1n2 hp2n1 hp2n2"
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "{pad2}have hp12 : p1 = p2 := pigeonhole3 n1 n2 p1 p2 hne hp1n1 hp1n2 hp2n1 hp2n2"
                            );
                        }
                        let _ = writeln!(out, "{pad2}rw [← hp12] at hm2");
                        if a1_call == a2_call {
                            let _ = writeln!(
                                out,
                                "{pad2}exact False.elim (hne ({uniq_hyp} p1 n1 n2{a1_call} hm1 hm2))"
                            );
                        } else {
                            let _ = writeln!(out, "{pad2}clear {clear_str}; grind");
                        }
                    } else {
                        let _ = writeln!(out, "{pad2}clear {clear_str}; grind");
                    }
                } else {
                    let _ = writeln!(out, "{pad}have hn1 := hNode n1");
                    emit_expand_hn_and_solve(out, pad, "hn1", has_cps, false, false, &all_hyps);
                }
            }
            ClusterInvariantKind::Agreement { guard, .. } => {
                let _ = writeln!(
                    out,
                    "{pad}intro n1 n2{} hg1 hg2",
                    if has_crash { " hc1 hc2" } else { "" }
                );
                let matching_bk =
                    find_backing_implied_by_pred(ir, guard, mined_backings, hint_states);
                if node_count == 2
                    && (!param_mode || (!force_unbounded_n && param_n_bound.is_some_and(|b| b <= 2)))
                    && let Some(bk) = matching_bk
                    && bk.items.len() == 1
                {
                    let it = &bk.items[0];
                    let rt = &routed_targets[it.route_idx];
                    let fid = lean_ident(&bk.field_name);
                    let msg_hyp = format!("hMsg_{}", lean_ident(&rt.flow_name));
                    let _ = writeln!(out, "{pad}by_cases hne : n1 = n2");
                    let _ = writeln!(out, "{pad}· rw [hne]");
                    let _ = writeln!(out, "{pad}·");
                    let pad2 = format!("{pad}  ");
                    let _ = writeln!(
                        out,
                        "{pad2}have hb1 : (c.nodes n1).state.{fid} = {} := by",
                        bk.value_lit
                    );
                    let _ = writeln!(out, "{pad2}  have hn := hNode n1");
                    emit_expand_hn_and_solve(
                        out,
                        &format!("{pad2}  "),
                        "hn",
                        has_cps,
                        false,
                        false,
                        &all_hyps,
                    );
                    let _ = writeln!(
                        out,
                        "{pad2}have hb2 : (c.nodes n2).state.{fid} = {} := by",
                        bk.value_lit
                    );
                    let _ = writeln!(out, "{pad2}  have hn := hNode n2");
                    emit_expand_hn_and_solve(
                        out,
                        &format!("{pad2}  "),
                        "hn",
                        has_cps,
                        false,
                        false,
                        &all_hyps,
                    );
                    let _ = writeln!(
                        out,
                        "{pad2}obtain ⟨p1, hp1n1, hm1⟩ := {} n1 hb1",
                        bk.hyp_name
                    );
                    let _ = writeln!(
                        out,
                        "{pad2}obtain ⟨p2, hp2n2, hm2⟩ := {} n2 hb2",
                        bk.hyp_name
                    );
                    if param_mode {
                        let _ = writeln!(
                            out,
                            "{pad2}have hp1eq : p1 = n2 := node_le2_other hN n1 n2 p1 hne hp1n1"
                        );
                        let _ = writeln!(
                            out,
                            "{pad2}have hp2eq : p2 = n1 := node_le2_other hN n2 n1 p2 (Ne.symm hne) hp2n2"
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "{pad2}have hp1eq : p1 = n2 := node2_other n1 n2 p1 hne hp1n1"
                        );
                        let _ = writeln!(
                            out,
                            "{pad2}have hp2eq : p2 = n1 := node2_other n2 n1 p2 (Ne.symm hne) hp2n2"
                        );
                    }
                    let _ = writeln!(out, "{pad2}rw [hp1eq] at hm1; rw [hp2eq] at hm2");
                    let (a1_call, a1_unpack) = unpack_backing_item_args(it, "1");
                    let (a2_call, a2_unpack) = unpack_backing_item_args(it, "2");
                    if !a1_unpack.is_empty() {
                        let _ = writeln!(out, "{pad2}{a1_unpack}");
                    }
                    if !a2_unpack.is_empty() {
                        let _ = writeln!(out, "{pad2}{a2_unpack}");
                    }
                    let _ = writeln!(out, "{pad2}have hmi1 := {msg_hyp} n2 n1{a1_call} hm1");
                    let _ = writeln!(out, "{pad2}have hmi2 := {msg_hyp} n1 n2{a2_call} hm2");
                    let _ = writeln!(out, "{pad2}have hn1 := hNode n1; have hn2 := hNode n2");
                    if !all_hyps.is_empty() {
                        let _ = writeln!(out, "{pad2}clear {}", all_hyps.join(" "));
                    }
                    let _ = writeln!(out, "{pad2}first | (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff]; (try omega); done) | (");
                    let _ = writeln!(out, "{pad2}  dsimp only [NodeInv] at hn1");
                    if has_cps {
                        let _ = writeln!(out, "{pad2}  split at hn1");
                    }
                    let _ = writeln!(out, "{pad2}  repeat (any_goals rcases hn1 with hn1 | hn1)");
                    let _ = writeln!(
                        out,
                        "{pad2}  all_goals (try (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff]; (try omega); done))"
                    );
                    let _ = writeln!(out, "{pad2}  all_goals (");
                    let _ = writeln!(out, "{pad2}    dsimp only [NodeInv] at hn2");
                    if has_cps {
                        let _ = writeln!(out, "{pad2}    split at hn2");
                    }
                    let _ = writeln!(out, "{pad2}    repeat (any_goals rcases hn2 with hn2 | hn2)");
                    let _ = writeln!(
                        out,
                        "{pad2}    all_goals (first | (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff]; (try omega); done) | grind)"
                    );
                    let _ = writeln!(out, "{pad2}  )");
                    let _ = writeln!(out, "{pad2})");
                } else {
                    let _ = writeln!(out, "{pad}have hn1 := hNode n1; have hn2 := hNode n2");
                    if !all_hyps.is_empty() {
                        let _ = writeln!(out, "{pad}clear {}", all_hyps.join(" "));
                    }
                    let _ = writeln!(out, "{pad}dsimp only [NodeInv] at hn1");
                    if has_cps {
                        let _ = writeln!(out, "{pad}split at hn1");
                    }
                    let _ = writeln!(out, "{pad}repeat (any_goals rcases hn1 with hn1 | hn1)");
                    let _ = writeln!(
                        out,
                        "{pad}all_goals (try (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff]; (try omega); done))"
                    );
                    let _ = writeln!(out, "{pad}all_goals (");
                    let _ = writeln!(out, "{pad}  dsimp only [NodeInv] at hn2");
                    if has_cps {
                        let _ = writeln!(out, "{pad}  split at hn2");
                    }
                    let _ = writeln!(out, "{pad}  repeat (any_goals rcases hn2 with hn2 | hn2)");
                    let _ = writeln!(
                        out,
                        "{pad}  all_goals (first | (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff]; (try omega); done) | grind)"
                    );
                    let _ = writeln!(out, "{pad})");
                }
            }
            ClusterInvariantKind::QuorumSupport {
                guard, min_nodes, ..
            } => {
                let _ = writeln!(
                    out,
                    "{pad}intro __n{} hg",
                    if has_crash { " hc" } else { "" }
                );
                if *min_nodes == 0 {
                    let _ = writeln!(out, "{pad}trivial");
                } else if *min_nodes == 1 {
                    let _ = writeln!(out, "{pad}refine ⟨__n, ?_⟩");
                    let _ = writeln!(out, "{pad}have hn := hNode __n");
                    emit_expand_hn_and_solve(out, pad, "hn", has_cps, false, false, &all_hyps);
                } else if *min_nodes == 2 {
                    if let Some(bk) =
                        find_backing_implied_by_pred(ir, guard, mined_backings, hint_states)
                    {
                        let fid = lean_ident(&bk.field_name);
                        let _ = writeln!(
                            out,
                            "{pad}have hb : (c.nodes __n).state.{fid} = {} := by",
                            bk.value_lit
                        );
                        let _ = writeln!(out, "{pad}  have hn := hNode __n");
                        emit_expand_hn_and_solve(
                            out,
                            &format!("{pad}  "),
                            "hn",
                            has_cps,
                            false,
                            false,
                            &all_hyps,
                        );
                        let _ = writeln!(
                            out,
                            "{pad}obtain ⟨__p, hpn, hbm⟩ := {} __n hb",
                            bk.hyp_name
                        );
                        let _ = writeln!(out, "{pad}refine ⟨__n, __p, hpn.symm, ?_, ?_⟩");
                        let _ = writeln!(out, "{pad}· have hn := hNode __n");
                        emit_expand_hn_and_solve(
                            out,
                            &format!("{pad}  "),
                            "hn",
                            has_cps,
                            false,
                            false,
                            &all_hyps,
                        );
                        let _ = writeln!(out, "{pad}· repeat (any_goals rcases hbm with hbm | hbm)");
                        for it in &bk.items {
                            let rt = &routed_targets[it.route_idx];
                            let msg_hyp = format!("hMsg_{}", lean_ident(&rt.flow_name));
                            let (acall, aunpack) = unpack_backing_item_args(it, "p");
                            let sp = if bk.items.len() > 1 {
                                let _ = writeln!(out, "{pad}  ·");
                                format!("{pad}    ")
                            } else {
                                format!("{pad}  ")
                            };
                            if !aunpack.is_empty() {
                                let _ = writeln!(out, "{sp}{aunpack}");
                            }
                            let _ = writeln!(out, "{sp}have hmi := {msg_hyp} __p __n{acall} hbm");
                            let _ = writeln!(out, "{sp}have hp := hNode __p");
                            emit_expand_hn_and_solve(
                                out,
                                &sp,
                                "hp",
                                has_cps,
                                false,
                                false,
                                &all_hyps,
                            );
                        }
                    } else {
                        let _ = writeln!(out, "{pad}have hn := hNode __n");
                        emit_expand_hn_and_solve(out, pad, "hn", has_cps, false, false, &all_hyps);
                    }
                } else {
                    let _ = writeln!(out, "{pad}have hn := hNode __n");
                    emit_expand_hn_and_solve(out, pad, "hn", has_cps, false, false, &all_hyps);
                }
            }
        }
    }
    let _ = writeln!(out);
}

fn find_backing_implied_by_pred<'a>(
    ir: &IrModule,
    pred: &Expr,
    mined_backings: &'a [MinedBackingInv],
    hint_states: &[HintClusterState],
) -> Option<&'a MinedBackingInv> {
    let empty = BTreeMap::new();
    let mut best: Option<&'a MinedBackingInv> = None;
    for bk in mined_backings {
        let mut saw_pred = false;
        let mut always_implies = true;
        for st in hint_states {
            for (ni, node) in st.nodes.iter().enumerate() {
                if st.crashed[ni] {
                    continue;
                }
                if eval_expr(pred, ir, &node.fields, &empty, Some(&TypeExpr::Bool))
                    == Ok(Value::Bool(true))
                {
                    saw_pred = true;
                    if node.fields.get(&bk.field_name) != Some(&bk.value_raw) {
                        always_implies = false;
                        break;
                    }
                }
            }
            if !always_implies {
                break;
            }
        }
        if saw_pred && always_implies {
            // Prefer single-route backing over multi-route backing
            if best.is_none() || (bk.items.len() == 1 && best.unwrap().items.len() > 1) {
                best = Some(bk);
            }
        }
    }
    best
}

fn unpack_backing_item_args(it: &BackingRouteItem, tag: &str) -> (String, String) {
    let mut call = String::new();
    let mut ex_vars = Vec::new();
    let mut ex_conds = Vec::new();
    for (ai, aa) in it.abs_args.iter().enumerate() {
        match aa {
            AbsArgVal::Exact(lit) => {
                let _ = write!(call, " ({lit})");
            }
            AbsArgVal::GeNat(_) => {
                let vn = format!("__ua_{tag}_{ai}");
                ex_vars.push(vn.clone());
                ex_conds.push(format!("__uc_{tag}_{ai}"));
                let _ = write!(call, " {vn}");
            }
            AbsArgVal::Any => {
                let vn = format!("__ua_{tag}_{ai}");
                ex_vars.push(vn.clone());
                let _ = write!(call, " {vn}");
            }
        }
    }
    if ex_vars.is_empty() {
        (call, String::new())
    } else {
        let mut pat = ex_vars;
        pat.extend(ex_conds);
        let hyp = if tag == "p" {
            "hbm".to_string()
        } else {
            format!("hm{tag}")
        };
        pat.push(hyp.clone());
        (call, format!("rcases {hyp} with ⟨{}⟩", pat.join(", ")))
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_step_preserves_ind_proof(
    out: &mut String,
    param_mode: bool,
    durable_set: &BTreeSet<String>,
    has_cps: bool,
    step_ctors: &[ClusterStepCtor],
    conjuncts: &[IndConjunct],
    routed_targets: &[RoutedTarget],
    mined_msgs: &[MinedMsgInv],
    mined_pending_excls: &[MinedPendingExcl],
    mined_backings: &[MinedBackingInv],
) {
    if param_mode {
        let _ = writeln!(
            out,
            "theorem step_preserves_ind {{N : Nat}} : ∀ c c' : ClusterState N, IndInv c → Step c c' → IndInv c' := by"
        );
    } else {
        let _ = writeln!(
            out,
            "theorem step_preserves_ind : ∀ c c', IndInv c → Step c c' → IndInv c' := by"
        );
    }
    let _ = writeln!(out, "  intro c c' hinv hstep");
    let _ = writeln!(out, "  dsimp only [IndInv] at hinv ⊢");
    emit_rcases_ind(out, "  ", conjuncts);
    let _ = writeln!(out, "  cases hstep with");

    let all_hyps = ind_hyp_names(conjuncts);
    let clear_all = all_hyps.join(" ");

    for sc in step_ctors {
        let mut pat_names: Vec<&str> = sc.binders.iter().map(|(n, _)| n.as_str()).collect();
        pat_names.extend(sc.premises.iter().map(|(h, _)| h.as_str()));
        if pat_names.is_empty() {
            let _ = writeln!(out, "  | {} =>", sc.name);
        } else {
            let _ = writeln!(out, "  | {} {} =>", sc.name, pat_names.join(" "));
        }

        if matches!(sc.kind, StepKind::NetPartition | StepKind::NetHeal) {
            if all_hyps.len() == 1 {
                let _ = writeln!(out, "    exact {}", all_hyps[0]);
            } else {
                let _ = writeln!(out, "    exact ⟨{}⟩", all_hyps.join(", "));
            }
            continue;
        }

        let actor = sc.actor_var.as_deref().unwrap_or("__n");
        let has_hframe = sc.premises.iter().any(|(h, _)| h == "hframe");
        let state_unchanged = sc.updated_fields.is_empty() && !sc.resets_volatile;
        let sent_mod_route: Option<usize> = match &sc.kind {
            StepKind::RoutedCheckpointSend { route_idx, .. } => Some(*route_idx),
            _ => None,
        };

        emit_refine_conj(out, "    ", conjuncts.len());
        let bul = if conjuncts.len() > 1 { "    · " } else { "    " };
        let pad = if conjuncts.len() > 1 { "      " } else { "    " };

        for cj in conjuncts {
            match cj {
                IndConjunct::NodeInv => {
                    let _ = writeln!(out, "{bul}intro __k");
                    let _ = writeln!(out, "{pad}try dsimp only");
                    let _ = writeln!(out, "{pad}by_cases hk : __k = {actor}");
                    let _ = writeln!(out, "{pad}· rw [hk]; simp only [updateNode_same]");
                    if let StepKind::Deliver { route_idx, .. } = &sc.kind
                        && mined_msgs.iter().any(|m| m.route_idx == *route_idx)
                    {
                        let rt = &routed_targets[*route_idx];
                        let mhyp = format!("hMsg_{}", lean_ident(&rt.flow_name));
                        let mut pvars = String::new();
                        for (bn, _) in sc.binders.iter().skip(2) {
                            let _ = write!(pvars, " {bn}");
                        }
                        let _ = writeln!(
                            out,
                            "{pad}  have hmi_del := {mhyp} __src __dst{pvars} hsent"
                        );
                    }
                    let _ = writeln!(out, "{pad}  have hn := hNode {actor}");
                    emit_expand_hn_and_solve(
                        out,
                        &format!("{pad}  "),
                        "hn",
                        has_cps,
                        has_hframe,
                        true,
                        &all_hyps,
                    );
                    let _ = writeln!(
                        out,
                        "{pad}· rw [updateNode_other _ _ _ _ hk]; exact hNode __k"
                    );
                }

                IndConjunct::MsgInv {
                    route_idx,
                    def_name,
                    hyp_name,
                } => {
                    let is_empty = mined_msgs
                        .iter()
                        .find(|m| m.route_idx == *route_idx)
                        .is_some_and(|m| m.is_empty);
                    let rt = &routed_targets[*route_idx];
                    let mut mvars = String::from("__ms __md");
                    for ai in 0..rt.param_types.len() {
                        let _ = write!(mvars, " __ma_{ai}");
                    }
                    if sent_mod_route != Some(*route_idx) {
                        if is_empty {
                            let _ = writeln!(out, "{bul}exact {hyp_name}");
                        } else if state_unchanged {
                            let _ = writeln!(out, "{bul}dsimp only [{def_name}]");
                            let _ = writeln!(out, "{pad}intro {mvars} hm");
                            let _ = writeln!(out, "{pad}try dsimp only at hm ⊢");
                            let _ = writeln!(out, "{pad}have hmi := {hyp_name} {mvars} hm");
                            let _ = writeln!(out, "{pad}by_cases hk : __ms = {actor}");
                            let _ = writeln!(
                                out,
                                "{pad}· rw [hk] at hmi ⊢; simp only [updateNode_same]; (try dsimp only); exact hmi"
                            );
                            let _ = writeln!(
                                out,
                                "{pad}· rw [updateNode_other _ _ _ _ hk]; exact hmi"
                            );
                        } else {
                            let _ = writeln!(out, "{bul}dsimp only [{def_name}]");
                            let _ = writeln!(out, "{pad}intro {mvars} hm");
                            let _ = writeln!(out, "{pad}try dsimp only at hm ⊢");
                            let _ = writeln!(out, "{pad}have hmi := {hyp_name} {mvars} hm");
                            let _ = writeln!(out, "{pad}by_cases hk : __ms = {actor}");
                            let _ = writeln!(out, "{pad}· rw [hk] at hmi ⊢; simp only [updateNode_same]");
                            if let StepKind::Deliver {
                                route_idx: del_r, ..
                            } = &sc.kind
                            {
                                let drt = &routed_targets[*del_r];
                                let dmhyp = format!("hMsg_{}", lean_ident(&drt.flow_name));
                                let mut pvars = String::new();
                                for (bn, _) in sc.binders.iter().skip(2) {
                                    let _ = write!(pvars, " {bn}");
                                }
                                let _ = writeln!(
                                    out,
                                    "{pad}  have hmi_del := {dmhyp} __src __dst{pvars} hsent"
                                );
                            }
                            let _ = writeln!(out, "{pad}  have hn := hNode {actor}");
                            emit_expand_hn_and_solve(
                                out,
                                &format!("{pad}  "),
                                "hn",
                                has_cps,
                                has_hframe,
                                false,
                                &all_hyps,
                            );
                            let _ = writeln!(
                                out,
                                "{pad}· rw [updateNode_other _ _ _ _ hk]; exact hmi"
                            );
                        }
                    } else {
                        let _ = writeln!(out, "{bul}dsimp only [{def_name}]");
                        let _ = writeln!(out, "{pad}intro {mvars} hm");
                        let _ = writeln!(out, "{pad}try dsimp only at hm ⊢");
                        let _ = writeln!(out, "{pad}rcases hm with hm_old | hnew");
                        if is_empty {
                            let _ = writeln!(out, "{pad}· exact {hyp_name} {mvars} hm_old");
                        } else if state_unchanged {
                            let _ = writeln!(out, "{pad}· have hmi := {hyp_name} {mvars} hm_old");
                            let _ = writeln!(out, "{pad}  by_cases hk : __ms = {actor}");
                            let _ = writeln!(
                                out,
                                "{pad}  · rw [hk] at hmi ⊢; simp only [updateNode_same]; (try dsimp only); exact hmi"
                            );
                            let _ = writeln!(
                                out,
                                "{pad}  · rw [updateNode_other _ _ _ _ hk]; exact hmi"
                            );
                        } else {
                            let _ = writeln!(out, "{pad}· have hmi := {hyp_name} {mvars} hm_old");
                            let _ = writeln!(out, "{pad}  by_cases hk : __ms = {actor}");
                            let _ = writeln!(
                                out,
                                "{pad}  · rw [hk] at hmi ⊢; simp only [updateNode_same]"
                            );
                            let _ = writeln!(out, "{pad}    have hn := hNode {actor}");
                            emit_expand_hn_and_solve(
                                out,
                                &format!("{pad}    "),
                                "hn",
                                has_cps,
                                has_hframe,
                                false,
                                &all_hyps,
                            );
                            let _ = writeln!(
                                out,
                                "{pad}  · rw [updateNode_other _ _ _ _ hk]; exact hmi"
                            );
                        }
                        let _ = writeln!(out, "{pad}· rw [hnew.1]; simp only [updateNode_same]");
                        let _ = writeln!(out, "{pad}  have hn := hNode {actor}");
                        emit_expand_hn_and_solve(
                            out,
                            &format!("{pad}  "),
                            "hn",
                            has_cps,
                            has_hframe,
                            false,
                            &all_hyps,
                        );
                    }
                }

                IndConjunct::SenderUnique {
                    route_idx,
                    def_name,
                    hyp_name,
                } => {
                    if sent_mod_route != Some(*route_idx) {
                        let _ = writeln!(out, "{bul}exact {hyp_name}");
                    } else if let StepKind::RoutedCheckpointSend {
                        cp_label,
                        delivery,
                        live_local_names,
                        parg_names,
                        ..
                    } = &sc.kind
                    {
                        let rt = &routed_targets[*route_idx];
                        let mut mvars = String::from("__ms __md1 __md2");
                        for ai in 0..rt.param_types.len() {
                            let _ = write!(mvars, " __ma_{ai}");
                        }
                        let matching_pe = mined_pending_excls
                            .iter()
                            .find(|pe| pe.route_idx == *route_idx && pe.cp_label == *cp_label);

                        let _ = writeln!(out, "{bul}dsimp only [{def_name}]");
                        let _ = writeln!(out, "{pad}intro {mvars} hm1 hm2");
                        let _ = writeln!(out, "{pad}try dsimp only at hm1 hm2");
                        let _ = writeln!(
                            out,
                            "{pad}rcases hm1 with hm1 | hnew1 <;> rcases hm2 with hm2 | hnew2"
                        );
                        let _ = writeln!(out, "{pad}· exact {hyp_name} {mvars} hm1 hm2");

                        if let Some(pe) = matching_pe
                            && matches!(delivery, RouteDelivery::Reply | RouteDelivery::Unicast)
                        {
                            let mut h_eq_names = vec!["hns".to_string(), "hnd".to_string()];
                            let mut rw_list = vec!["hns".to_string()];
                            for ai in 0..parg_names.len() {
                                let an = format!("hna_{ai}");
                                h_eq_names.push(an.clone());
                                rw_list.push(an);
                            }
                            let eq_pat = format!("⟨{}⟩", h_eq_names.join(", "));
                            let rw_str = rw_list.join(", ");
                            let mut extra_args = String::new();
                            for ln in live_local_names {
                                let _ = write!(extra_args, " {ln}");
                            }
                            for pn in parg_names {
                                let _ = write!(extra_args, " {pn}");
                            }
                            let _ = writeln!(out, "{pad}· rcases hnew2 with {eq_pat}");
                            let _ = writeln!(out, "{pad}  rw [{rw_str}] at hm1; rw [hnd]");
                            match pe.kind {
                                PendingExclKind::ReplySameTarget => {
                                    let _ = writeln!(
                                        out,
                                        "{pad}  exact ({} __n __target __md1{extra_args} hframe hreply hm1).symm",
                                        pe.hyp_name
                                    );
                                }
                                PendingExclKind::UnicastForbid => {
                                    let _ = writeln!(
                                        out,
                                        "{pad}  exact False.elim ({} __n __md1{extra_args} hframe hm1)",
                                        pe.hyp_name
                                    );
                                }
                            }
                            let _ = writeln!(out, "{pad}· rcases hnew1 with {eq_pat}");
                            let _ = writeln!(out, "{pad}  rw [{rw_str}] at hm2; rw [hnd]");
                            match pe.kind {
                                PendingExclKind::ReplySameTarget => {
                                    let _ = writeln!(
                                        out,
                                        "{pad}  exact {} __n __target __md2{extra_args} hframe hreply hm2",
                                        pe.hyp_name
                                    );
                                }
                                PendingExclKind::UnicastForbid => {
                                    let _ = writeln!(
                                        out,
                                        "{pad}  exact False.elim ({} __n __md2{extra_args} hframe hm2)",
                                        pe.hyp_name
                                    );
                                }
                            }
                            let d_pat = if parg_names.is_empty() {
                                "⟨_, hd1⟩"
                            } else {
                                "⟨_, hd1, _⟩"
                            };
                            let d_pat2 = if parg_names.is_empty() {
                                "⟨_, hd2⟩"
                            } else {
                                "⟨_, hd2, _⟩"
                            };
                            let _ = writeln!(
                                out,
                                "{pad}· rcases hnew1 with {d_pat}; rcases hnew2 with {d_pat2}; rw [hd1, hd2]"
                            );
                        } else {
                            let _ = writeln!(out, "{pad}· clear {clear_all}; grind");
                            let _ = writeln!(out, "{pad}· clear {clear_all}; grind");
                            let _ = writeln!(out, "{pad}· clear {clear_all}; grind");
                        }
                    } else {
                        let _ = writeln!(out, "{bul}clear {clear_all}; grind");
                    }
                }

                IndConjunct::PendingExcl {
                    excl_idx,
                    def_name,
                    hyp_name,
                } => {
                    let pe = &mined_pending_excls[*excl_idx];
                    let mut pvars = match pe.kind {
                        PendingExclKind::ReplySameTarget => String::from("__ms __md1 __md2"),
                        PendingExclKind::UnicastForbid => String::from("__ms __md2"),
                    };
                    let mut tail_vars = String::new();
                    for li in 0..pe.live_locals.len() {
                        let _ = write!(pvars, " __pl_{li}");
                        let _ = write!(tail_vars, " __pl_{li}");
                    }
                    for ai in 0..pe.parg_types.len() {
                        let _ = write!(pvars, " __pa_{ai}");
                        let _ = write!(tail_vars, " __pa_{ai}");
                    }
                    let dst_frame_of_step = match &sc.kind {
                        StepKind::NodeCrash => Some("Idle"),
                        StepKind::NodeRestart | StepKind::ClockDrift => None,
                        StepKind::LocalFlow { dst_frame }
                        | StepKind::Deliver { dst_frame, .. }
                        | StepKind::LocalCheckpoint { dst_frame }
                        | StepKind::RoutedCheckpointNoSend { dst_frame }
                        | StepKind::RoutedCheckpointSend { dst_frame, .. } => {
                            Some(dst_frame.as_str())
                        }
                        StepKind::NetPartition | StepKind::NetHeal => None,
                    };
                    let sent_this_route = sent_mod_route == Some(pe.route_idx);

                    if dst_frame_of_step.is_none() && !sent_this_route {
                        let _ = writeln!(out, "{bul}dsimp only [{def_name}]");
                        match pe.kind {
                            PendingExclKind::ReplySameTarget => {
                                let _ = writeln!(out, "{pad}intro {pvars} hf hr hm");
                                let _ = writeln!(out, "{pad}try dsimp only at hf hr hm");
                                let _ = writeln!(out, "{pad}by_cases hk : __ms = {actor}");
                                let _ = writeln!(
                                    out,
                                    "{pad}· rw [hk] at hf hr hm; simp only [updateNode_same] at hf hr; (try dsimp only at hf hr); exact {hyp_name} {actor} __md1 __md2{tail_vars} hf hr hm"
                                );
                                let _ = writeln!(
                                    out,
                                    "{pad}· rw [updateNode_other _ _ _ _ hk] at hf hr; exact {hyp_name} __ms __md1 __md2{tail_vars} hf hr hm"
                                );
                            }
                            PendingExclKind::UnicastForbid => {
                                let _ = writeln!(out, "{pad}intro {pvars} hf hm");
                                let _ = writeln!(out, "{pad}try dsimp only at hf hm");
                                let _ = writeln!(out, "{pad}by_cases hk : __ms = {actor}");
                                let _ = writeln!(
                                    out,
                                    "{pad}· rw [hk] at hf hm; simp only [updateNode_same] at hf; (try dsimp only at hf); exact {hyp_name} {actor} __md2{tail_vars} hf hm"
                                );
                                let _ = writeln!(
                                    out,
                                    "{pad}· rw [updateNode_other _ _ _ _ hk] at hf; exact {hyp_name} __ms __md2{tail_vars} hf hm"
                                );
                            }
                        }
                    } else {
                        let _ = writeln!(out, "{bul}dsimp only [{def_name}]");
                        match pe.kind {
                            PendingExclKind::ReplySameTarget => {
                                let _ = writeln!(out, "{pad}intro {pvars} hf hr hm");
                                let _ = writeln!(out, "{pad}try dsimp only at hf hr hm");
                            }
                            PendingExclKind::UnicastForbid => {
                                let _ = writeln!(out, "{pad}intro {pvars} hf hm");
                                let _ = writeln!(out, "{pad}try dsimp only at hf hm");
                            }
                        }
                        let _ = writeln!(out, "{pad}by_cases hk : __ms = {actor}");
                        let _ = writeln!(
                            out,
                            "{pad}· rw [hk] at hf{} hm; simp only [updateNode_same] at hf{}; try dsimp only at hf{}",
                            if pe.kind == PendingExclKind::ReplySameTarget {
                                " hr"
                            } else {
                                ""
                            },
                            if pe.kind == PendingExclKind::ReplySameTarget {
                                " hr"
                            } else {
                                ""
                            },
                            if pe.kind == PendingExclKind::ReplySameTarget {
                                " hr"
                            } else {
                                ""
                            }
                        );
                        if dst_frame_of_step.is_some_and(|df| df != pe.cp_label) {
                            let _ = writeln!(out, "{pad}  cases hf");
                        } else if sent_this_route {
                            let _ = writeln!(out, "{pad}  rcases hm with hm | hnew");
                            let _ = writeln!(out, "{pad}  · have hn := hNode {actor}");
                            emit_expand_hn_and_solve(
                                out,
                                &format!("{pad}    "),
                                "hn",
                                has_cps,
                                has_hframe,
                                false,
                                &all_hyps,
                            );
                            let _ = writeln!(out, "{pad}  · clear {clear_all}; grind");
                        } else {
                            let rt = &routed_targets[pe.route_idx];
                            let mhyp = format!("hMsg_{}", lean_ident(&rt.flow_name));
                            let mut pa_call = String::new();
                            for ai in 0..pe.parg_types.len() {
                                let _ = write!(pa_call, " __pa_{ai}");
                            }
                            let _ = writeln!(
                                out,
                                "{pad}  have hmi_pe := {mhyp} {actor} __md2{pa_call} hm"
                            );
                            let _ = writeln!(out, "{pad}  have hn := hNode {actor}");
                            emit_expand_hn_and_solve(
                                out,
                                &format!("{pad}  "),
                                "hn",
                                has_cps,
                                has_hframe,
                                false,
                                &all_hyps,
                            );
                        }
                        match pe.kind {
                            PendingExclKind::ReplySameTarget => {
                                let _ = writeln!(
                                    out,
                                    "{pad}· rw [updateNode_other _ _ _ _ hk] at hf hr"
                                );
                                if sent_this_route {
                                    let _ = writeln!(out, "{pad}  rcases hm with hm_old | hnew");
                                    let _ = writeln!(
                                        out,
                                        "{pad}  · exact {hyp_name} __ms __md1 __md2{tail_vars} hf hr hm_old"
                                    );
                                    let _ = writeln!(out, "{pad}  · exact False.elim (hk hnew.1)");
                                } else {
                                    let _ = writeln!(
                                        out,
                                        "{pad}  exact {hyp_name} __ms __md1 __md2{tail_vars} hf hr hm"
                                    );
                                }
                            }
                            PendingExclKind::UnicastForbid => {
                                let _ = writeln!(
                                    out,
                                    "{pad}· rw [updateNode_other _ _ _ _ hk] at hf"
                                );
                                if sent_this_route {
                                    let _ = writeln!(out, "{pad}  rcases hm with hm_old | hnew");
                                    let _ = writeln!(
                                        out,
                                        "{pad}  · exact {hyp_name} __ms __md2{tail_vars} hf hm_old"
                                    );
                                    let _ = writeln!(out, "{pad}  · exact False.elim (hk hnew.1)");
                                } else {
                                    let _ = writeln!(
                                        out,
                                        "{pad}  exact {hyp_name} __ms __md2{tail_vars} hf hm"
                                    );
                                }
                            }
                        }
                    }
                }

                IndConjunct::Backing {
                    back_idx,
                    def_name,
                    hyp_name,
                } => {
                    let bk = &mined_backings[*back_idx];
                    let mod_affects_bk = sent_mod_route
                        .is_some_and(|mr| bk.items.iter().any(|it| it.route_idx == mr));
                    let _ = writeln!(out, "{bul}dsimp only [{def_name}]");
                    let _ = writeln!(out, "{pad}intro __k hkv");
                    let _ = writeln!(out, "{pad}try dsimp only at hkv ⊢");
                    let _ = writeln!(out, "{pad}by_cases hk : __k = {actor}");

                    let _ = writeln!(
                        out,
                        "{pad}· rw [hk] at hkv ⊢; simp only [updateNode_same] at hkv; try dsimp only at hkv"
                    );
                    if sc.resets_volatile && !durable_set.contains(&bk.field_name) {
                        let _ = writeln!(out, "{pad}  simp [initialState] at hkv");
                    } else if let StepKind::Deliver { route_idx, .. } = &sc.kind
                        && bk.items.iter().any(|it| it.route_idx == *route_idx)
                    {
                        let rt = &routed_targets[*route_idx];
                        let mhyp = format!("hMsg_{}", lean_ident(&rt.flow_name));
                        let mut pvars = String::new();
                        for (bn, _) in sc.binders.iter().skip(2) {
                            let _ = write!(pvars, " {bn}");
                        }
                        let _ = writeln!(
                            out,
                            "{pad}  have hmi_del := {mhyp} __src __dst{pvars} hsent"
                        );
                        let _ = writeln!(out, "{pad}  clear {clear_all}");
                        let _ = writeln!(out, "{pad}  refine ⟨__src, hmi_del.1, ?_⟩");
                        let _ = writeln!(
                            out,
                            "{pad}  first | (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff]; (try omega); done) | grind"
                        );
                    } else if !sc.updated_fields.contains_key(&bk.field_name) {
                        if !mod_affects_bk {
                            let _ = writeln!(out, "{pad}  exact {hyp_name} {actor} hkv");
                        } else {
                            let _ = writeln!(
                                out,
                                "{pad}  obtain ⟨__p, hpk, hbm⟩ := {hyp_name} {actor} hkv"
                            );
                            let _ = writeln!(out, "{pad}  clear {clear_all}");
                            let _ = writeln!(out, "{pad}  refine ⟨__p, hpk, ?_⟩; grind");
                        }
                    } else {
                        let _ = writeln!(out, "{pad}  have hprev := {hyp_name} {actor}");
                        let _ = writeln!(out, "{pad}  clear {clear_all}");
                        let _ = writeln!(
                            out,
                            "{pad}  first | (simp_all [-Option.isSome_eq_false_iff, -Option.isNone_eq_false_iff]; done) | grind"
                        );
                    }

                    let _ = writeln!(
                        out,
                        "{pad}· rw [updateNode_other _ _ _ _ hk] at hkv"
                    );
                    if !mod_affects_bk {
                        let _ = writeln!(out, "{pad}  exact {hyp_name} __k hkv");
                    } else {
                        let _ = writeln!(
                            out,
                            "{pad}  obtain ⟨__p, hpk, hbm⟩ := {hyp_name} __k hkv"
                        );
                        let _ = writeln!(out, "{pad}  clear {clear_all}");
                        let _ = writeln!(out, "{pad}  refine ⟨__p, hpk, ?_⟩; grind");
                    }
                }
            }
        }
    }
    let _ = writeln!(out);
}

fn emit_cluster_monotonic_theorems(
    out: &mut String,
    ir: &IrModule,
    param_mode: bool,
    has_cps: bool,
    step_ctors: &[ClusterStepCtor],
    conjuncts: &[IndConjunct],
    routed_targets: &[RoutedTarget],
) {
    let all_hyps = ind_hyp_names(conjuncts);
    for f in &ir.fields {
        if !f.monotonic || f.ty != TypeExpr::U64 {
            continue;
        }
        let fid = lean_ident(&f.name);
        if param_mode {
            let _ = writeln!(
                out,
                "theorem unbounded_param_calm_monotonic_{fid} :\n\
                 \x20   ∀ (N : Nat) (c c' : ClusterState N), Reachable c → Step c c' → ∀ n : Fin N, (c.nodes n).state.{fid} ≤ (c'.nodes n).state.{fid} := by"
            );
            let _ = writeln!(out, "  intro N c c' hreach hstep n");
        } else {
            let _ = writeln!(
                out,
                "theorem unbounded_calm_monotonic_{fid} :\n\
                 \x20   ∀ c c', Reachable c → Step c c' → ∀ n : NodeId, (c.nodes n).state.{fid} ≤ (c'.nodes n).state.{fid} := by"
            );
            let _ = writeln!(out, "  intro c c' hreach hstep n");
        }
        let _ = writeln!(out, "  have hinv := reachable_ind c hreach");
        let _ = writeln!(out, "  dsimp only [IndInv] at hinv");
        emit_rcases_ind(out, "  ", conjuncts);
        let _ = writeln!(out, "  cases hstep with");
        for sc in step_ctors {
            let mut pat_names: Vec<&str> = sc.binders.iter().map(|(n, _)| n.as_str()).collect();
            pat_names.extend(sc.premises.iter().map(|(h, _)| h.as_str()));
            if pat_names.is_empty() {
                let _ = writeln!(out, "  | {} =>", sc.name);
            } else {
                let _ = writeln!(out, "  | {} {} =>", sc.name, pat_names.join(" "));
            }
            let Some(actor) = &sc.actor_var else {
                let _ = writeln!(out, "    exact Nat.le_refl _");
                continue;
            };
            if !sc.updated_fields.contains_key(&f.name) {
                let _ = writeln!(out, "    try dsimp only");
                let _ = writeln!(out, "    by_cases hk : n = {actor}");
                let _ = writeln!(
                    out,
                    "    · rw [hk]; simp only [updateNode_same]; (try dsimp only); exact Nat.le_refl _"
                );
                let _ = writeln!(
                    out,
                    "    · rw [updateNode_other _ _ _ _ hk]; exact Nat.le_refl _"
                );
                continue;
            }
            let has_hframe = sc.premises.iter().any(|(h, _)| h == "hframe");
            let _ = writeln!(out, "    try dsimp only");
            let _ = writeln!(out, "    by_cases hk : n = {actor}");
            let _ = writeln!(out, "    · rw [hk]; simp only [updateNode_same]; try dsimp only");
            if let StepKind::Deliver { route_idx, .. } = &sc.kind {
                let rt = &routed_targets[*route_idx];
                let mhyp = format!("hMsg_{}", lean_ident(&rt.flow_name));
                let mut pvars = String::new();
                for (bn, _) in sc.binders.iter().skip(2) {
                    let _ = write!(pvars, " {bn}");
                }
                let _ = writeln!(
                    out,
                    "      have hmi_del := {mhyp} __src __dst{pvars} hsent"
                );
            }
            let _ = writeln!(out, "      have hn := hNode {actor}");
            emit_expand_hn_and_solve(
                out,
                "      ",
                "hn",
                has_cps,
                has_hframe,
                false,
                &all_hyps,
            );
            let _ = writeln!(
                out,
                "    · rw [updateNode_other _ _ _ _ hk]; exact Nat.le_refl _"
            );
        }
        let _ = writeln!(out);
    }
}
