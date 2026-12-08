//! Emerson-Kahlon Parameterized Cutoff Static Certifier (`INV-ILVM-42`, CAV 2000).
//!
//! 100% pure, zero-I/O, zero-external-dependency, deterministic, `#![forbid(unsafe_code)]`.
//!
//! Statically analyzes `cluster N` specifications (`ClusterDecl` + `IrModule`) to determine
//! whether small-scope model checking at `N = cutoff` formally implies safety `∀ N ≥ cutoff`
//! (zero new core syntax), OR honestly fails closed when threshold/majority-quorum counting
//! requires a constructive parameterized `∀ N : Nat` Lean 4 proof (`--emit-lean-param`).

use std::collections::BTreeSet;
use std::fmt::Write;

use crate::ast::{
    BinOp, ClusterInvariantKind, Expr, RouteDelivery, TypeExpr,
};
use crate::checker::json_esc;
use crate::emit::lean_cluster_param::is_raft_majority_quorum_eligible;
use crate::ir::{IrAction, IrModule};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CutoffClass {
    /// All cluster properties are 1-indexed `AllNodes` local safety over symmetric routes with
    /// no threshold counting: safety at `N = 2` certifies `∀ N ≥ 2`.
    BroadcastLocal,
    /// Contains pairwise (`AtMostOne` / `Agreement`) or fixed-witness (`QuorumSupport`) invariants
    /// over disjunctive/symmetric broadcast/unicast guards with no majority-quorum threshold:
    /// safety at `N = cutoff` certifies `∀ N ≥ cutoff`.
    PairwiseDisjunctive,
    /// Protocol relies on threshold vote/quorum counting (e.g., `votes >= K`, Raft majority
    /// intersection): NO constant cutoff exists — must be discharged via Pillar 8a
    /// (`ilvm cluster-check --emit-lean-param`) for constructive `∀ N : Nat` Lean 4 proof.
    QuorumParametricNoConstantCutoff,
}

impl CutoffClass {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::BroadcastLocal => "BROADCAST_LOCAL_CUTOFF",
            Self::PairwiseDisjunctive => "PAIRWISE_DISJUNCTIVE_CUTOFF",
            Self::QuorumParametricNoConstantCutoff => "QUORUM_PARAMETRIC_NO_CONSTANT_CUTOFF",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CutoffCertificate {
    pub module_name: String,
    pub configured_nodes: usize,
    pub class: CutoffClass,
    /// Certified constant cutoff `c` such that safety for `N = c` implies `∀ N ≥ c`.
    /// `None` when `class == QuorumParametricNoConstantCutoff`.
    pub certified_cutoff_n: Option<usize>,
    /// True iff a constant cutoff exists AND `configured_nodes >= c`.
    pub certified_for_all_n: bool,
    pub has_broadcast: bool,
    pub has_unicast: bool,
    pub has_reply: bool,
    pub has_threshold_counting: bool,
    pub max_quorum_support_k: usize,
    pub reasons: Vec<String>,
    pub recommendation: String,
}

/// Statically analyze a `cluster` `IrModule` for Emerson-Kahlon parameterized cutoff conditions.
pub fn analyze_cluster_cutoff(ir: &IrModule) -> Option<CutoffCertificate> {
    let cluster = ir.cluster.as_ref()?;

    let mut has_broadcast = false;
    let mut has_unicast = false;
    let mut has_reply = false;
    for r in &cluster.routes {
        match r.delivery {
            RouteDelivery::Broadcast => has_broadcast = true,
            RouteDelivery::Unicast => has_unicast = true,
            RouteDelivery::Reply => has_reply = true,
        }
    }

    let mut has_pairwise_inv = false;
    let mut has_at_most_one = false;
    let mut max_quorum_support_k = 0usize;
    for inv in &cluster.invariants {
        match &inv.kind {
            ClusterInvariantKind::AllNodes { .. } => {}
            ClusterInvariantKind::AtMostOne { .. } => {
                has_pairwise_inv = true;
                has_at_most_one = true;
            }
            ClusterInvariantKind::Agreement { .. } => {
                has_pairwise_inv = true;
            }
            ClusterInvariantKind::QuorumSupport { min_nodes, .. } => {
                has_pairwise_inv = true;
                if *min_nodes > max_quorum_support_k {
                    max_quorum_support_k = *min_nodes;
                }
            }
        }
    }

    // Detect threshold/quorum vote counting: a non-monotonic `u64` counter (or any `u64` field
    // incremented inside a routed-target flow and compared via `>=` or `==` against a constant >= 2).
    let routed_targets: BTreeSet<&str> = cluster
        .routes
        .iter()
        .map(|r| r.target_flow.as_str())
        .collect();
    let u64_fields: BTreeSet<&str> = ir
        .fields
        .iter()
        .filter(|f| f.ty == TypeExpr::U64)
        .map(|f| f.name.as_str())
        .collect();

    let mut incremented_on_recv: BTreeSet<String> = BTreeSet::new();
    for flow in &ir.flows {
        if routed_targets.contains(flow.name.as_str()) {
            collect_incremented_u64_fields(&flow.start, &u64_fields, &mut incremented_on_recv);
            for cp in &flow.checkpoints {
                collect_incremented_u64_fields(&cp.on_ok, &u64_fields, &mut incremented_on_recv);
                collect_incremented_u64_fields(
                    &cp.on_rejected,
                    &u64_fields,
                    &mut incremented_on_recv,
                );
                collect_incremented_u64_fields(
                    &cp.on_ambiguous,
                    &u64_fields,
                    &mut incremented_on_recv,
                );
            }
        }
    }

    let mut threshold_fields: BTreeSet<String> = BTreeSet::new();
    for flow in &ir.flows {
        if let Some(req) = &flow.requires {
            collect_threshold_compared_fields(req, &incremented_on_recv, &mut threshold_fields);
        }
        collect_threshold_in_actions(&flow.start, &incremented_on_recv, &mut threshold_fields);
        for cp in &flow.checkpoints {
            collect_threshold_in_actions(&cp.on_ok, &incremented_on_recv, &mut threshold_fields);
            collect_threshold_in_actions(
                &cp.on_rejected,
                &incremented_on_recv,
                &mut threshold_fields,
            );
            collect_threshold_in_actions(
                &cp.on_ambiguous,
                &incremented_on_recv,
                &mut threshold_fields,
            );
        }
    }

    let is_raft_quorum = is_raft_majority_quorum_eligible(ir);
    let has_reply_at_most_one = has_at_most_one && has_reply;
    let has_threshold_counting =
        !threshold_fields.is_empty() || max_quorum_support_k >= 2 || is_raft_quorum || has_reply_at_most_one;
    let mut reasons = Vec::new();

    if has_threshold_counting {
        if !threshold_fields.is_empty() {
            let fields_str: Vec<String> = threshold_fields.iter().cloned().collect();
            reasons.push(format!(
                "message-tallying threshold guard detected on field(s): {}",
                fields_str.join(", ")
            ));
        }
        if is_raft_quorum || has_reply_at_most_one {
            reasons.push(
                "AtMostOne with peer-reply grant / Raft election relies on majority quorum intersection (1-peer grant only intersects for N <= 3; arbitrary N requires 2*votes > N)"
                    .to_string(),
            );
        }
        if max_quorum_support_k >= 2 {
            reasons.push(format!(
                "QuorumSupport invariant requires min_nodes={max_quorum_support_k} (majority intersection depends on N)"
            ));
        }
        reasons.push(
            "Emerson-Kahlon constant cutoff does NOT apply soundly to quorum-threshold protocols"
                .to_string(),
        );
        return Some(CutoffCertificate {
            module_name: ir.name.clone(),
            configured_nodes: cluster.node_count,
            class: CutoffClass::QuorumParametricNoConstantCutoff,
            certified_cutoff_n: None,
            certified_for_all_n: false,
            has_broadcast,
            has_unicast,
            has_reply,
            has_threshold_counting: true,
            max_quorum_support_k,
            reasons,
            recommendation: "Discharge arbitrary cluster sizes with constructive ∀ N : Nat Lean 4 proof via `ilvm cluster-check <file.ilvm> --emit-lean-param <dir>`."
                .to_string(),
        });
    }

    if !has_pairwise_inv {
        let cutoff = 2usize;
        let ok = cluster.node_count >= cutoff;
        reasons.push("all cluster invariants are 1-indexed `AllNodes` local safety predicates".to_string());
        reasons.push("zero threshold/majority counting guards across routed message handlers".to_string());
        reasons.push(format!(
            "Emerson-Kahlon broadcast/local cutoff c={cutoff}: verified N >= {cutoff} implies ∀ N >= {cutoff}"
        ));
        return Some(CutoffCertificate {
            module_name: ir.name.clone(),
            configured_nodes: cluster.node_count,
            class: CutoffClass::BroadcastLocal,
            certified_cutoff_n: Some(cutoff),
            certified_for_all_n: ok,
            has_broadcast,
            has_unicast,
            has_reply,
            has_threshold_counting: false,
            max_quorum_support_k,
            reasons,
            recommendation: if ok {
                format!(
                    "Certified ∀ N >= {cutoff} directly from verified N = {} (optionally export Lean 4 via `--emit-lean-param`).",
                    cluster.node_count
                )
            } else {
                format!(
                    "Increase cluster node_count from {} to at least {cutoff} to certify ∀ N >= {cutoff}.",
                    cluster.node_count
                )
            },
        });
    }

    // Pairwise (`AtMostOne` / `Agreement`) without threshold counting -> cutoff c = 3
    // (2 conflicting observers + 1 distinct peer witness/sender).
    let cutoff = 3usize.max(max_quorum_support_k + 1);
    let ok = cluster.node_count >= cutoff;
    reasons.push("pairwise cluster safety (`AtMostOne` / `Agreement`) with disjunctive symmetric guards".to_string());
    reasons.push("zero N-dependent quorum counting guards detected".to_string());
    reasons.push(format!(
        "Emerson-Kahlon pairwise disjunctive cutoff c={cutoff}: verified N >= {cutoff} implies ∀ N >= {cutoff}"
    ));
    Some(CutoffCertificate {
        module_name: ir.name.clone(),
        configured_nodes: cluster.node_count,
        class: CutoffClass::PairwiseDisjunctive,
        certified_cutoff_n: Some(cutoff),
        certified_for_all_n: ok,
        has_broadcast,
        has_unicast,
        has_reply,
        has_threshold_counting: false,
        max_quorum_support_k,
        reasons,
        recommendation: if ok {
            format!(
                "Certified ∀ N >= {cutoff} directly from verified N = {} (and exportable to Lean 4 via `--emit-lean-param`).",
                cluster.node_count
            )
        } else {
            format!(
                "Increase cluster node_count from {} to at least {cutoff} to satisfy pairwise cutoff c={cutoff}.",
                cluster.node_count
            )
        },
    })
}

fn collect_incremented_u64_fields(
    actions: &[IrAction],
    u64_fields: &BTreeSet<&str>,
    out: &mut BTreeSet<String>,
) {
    for act in actions {
        match act {
            IrAction::Assign { field, expr } => {
                if u64_fields.contains(field.as_str()) && expr_increments_field(expr, field) {
                    out.insert(field.clone());
                }
            }
            IrAction::If {
                then_actions,
                else_actions,
                ..
            } => {
                collect_incremented_u64_fields(then_actions, u64_fields, out);
                collect_incremented_u64_fields(else_actions, u64_fields, out);
            }
            _ => {}
        }
    }
}

fn expr_increments_field(expr: &Expr, field: &str) -> bool {
    matches!(
        expr,
        Expr::Binary {
            op: BinOp::Add,
            left,
            ..
        } if matches!(left.as_ref(), Expr::Ident(n) if n == field)
    )
}

fn collect_threshold_in_actions(
    actions: &[IrAction],
    counters: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    for act in actions {
        if let IrAction::If {
            cond,
            then_actions,
            else_actions,
        } = act
        {
            collect_threshold_compared_fields(cond, counters, out);
            collect_threshold_in_actions(then_actions, counters, out);
            collect_threshold_in_actions(else_actions, counters, out);
        }
    }
}

fn collect_threshold_compared_fields(
    expr: &Expr,
    counters: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        Expr::Binary { op, left, right } => {
            if matches!(op, BinOp::Ge | BinOp::Gt | BinOp::Eq) {
                if let (Expr::Ident(name), Expr::U64(k)) = (left.as_ref(), right.as_ref())
                    && counters.contains(name)
                    && *k >= 1
                {
                    out.insert(name.clone());
                }
                if let (Expr::U64(k), Expr::Ident(name)) = (left.as_ref(), right.as_ref())
                    && counters.contains(name)
                    && *k >= 1
                {
                    out.insert(name.clone());
                }
            }
            collect_threshold_compared_fields(left, counters, out);
            collect_threshold_compared_fields(right, counters, out);
        }
        Expr::Unary { expr: inner, .. } => collect_threshold_compared_fields(inner, counters, out),
        _ => {}
    }
}

pub fn format_cutoff_json(cert: &CutoffCertificate) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    let _ = writeln!(out, "  \"module_name\": \"{}\",", json_esc(&cert.module_name));
    let _ = writeln!(out, "  \"configured_nodes\": {},", cert.configured_nodes);
    let _ = writeln!(out, "  \"class\": \"{}\",", cert.class.as_str());
    match cert.certified_cutoff_n {
        Some(c) => {
            let _ = writeln!(out, "  \"certified_cutoff_n\": {c},");
        }
        None => {
            out.push_str("  \"certified_cutoff_n\": null,\n");
        }
    }
    let _ = writeln!(
        out,
        "  \"certified_for_all_n\": {},",
        cert.certified_for_all_n
    );
    let _ = writeln!(
        out,
        "  \"has_threshold_counting\": {},",
        cert.has_threshold_counting
    );
    let _ = writeln!(
        out,
        "  \"recommendation\": \"{}\",",
        json_esc(&cert.recommendation)
    );
    out.push_str("  \"reasons\": [");
    for (i, r) in cert.reasons.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "\"{}\"", json_esc(r));
    }
    out.push_str("]\n}\n");
    out
}
