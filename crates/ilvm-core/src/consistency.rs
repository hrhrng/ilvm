//! Pure-Rust Axiomatic Consistency & Transactional Isolation History Checker (`INV-ILVM-41`).
//!
//! 100% pure, zero-I/O, zero-external-dependency, deterministic (`BTreeMap`/`BTreeSet`),
//! `#![forbid(unsafe_code)]`.
//!
//! Implements both classical formal consistency frameworks:
//! 1. **Viotti & Vukolić (CSUR 2016) Session & Distributed Consistency Axioms (`so`/`vis`/`ar`/`rt`)**:
//!    - `RYW` (Read Your Writes), `MR` (Monotonic Reads), `MW` (Monotonic Writes),
//!      `WFR` (Writes Follow Reads), `Causal`, `Sequential`, and `Linearizable` (exact Wing-Gong
//!      real-time linearization search).
//! 2. **Adya (1999) / Cerone et al. (CONCUR 2015) / Elle (VLDB 2020) Direct Serialization Graph (DSG)**:
//!    - Detects `G0` (Dirty Write), `G1a` (Aborted Read), `G1b` (Intermediate Read),
//!      `G1c` (Circular Information Flow), `G-SI` (Snapshot Isolation Lost Update / ≤1 `rw` cycle),
//!      and `G2-item` (Write Skew / general `ww ∪ wr ∪ rw` cycle) across `ReadUncommitted`,
//!      `ReadCommitted`, `SnapshotIsolation`, and `Serializable`, outputting minimal concrete
//!      dependency-cycle counterexamples.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write;

use crate::ast::Diagnostic;
use crate::checker::json_esc;

// ---------------------------------------------------------------------------
// 1. Public Consistency Models & History Schema
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ConsistencyModel {
    // Session & Replication Axioms (Viotti & Vukolić)
    ReadYourWrites,
    MonotonicReads,
    MonotonicWrites,
    WritesFollowReads,
    Causal,
    Sequential,
    Linearizable,
    // Transactional Isolation Levels (Adya DSG)
    ReadUncommitted,
    ReadCommitted,
    SnapshotIsolation,
    Serializable,
}

impl ConsistencyModel {
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "ryw" | "read-your-writes" | "read_your_writes" => Some(Self::ReadYourWrites),
            "mr" | "monotonic-reads" | "monotonic_reads" => Some(Self::MonotonicReads),
            "mw" | "monotonic-writes" | "monotonic_writes" => Some(Self::MonotonicWrites),
            "wfr" | "writes-follow-reads" | "writes_follow_reads" => Some(Self::WritesFollowReads),
            "causal" => Some(Self::Causal),
            "sequential" | "seq" => Some(Self::Sequential),
            "linearizable" | "lin" | "strict" => Some(Self::Linearizable),
            "ru" | "read-uncommitted" | "read_uncommitted" => Some(Self::ReadUncommitted),
            "rc" | "read-committed" | "read_committed" => Some(Self::ReadCommitted),
            "si" | "snapshot-isolation" | "snapshot_isolation" => Some(Self::SnapshotIsolation),
            "ser" | "serializable" | "ssi" => Some(Self::Serializable),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::ReadYourWrites => "ryw",
            Self::MonotonicReads => "mr",
            Self::MonotonicWrites => "mw",
            Self::WritesFollowReads => "wfr",
            Self::Causal => "causal",
            Self::Sequential => "sequential",
            Self::Linearizable => "linearizable",
            Self::ReadUncommitted => "read-uncommitted",
            Self::ReadCommitted => "read-committed",
            Self::SnapshotIsolation => "snapshot-isolation",
            Self::Serializable => "serializable",
        }
    }

    pub fn is_transactional(self) -> bool {
        matches!(
            self,
            Self::ReadUncommitted
                | Self::ReadCommitted
                | Self::SnapshotIsolation
                | Self::Serializable
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OpKind {
    Read,
    Write,
}

/// A single single-key operation in a session / KV history.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SessionOp {
    pub id: String,
    pub session: String,
    pub kind: OpKind,
    pub key: String,
    pub value: String,
    /// Optional explicit invocation timestamp (for real-time `rt` order in Linearizability).
    pub start: u64,
    /// Optional explicit completion timestamp (`op1.end < op2.start => op1 <_rt op2`).
    pub end: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TxStatus {
    Committed,
    Aborted,
    /// Jepsen/Elle `info` indeterminate transaction (may have committed; NOT `G1a` if read).
    Indeterminate,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TxOp {
    pub kind: OpKind,
    pub key: String,
    pub value: String,
}

/// A multi-operation transaction for Adya DSG isolation verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Transaction {
    pub id: String,
    pub status: TxStatus,
    pub ops: Vec<TxOp>,
}

/// Unified history input supporting both session/KV operations and multi-op transactions
/// (native ILVM JSONL + Jepsen KV `invoke`/`ok`/`fail`/`info` + Elle `rw-register` & `list-append`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ConsistencyHistory {
    pub initial_values: BTreeMap<String, String>,
    pub session_ops: Vec<SessionOp>,
    pub transactions: Vec<Transaction>,
    /// Optional explicit per-key version order `key -> [v_1, v_2, ...]` (for `ww` / `MR` / `MW`).
    pub version_order: BTreeMap<String, Vec<String>>,
    /// Direct `(key, earlier_val, later_val)` version-order pairs inferred from Elle `list-append`
    /// observed lists `[v1, v2, ...]`; authoritative over JSONL arrival order on those keys.
    pub explicit_ww_pairs: Vec<(String, String, String)>,
    /// Keys whose workload is Elle `list-append` (initial empty state `"[]"`).
    pub list_append_keys: BTreeSet<String>,
    /// Committed Elle `list-append` full list observations `(tx_id, key, observed_elems)`
    /// for detecting forked/incompatible prefixes and aborted elements inside longer lists.
    pub list_observations: Vec<(String, String, Vec<String>)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DepEdgeKind {
    Ww,
    Wr,
    Rw,
    So,
    Rt,
}

impl DepEdgeKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Ww => "ww",
            Self::Wr => "wr",
            Self::Rw => "rw",
            Self::So => "so",
            Self::Rt => "rt",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DepEdge {
    pub from: String,
    pub to: String,
    pub kind: DepEdgeKind,
    pub key: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConsistencyViolation {
    /// Canonical anomaly code (`G0`, `G1a`, `G1b`, `G1c`, `G-SI`, `G2-item`, `RYW`, `MR`, `MW`,
    /// `WFR`, `CAUSAL_CYCLE`, `NON_SEQUENTIAL`, `NON_LINEARIZABLE`).
    pub anomaly: String,
    pub description: String,
    pub cycle: Vec<DepEdge>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConsistencyReport {
    pub model: ConsistencyModel,
    pub ok: bool,
    pub operations_checked: usize,
    pub transactions_checked: usize,
    pub dsg_edges: usize,
    pub violations: Vec<ConsistencyViolation>,
    /// Witness linearization order (operation IDs) when `Sequential` or `Linearizable` succeeds.
    pub witness_order: Option<Vec<String>>,
}

// ---------------------------------------------------------------------------
// 2. Main Dispatcher
// ---------------------------------------------------------------------------

pub fn check_consistency(
    history: &ConsistencyHistory,
    model: ConsistencyModel,
) -> ConsistencyReport {
    if model.is_transactional() {
        check_adya_isolation(history, model)
    } else {
        check_session_and_linearizability(history, model)
    }
}

// ---------------------------------------------------------------------------
// 3. Adya DSG Transactional Isolation Checker (G0, G1a, G1b, G1c, G-SI, G2-item)
// ---------------------------------------------------------------------------

fn check_adya_isolation(
    history: &ConsistencyHistory,
    model: ConsistencyModel,
) -> ConsistencyReport {
    let mut violations = Vec::new();
    let txs = &history.transactions;
    let total_ops: usize = txs.iter().map(|t| t.ops.len()).sum();

    let tx_status: BTreeMap<&str, TxStatus> =
        txs.iter().map(|t| (t.id.as_str(), t.status)).collect();

    // Map `(key, value) -> (tx_id, is_final_write_in_tx, write_order_idx)`
    let mut value_writer: BTreeMap<(String, String), (String, bool, usize)> = BTreeMap::new();
    let mut inferred_versions: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new(); // key -> [(val, tx_id)]
    let mut write_seq = 0usize;

    for tx in txs {
        // Determine last write index per key inside this tx (for G1b intermediate read detection).
        let mut last_write_pos: BTreeMap<&str, usize> = BTreeMap::new();
        for (idx, op) in tx.ops.iter().enumerate() {
            if op.kind == OpKind::Write {
                last_write_pos.insert(op.key.as_str(), idx);
            }
        }
        for (idx, op) in tx.ops.iter().enumerate() {
            if op.kind == OpKind::Write {
                let is_final = last_write_pos.get(op.key.as_str()) == Some(&idx);
                value_writer.insert(
                    (op.key.clone(), op.value.clone()),
                    (tx.id.clone(), is_final, write_seq),
                );
                if tx.status == TxStatus::Committed && is_final {
                    inferred_versions
                        .entry(op.key.clone())
                        .or_default()
                        .push((op.value.clone(), tx.id.clone()));
                }
                write_seq += 1;
            }
        }
    }

    // Resolve version order per key: explicit `history.version_order` takes precedence over
    // inferred committed-write order. Each entry is `(val, writer_tx_id)` prefixed with `"T_init"`.
    let mut key_versions: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    let mut all_keys: BTreeSet<String> = BTreeSet::new();
    for k in history.initial_values.keys() {
        all_keys.insert(k.clone());
    }
    for k in history.version_order.keys() {
        all_keys.insert(k.clone());
    }
    for k in inferred_versions.keys() {
        all_keys.insert(k.clone());
    }
    for tx in txs {
        for op in &tx.ops {
            all_keys.insert(op.key.clone());
        }
    }

    for key in &all_keys {
        let init_val = history
            .initial_values
            .get(key)
            .cloned()
            .unwrap_or_else(|| "0".to_string());
        let mut chain = vec![(init_val.clone(), "T_init".to_string())];
        if let Some(explicit) = history.version_order.get(key) {
            for val in explicit {
                if val == &init_val && chain.len() == 1 {
                    continue;
                }
                if let Some((tx_id, _, _)) = value_writer.get(&(key.clone(), val.clone())) {
                    chain.push((val.clone(), tx_id.clone()));
                } else {
                    // Allow version_order entries written as tx IDs directly if unambiguous
                    if let Some(tx) = txs.iter().find(|t| &t.id == val)
                        && let Some(wop) = tx
                            .ops
                            .iter()
                            .rev()
                            .find(|o| o.kind == OpKind::Write && &o.key == key)
                    {
                        chain.push((wop.value.clone(), tx.id.clone()));
                    }
                }
            }
        } else if let Some(inf) = inferred_versions.get(key) {
            for (val, tid) in inf {
                if val != &init_val || tid != "T_init" {
                    chain.push((val.clone(), tid.clone()));
                }
            }
        }
        key_versions.insert(key.clone(), chain);
    }

    // Build DSG edges over committed transactions (plus G1a/G1b checks).
    let mut edges: Vec<DepEdge> = Vec::new();
    let mut seen_edges: BTreeSet<(String, String, DepEdgeKind, String)> = BTreeSet::new();
    let mut add_edge = |from: &str, to: &str, kind: DepEdgeKind, key: &str| {
        if from == to || from == "T_init" || to == "T_init" {
            return;
        }
        let k = (from.to_string(), to.to_string(), kind, key.to_string());
        if seen_edges.insert(k) {
            edges.push(DepEdge {
                from: from.to_string(),
                to: to.to_string(),
                kind,
                key: key.to_string(),
            });
        }
    };

    // 1. `ww` edges from version order on every key.
    // On Elle `list-append` keys (or any key with explicit `explicit_ww_pairs`), use the observed
    // list-prefix successor pairs directly rather than JSONL arrival order.
    let mut keys_with_explicit_ww: BTreeSet<&str> = BTreeSet::new();
    let mut ww_successors: BTreeMap<(&str, &str), BTreeSet<&str>> = BTreeMap::new();
    let mut ww_has_pred: BTreeSet<(&str, &str)> = BTreeSet::new();
    for (k, v_prev, v_next) in &history.explicit_ww_pairs {
        keys_with_explicit_ww.insert(k.as_str());
        ww_successors
            .entry((k.as_str(), v_prev.as_str()))
            .or_default()
            .insert(v_next.as_str());
        ww_has_pred.insert((k.as_str(), v_next.as_str()));
        if let (Some((t1, _, _)), Some((t2, _, _))) = (
            value_writer.get(&(k.clone(), v_prev.clone())),
            value_writer.get(&(k.clone(), v_next.clone())),
        ) {
            add_edge(t1, t2, DepEdgeKind::Ww, k);
        }
    }

    for (key, chain) in &key_versions {
        if keys_with_explicit_ww.contains(key.as_str())
            || history.list_append_keys.contains(key.as_str())
        {
            continue;
        }
        for pair in chain.windows(2) {
            let (_, ref t1) = pair[0];
            let (_, ref t2) = pair[1];
            add_edge(t1, t2, DepEdgeKind::Ww, key);
        }
    }

    // 2. `wr`, `rw`, `G1a` (Aborted Read), and `G1b` (Intermediate Read) from every read op.
    let mut g1a_seen = false;
    let mut g1b_seen = false;
    for tx in txs {
        if tx.status != TxStatus::Committed {
            continue;
        }
        for op in &tx.ops {
            if op.kind != OpKind::Read {
                continue;
            }
            if let Some((writer_tx, is_final, _)) =
                value_writer.get(&(op.key.clone(), op.value.clone()))
                && writer_tx != &tx.id
            {
                let w_status = tx_status.get(writer_tx.as_str()).copied();
                if w_status == Some(TxStatus::Aborted) {
                    if !g1a_seen && model != ConsistencyModel::ReadUncommitted {
                        g1a_seen = true;
                        violations.push(ConsistencyViolation {
                            anomaly: "G1a".to_string(),
                            description: format!(
                                "Aborted Read (G1a): committed {} read {}={} written by aborted {}",
                                tx.id, op.key, op.value, writer_tx
                            ),
                            cycle: vec![DepEdge {
                                from: writer_tx.clone(),
                                to: tx.id.clone(),
                                kind: DepEdgeKind::Wr,
                                key: op.key.clone(),
                            }],
                        });
                    }
                    continue;
                }
                if !*is_final && !g1b_seen && model != ConsistencyModel::ReadUncommitted {
                    g1b_seen = true;
                    violations.push(ConsistencyViolation {
                        anomaly: "G1b".to_string(),
                        description: format!(
                            "Intermediate Read (G1b): committed {} read intermediate overwritten value {}={} from {}",
                            tx.id, op.key, op.value, writer_tx
                        ),
                        cycle: vec![DepEdge {
                            from: writer_tx.clone(),
                            to: tx.id.clone(),
                            kind: DepEdgeKind::Wr,
                            key: op.key.clone(),
                        }],
                    });
                }
                add_edge(writer_tx, &tx.id, DepEdgeKind::Wr, &op.key);
            }

            // `rw` anti-dependency:
            if keys_with_explicit_ww.contains(op.key.as_str())
                || history.list_append_keys.contains(op.key.as_str())
            {
                if op.value == "[]" {
                    // Read initial empty list: anti-depends on every head (predecessor-less) committed writer!
                    for ((k, v), (writer_tx, is_final, _)) in &value_writer {
                        if k == &op.key
                            && *is_final
                            && tx_status.get(writer_tx.as_str()) == Some(&TxStatus::Committed)
                            && writer_tx != &tx.id
                            && !ww_has_pred.contains(&(k.as_str(), v.as_str()))
                        {
                            add_edge(&tx.id, writer_tx, DepEdgeKind::Rw, &op.key);
                        }
                    }
                } else if let Some(next_vals) = ww_successors.get(&(op.key.as_str(), op.value.as_str()))
                {
                    for nv in next_vals {
                        if let Some((next_writer, _, _)) =
                            value_writer.get(&(op.key.clone(), (*nv).to_string()))
                            && next_writer != &tx.id
                        {
                            add_edge(&tx.id, next_writer, DepEdgeKind::Rw, &op.key);
                        }
                    }
                }
            } else if let Some(chain) = key_versions.get(&op.key)
                && let Some(pos) = chain.iter().position(|(v, _)| v == &op.value)
            {
                for (_, next_writer) in &chain[pos + 1..] {
                    if next_writer != &tx.id {
                        add_edge(&tx.id, next_writer, DepEdgeKind::Rw, &op.key);
                        break; // direct item anti-dependency to immediate successor version
                    }
                }
            }
        }
    }

    // 2b. Elle `list-append` full-list checks:
    //   - Aborted element hidden inside a longer observed list (`G1a`)
    //   - Forked / incompatible list prefixes on the same key (split-brain / lost append `G0`)
    if !history.list_observations.is_empty() {
        let mut by_key: BTreeMap<&str, Vec<(&str, &[String])>> = BTreeMap::new();
        for (tx_id, key, elems) in &history.list_observations {
            if !g1a_seen && model != ConsistencyModel::ReadUncommitted {
                for elem in elems {
                    if let Some((writer_tx, _, _)) =
                        value_writer.get(&(key.clone(), elem.clone()))
                        && writer_tx != tx_id
                        && tx_status.get(writer_tx.as_str()) == Some(&TxStatus::Aborted)
                    {
                        g1a_seen = true;
                        violations.push(ConsistencyViolation {
                            anomaly: "G1a".to_string(),
                            description: format!(
                                "Aborted Read (G1a): committed {tx_id} observed aborted element {key}={elem} from {writer_tx} inside list [{}]",
                                elems.join(", ")
                            ),
                            cycle: vec![DepEdge {
                                from: writer_tx.clone(),
                                to: tx_id.clone(),
                                kind: DepEdgeKind::Wr,
                                key: key.clone(),
                            }],
                        });
                        break;
                    }
                }
            }
            by_key
                .entry(key.as_str())
                .or_default()
                .push((tx_id.as_str(), elems.as_slice()));
        }

        let mut fork_reported = false;
        for (key, obs_list) in by_key {
            if fork_reported {
                break;
            }
            for i in 0..obs_list.len() {
                if fork_reported {
                    break;
                }
                let (t_a, list_a) = obs_list[i];
                for &(t_b, list_b) in &obs_list[i + 1..] {
                    let common = list_a.len().min(list_b.len());
                    if let Some(div) = (0..common).find(|&idx| list_a[idx] != list_b[idx]) {
                        let mut witness = Vec::new();
                        let va = &list_a[div];
                        let vb = &list_b[div];
                        if let (Some((wa, _, _)), Some((wb, _, _))) = (
                            value_writer.get(&(key.to_string(), va.clone())),
                            value_writer.get(&(key.to_string(), vb.clone())),
                        ) && wa != wb
                        {
                            witness.push(DepEdge {
                                from: wa.clone(),
                                to: wb.clone(),
                                kind: DepEdgeKind::Ww,
                                key: key.to_string(),
                            });
                            witness.push(DepEdge {
                                from: wb.clone(),
                                to: wa.clone(),
                                kind: DepEdgeKind::Ww,
                                key: key.to_string(),
                            });
                        }
                        violations.push(ConsistencyViolation {
                            anomaly: "G0".to_string(),
                            description: format!(
                                "Incompatible list-append order (forked version history on '{key}'): {t_a} observed [{}] vs {t_b} observed [{}]",
                                list_a.join(", "),
                                list_b.join(", ")
                            ),
                            cycle: witness,
                        });
                        fork_reported = true;
                        break;
                    }
                }
            }
        }
    }

    // 3. Cycle detection stratified by Adya anomaly class:
    // G0: ww-only cycle (forbidden by RU, RC, SI, SER)
    let ww_edges: Vec<&DepEdge> = edges
        .iter()
        .filter(|e| e.kind == DepEdgeKind::Ww)
        .collect();
    if let Some(cyc) = find_shortest_cycle(&ww_edges) {
        violations.push(ConsistencyViolation {
            anomaly: "G0".to_string(),
            description: format!(
                "Dirty Write cycle (G0) on ww edges: {}",
                format_cycle(&cyc)
            ),
            cycle: cyc,
        });
    }

    // G1c: ww ∪ wr cycle (forbidden by RC, SI, SER)
    if matches!(
        model,
        ConsistencyModel::ReadCommitted
            | ConsistencyModel::SnapshotIsolation
            | ConsistencyModel::Serializable
    ) {
        let wwwr_edges: Vec<&DepEdge> = edges
            .iter()
            .filter(|e| matches!(e.kind, DepEdgeKind::Ww | DepEdgeKind::Wr))
            .collect();
        if let Some(cyc) = find_shortest_cycle(&wwwr_edges)
            && !cyc.iter().all(|e| e.kind == DepEdgeKind::Ww)
        {
            violations.push(ConsistencyViolation {
                anomaly: "G1c".to_string(),
                description: format!(
                    "Circular Information Flow (G1c) on ww/wr edges: {}",
                    format_cycle(&cyc)
                ),
                cycle: cyc,
            });
        }
    }

    // G-SI (Snapshot Isolation): cycle in ww ∪ wr ∪ rw containing at most 1 rw edge (Lost Update / G-SIb)
    if matches!(
        model,
        ConsistencyModel::SnapshotIsolation | ConsistencyModel::Serializable
    ) {
        let all_refs: Vec<&DepEdge> = edges.iter().collect();
        if let Some(cyc) = find_shortest_cycle_with_max_rw(&all_refs, 1)
            && cyc.iter().any(|e| e.kind == DepEdgeKind::Rw)
        {
            violations.push(ConsistencyViolation {
                anomaly: "G-SI".to_string(),
                description: format!(
                    "Snapshot Isolation anomaly (G-SI / Lost Update, <=1 rw edge): {}",
                    format_cycle(&cyc)
                ),
                cycle: cyc,
            });
        }
    }

    // G2-item (Serializable): any cycle in ww ∪ wr ∪ rw (catches Write Skew with >=2 rw edges!)
    if model == ConsistencyModel::Serializable && violations.is_empty() {
        let all_refs: Vec<&DepEdge> = edges.iter().collect();
        if let Some(cyc) = find_shortest_cycle(&all_refs) {
            violations.push(ConsistencyViolation {
                anomaly: "G2-item".to_string(),
                description: format!(
                    "Item Anti-Dependency Cycle / Write Skew (G2-item): {}",
                    format_cycle(&cyc)
                ),
                cycle: cyc,
            });
        }
    }

    ConsistencyReport {
        model,
        ok: violations.is_empty(),
        operations_checked: total_ops,
        transactions_checked: txs.len(),
        dsg_edges: edges.len(),
        violations,
        witness_order: None,
    }
}

// ---------------------------------------------------------------------------
// 4. Viotti-Vukolić Session / Causal / Sequential / Linearizable Checker
// ---------------------------------------------------------------------------

fn check_session_and_linearizability(
    history: &ConsistencyHistory,
    model: ConsistencyModel,
) -> ConsistencyReport {
    let ops = &history.session_ops;
    let mut violations = Vec::new();

    // Group operations by session in program order (`so`).
    let mut by_session: BTreeMap<&str, Vec<&SessionOp>> = BTreeMap::new();
    for op in ops {
        by_session.entry(op.session.as_str()).or_default().push(op);
    }

    // Map `(key, val) -> writer op id` & build per-key version index.
    let mut writer_of: BTreeMap<(&str, &str), &SessionOp> = BTreeMap::new();
    let mut key_version_rank: BTreeMap<(&str, &str), usize> = BTreeMap::new();

    // Seed initial values at rank 0.
    let mut all_keys: BTreeSet<&str> = BTreeSet::new();
    for k in history.initial_values.keys() {
        all_keys.insert(k.as_str());
    }
    for op in ops {
        all_keys.insert(op.key.as_str());
        if op.kind == OpKind::Write {
            writer_of.insert((op.key.as_str(), op.value.as_str()), op);
        }
    }
    for k in &all_keys {
        let init_v = history
            .initial_values
            .get(*k)
            .map(String::as_str)
            .unwrap_or("0");
        key_version_rank.insert((k, init_v), 0);
        if let Some(explicit) = history.version_order.get(*k) {
            let mut rank = 1usize;
            for v in explicit {
                if v.as_str() == init_v {
                    continue;
                }
                key_version_rank.insert((k, v.as_str()), rank);
                rank += 1;
            }
        } else {
            // Infer write rank by completion timestamp (`end`, tie-broken by input order).
            let mut writes: Vec<(u64, usize, &str)> = ops
                .iter()
                .enumerate()
                .filter(|(_, o)| o.kind == OpKind::Write && o.key.as_str() == *k)
                .map(|(i, o)| (o.end, i, o.value.as_str()))
                .collect();
            writes.sort();
            let mut rank = 1usize;
            for (_, _, v) in writes {
                key_version_rank.entry((k, v)).or_insert_with(|| {
                    let r = rank;
                    rank += 1;
                    r
                });
            }
        }
    }

    // Build causal / session graph edges (`so`, `wr`, `ww`).
    let mut edges: Vec<DepEdge> = Vec::new();
    for sess_ops in by_session.values() {
        for pair in sess_ops.windows(2) {
            edges.push(DepEdge {
                from: pair[0].id.clone(),
                to: pair[1].id.clone(),
                kind: DepEdgeKind::So,
                key: pair[0].key.clone(),
            });
        }
    }
    for op in ops {
        if op.kind == OpKind::Read
            && let Some(w) = writer_of.get(&(op.key.as_str(), op.value.as_str()))
            && w.id != op.id
        {
            edges.push(DepEdge {
                from: w.id.clone(),
                to: op.id.clone(),
                kind: DepEdgeKind::Wr,
                key: op.key.clone(),
            });
        }
    }

    match model {
        ConsistencyModel::ReadYourWrites => {
            for sess_ops in by_session.values() {
                let mut last_write: BTreeMap<&str, &SessionOp> = BTreeMap::new();
                for op in sess_ops {
                    match op.kind {
                        OpKind::Write => {
                            last_write.insert(op.key.as_str(), op);
                        }
                        OpKind::Read => {
                            if let Some(w) = last_write.get(op.key.as_str()) {
                                let wr = key_version_rank
                                    .get(&(op.key.as_str(), w.value.as_str()))
                                    .copied()
                                    .unwrap_or(usize::MAX);
                                let rr = key_version_rank
                                    .get(&(op.key.as_str(), op.value.as_str()))
                                    .copied()
                                    .unwrap_or(0);
                                if rr < wr {
                                    violations.push(ConsistencyViolation {
                                        anomaly: "RYW".to_string(),
                                        description: format!(
                                            "Read-Your-Writes violation in session '{}': {} read {}={} (rank {rr}) after writing {}={} (rank {wr}) in {}",
                                            op.session, op.id, op.key, op.value, w.key, w.value, w.id
                                        ),
                                        cycle: vec![DepEdge {
                                            from: w.id.clone(),
                                            to: op.id.clone(),
                                            kind: DepEdgeKind::So,
                                            key: op.key.clone(),
                                        }],
                                    });
                                }
                            }
                        }
                    }
                }
            }
            ConsistencyReport {
                model,
                ok: violations.is_empty(),
                operations_checked: ops.len(),
                transactions_checked: 0,
                dsg_edges: edges.len(),
                violations,
                witness_order: None,
            }
        }
        ConsistencyModel::MonotonicReads => {
            for sess_ops in by_session.values() {
                let mut last_read: BTreeMap<&str, &SessionOp> = BTreeMap::new();
                for op in sess_ops {
                    if op.kind == OpKind::Read {
                        if let Some(prev) = last_read.get(op.key.as_str()) {
                            let r1 = key_version_rank
                                .get(&(op.key.as_str(), prev.value.as_str()))
                                .copied()
                                .unwrap_or(0);
                            let r2 = key_version_rank
                                .get(&(op.key.as_str(), op.value.as_str()))
                                .copied()
                                .unwrap_or(0);
                            if r2 < r1 {
                                violations.push(ConsistencyViolation {
                                    anomaly: "MR".to_string(),
                                    description: format!(
                                        "Monotonic-Reads violation in session '{}': {} read older {}={} (rank {r2}) after {} read {}={} (rank {r1})",
                                        op.session, op.id, op.key, op.value, prev.id, prev.key, prev.value
                                    ),
                                    cycle: vec![DepEdge {
                                        from: prev.id.clone(),
                                        to: op.id.clone(),
                                        kind: DepEdgeKind::So,
                                        key: op.key.clone(),
                                    }],
                                });
                            }
                        }
                        last_read.insert(op.key.as_str(), op);
                    }
                }
            }
            ConsistencyReport {
                model,
                ok: violations.is_empty(),
                operations_checked: ops.len(),
                transactions_checked: 0,
                dsg_edges: edges.len(),
                violations,
                witness_order: None,
            }
        }
        ConsistencyModel::MonotonicWrites => {
            for sess_ops in by_session.values() {
                let mut last_write: BTreeMap<&str, &SessionOp> = BTreeMap::new();
                for op in sess_ops {
                    if op.kind == OpKind::Write {
                        if let Some(prev) = last_write.get(op.key.as_str()) {
                            let r1 = key_version_rank
                                .get(&(op.key.as_str(), prev.value.as_str()))
                                .copied()
                                .unwrap_or(0);
                            let r2 = key_version_rank
                                .get(&(op.key.as_str(), op.value.as_str()))
                                .copied()
                                .unwrap_or(0);
                            if r2 < r1 {
                                violations.push(ConsistencyViolation {
                                    anomaly: "MW".to_string(),
                                    description: format!(
                                        "Monotonic-Writes violation in session '{}': {} ({}={}) ordered before earlier write {} ({}={})",
                                        op.session, op.id, op.key, op.value, prev.id, prev.key, prev.value
                                    ),
                                    cycle: vec![
                                        DepEdge {
                                            from: prev.id.clone(),
                                            to: op.id.clone(),
                                            kind: DepEdgeKind::So,
                                            key: op.key.clone(),
                                        },
                                        DepEdge {
                                            from: op.id.clone(),
                                            to: prev.id.clone(),
                                            kind: DepEdgeKind::Ww,
                                            key: op.key.clone(),
                                        },
                                    ],
                                });
                            }
                        }
                        last_write.insert(op.key.as_str(), op);
                    }
                }
            }
            ConsistencyReport {
                model,
                ok: violations.is_empty(),
                operations_checked: ops.len(),
                transactions_checked: 0,
                dsg_edges: edges.len(),
                violations,
                witness_order: None,
            }
        }
        ConsistencyModel::WritesFollowReads | ConsistencyModel::Causal => {
            // Check session guarantees + causal graph acyclicity (`so ∪ wr ∪ ww_by_rank`).
            let mut causal_edges = edges.clone();
            // Add `ww` edges from version order (rank order) on each key.
            for k in &all_keys {
                let mut key_writes: Vec<(usize, &SessionOp)> = ops
                    .iter()
                    .filter(|o| o.kind == OpKind::Write && o.key.as_str() == *k)
                    .map(|o| {
                        let r = key_version_rank
                            .get(&(k, o.value.as_str()))
                            .copied()
                            .unwrap_or(0);
                        (r, o)
                    })
                    .collect();
                key_writes.sort_by_key(|(r, _)| *r);
                for pair in key_writes.windows(2) {
                    if pair[0].0 < pair[1].0 {
                        causal_edges.push(DepEdge {
                            from: pair[0].1.id.clone(),
                            to: pair[1].1.id.clone(),
                            kind: DepEdgeKind::Ww,
                            key: (*k).to_string(),
                        });
                    }
                }
            }
            // Add causal read-overwrite (`rw`) implied when a read `r` sees version `v_i`
            // strictly older than a causally-preceding write `w` to the same key!
            let hb_reach = compute_reachability(&edges);
            for r in ops.iter().filter(|o| o.kind == OpKind::Read) {
                let r_rank = key_version_rank
                    .get(&(r.key.as_str(), r.value.as_str()))
                    .copied()
                    .unwrap_or(0);
                for w in ops
                    .iter()
                    .filter(|o| o.kind == OpKind::Write && o.key == r.key && o.id != r.id)
                {
                    if hb_reach.get(&w.id).is_some_and(|s| s.contains(&r.id)) {
                        let w_rank = key_version_rank
                            .get(&(w.key.as_str(), w.value.as_str()))
                            .copied()
                            .unwrap_or(0);
                        if r_rank < w_rank {
                            let tag = if model == ConsistencyModel::WritesFollowReads {
                                "WFR"
                            } else {
                                "CAUSAL"
                            };
                            violations.push(ConsistencyViolation {
                                anomaly: tag.to_string(),
                                description: format!(
                                    "Causal visibility violation ({tag}): {} read stale {}={} (rank {r_rank}) despite causally-preceding write {} ({}={}, rank {w_rank})",
                                    r.id, r.key, r.value, w.id, w.key, w.value
                                ),
                                cycle: vec![
                                    DepEdge {
                                        from: w.id.clone(),
                                        to: r.id.clone(),
                                        kind: DepEdgeKind::So,
                                        key: r.key.clone(),
                                    },
                                    DepEdge {
                                        from: r.id.clone(),
                                        to: w.id.clone(),
                                        kind: DepEdgeKind::Rw,
                                        key: r.key.clone(),
                                    },
                                ],
                            });
                        }
                    }
                }
            }

            if violations.is_empty() {
                let refs: Vec<&DepEdge> = causal_edges.iter().collect();
                if let Some(cyc) = find_shortest_cycle(&refs) {
                    let tag = if model == ConsistencyModel::WritesFollowReads {
                        "WFR"
                    } else {
                        "CAUSAL_CYCLE"
                    };
                    violations.push(ConsistencyViolation {
                        anomaly: tag.to_string(),
                        description: format!(
                            "Causal dependency cycle ({tag}): {}",
                            format_cycle(&cyc)
                        ),
                        cycle: cyc,
                    });
                }
            }

            ConsistencyReport {
                model,
                ok: violations.is_empty(),
                operations_checked: ops.len(),
                transactions_checked: 0,
                dsg_edges: causal_edges.len(),
                violations,
                witness_order: None,
            }
        }
        ConsistencyModel::Sequential | ConsistencyModel::Linearizable => {
            let enforce_rt = model == ConsistencyModel::Linearizable;
            match search_linearization(history, enforce_rt) {
                Some(order) => ConsistencyReport {
                    model,
                    ok: true,
                    operations_checked: ops.len(),
                    transactions_checked: 0,
                    dsg_edges: edges.len(),
                    violations: Vec::new(),
                    witness_order: Some(order),
                },
                None => {
                    let anomaly = if enforce_rt {
                        "NON_LINEARIZABLE"
                    } else {
                        "NON_SEQUENTIAL"
                    };
                    let mut witness_edges = edges.clone();
                    if enforce_rt {
                        for a in ops {
                            for b in ops {
                                if a.id != b.id && a.end < b.start {
                                    witness_edges.push(DepEdge {
                                        from: a.id.clone(),
                                        to: b.id.clone(),
                                        kind: DepEdgeKind::Rt,
                                        key: a.key.clone(),
                                    });
                                }
                            }
                        }
                    }
                    let refs: Vec<&DepEdge> = witness_edges.iter().collect();
                    let cyc = find_shortest_cycle(&refs).unwrap_or_default();
                    violations.push(ConsistencyViolation {
                        anomaly: anomaly.to_string(),
                        description: format!(
                            "No valid {} total order exists over {} operations respecting {}",
                            model.as_str(),
                            ops.len(),
                            if enforce_rt {
                                "session + real-time order and read-from semantics"
                            } else {
                                "session order and read-from semantics"
                            }
                        ),
                        cycle: cyc,
                    });
                    ConsistencyReport {
                        model,
                        ok: false,
                        operations_checked: ops.len(),
                        transactions_checked: 0,
                        dsg_edges: witness_edges.len(),
                        violations,
                        witness_order: None,
                    }
                }
            }
        }
        _ => unreachable!(),
    }
}

/// Exact Wing-Gong / memoized frontier search for a valid Sequential or Linearizable total order.
fn search_linearization(history: &ConsistencyHistory, enforce_rt: bool) -> Option<Vec<String>> {
    let ops = &history.session_ops;
    let n = ops.len();
    if n == 0 {
        return Some(Vec::new());
    }
    // Build prerequisite adjacency list: `prereqs[j]` = all `i` that MUST precede `j`.
    let mut prereqs: Vec<Vec<usize>> = vec![Vec::new(); n];
    // 1. Session order (`so`)
    let mut last_in_sess: BTreeMap<&str, usize> = BTreeMap::new();
    for (idx, op) in ops.iter().enumerate() {
        if let Some(&prev) = last_in_sess.get(op.session.as_str()) {
            prereqs[idx].push(prev);
        }
        last_in_sess.insert(op.session.as_str(), idx);
    }
    // 2. Real-time order (`rt`): `ops[i].end < ops[j].start => i <_rt j`
    if enforce_rt {
        for i in 0..n {
            for j in 0..n {
                if i != j && ops[i].end < ops[j].start && !prereqs[j].contains(&i) {
                    prereqs[j].push(i);
                }
            }
        }
    }

    let mut init_state: BTreeMap<String, String> = BTreeMap::new();
    for op in ops {
        init_state.entry(op.key.clone()).or_insert_with(|| {
            history
                .initial_values
                .get(&op.key)
                .cloned()
                .unwrap_or_else(|| "0".to_string())
        });
    }

    let mut done = vec![false; n];
    let mut order: Vec<usize> = Vec::with_capacity(n);
    let mut failed_memo: BTreeSet<(Vec<bool>, BTreeMap<String, String>)> = BTreeSet::new();

    if dfs_linearize(
        ops,
        &prereqs,
        &mut done,
        &mut init_state,
        &mut order,
        &mut failed_memo,
    ) {
        Some(order.into_iter().map(|i| ops[i].id.clone()).collect())
    } else {
        None
    }
}

fn dfs_linearize(
    ops: &[SessionOp],
    prereqs: &[Vec<usize>],
    done: &mut [bool],
    kv: &mut BTreeMap<String, String>,
    order: &mut Vec<usize>,
    failed_memo: &mut BTreeSet<(Vec<bool>, BTreeMap<String, String>)>,
) -> bool {
    if order.len() == ops.len() {
        return true;
    }
    let memo_key = (done.to_vec(), kv.clone());
    if failed_memo.contains(&memo_key) {
        return false;
    }

    for i in 0..ops.len() {
        if done[i] {
            continue;
        }
        if !prereqs[i].iter().all(|&p| done[p]) {
            continue;
        }
        let op = &ops[i];
        match op.kind {
            OpKind::Read => {
                if kv.get(&op.key).map(String::as_str) != Some(op.value.as_str()) {
                    continue;
                }
                done[i] = true;
                order.push(i);
                if dfs_linearize(ops, prereqs, done, kv, order, failed_memo) {
                    return true;
                }
                order.pop();
                done[i] = false;
            }
            OpKind::Write => {
                let prev = kv.insert(op.key.clone(), op.value.clone());
                done[i] = true;
                order.push(i);
                if dfs_linearize(ops, prereqs, done, kv, order, failed_memo) {
                    return true;
                }
                order.pop();
                done[i] = false;
                if let Some(p) = prev {
                    kv.insert(op.key.clone(), p);
                } else {
                    kv.remove(&op.key);
                }
            }
        }
    }

    failed_memo.insert(memo_key);
    false
}

// ---------------------------------------------------------------------------
// 5. Shortest Dependency-Cycle & Reachability Helpers
// ---------------------------------------------------------------------------

fn compute_reachability(edges: &[DepEdge]) -> BTreeMap<String, BTreeSet<String>> {
    let mut adj: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut nodes: BTreeSet<&str> = BTreeSet::new();
    for e in edges {
        nodes.insert(e.from.as_str());
        nodes.insert(e.to.as_str());
        adj.entry(e.from.as_str()).or_default().push(e.to.as_str());
    }
    let mut reach: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for start in nodes {
        let mut seen = BTreeSet::new();
        let mut q = VecDeque::new();
        if let Some(nexts) = adj.get(start) {
            for &nxt in nexts {
                if seen.insert(nxt.to_string()) {
                    q.push_back(nxt);
                }
            }
        }
        while let Some(u) = q.pop_front() {
            if let Some(nexts) = adj.get(u) {
                for &nxt in nexts {
                    if seen.insert(nxt.to_string()) {
                        q.push_back(nxt);
                    }
                }
            }
        }
        reach.insert(start.to_string(), seen);
    }
    reach
}

fn find_shortest_cycle(edges: &[&DepEdge]) -> Option<Vec<DepEdge>> {
    let mut adj: BTreeMap<&str, Vec<&DepEdge>> = BTreeMap::new();
    let mut nodes: BTreeSet<&str> = BTreeSet::new();
    for e in edges {
        nodes.insert(e.from.as_str());
        nodes.insert(e.to.as_str());
        adj.entry(e.from.as_str()).or_default().push(*e);
    }

    let mut best: Option<Vec<DepEdge>> = None;
    for start in nodes {
        let mut parent: BTreeMap<&str, (&str, &DepEdge)> = BTreeMap::new();
        let mut q: VecDeque<&str> = VecDeque::new();
        if let Some(out) = adj.get(start) {
            for &e in out {
                if e.to == start {
                    return Some(vec![e.clone()]);
                }
                if !parent.contains_key(e.to.as_str()) {
                    parent.insert(e.to.as_str(), (start, e));
                    q.push_back(e.to.as_str());
                }
            }
        }
        while let Some(u) = q.pop_front() {
            if let Some(out) = adj.get(u) {
                for &e in out {
                    if e.to == start {
                        let mut cyc = vec![e.clone()];
                        let mut cur = u;
                        while cur != start {
                            let (prev, pe) = parent[cur];
                            cyc.push(pe.clone());
                            cur = prev;
                        }
                        cyc.reverse();
                        if best.as_ref().is_none_or(|b| cyc.len() < b.len()) {
                            best = Some(cyc);
                        }
                        break;
                    }
                    if !parent.contains_key(e.to.as_str()) {
                        parent.insert(e.to.as_str(), (u, e));
                        q.push_back(e.to.as_str());
                    }
                }
            }
        }
    }
    best
}

/// Shortest directed cycle containing at most `max_rw` anti-dependency (`rw`) edges.
fn find_shortest_cycle_with_max_rw(edges: &[&DepEdge], max_rw: usize) -> Option<Vec<DepEdge>> {
    let mut adj: BTreeMap<&str, Vec<&DepEdge>> = BTreeMap::new();
    let mut nodes: BTreeSet<&str> = BTreeSet::new();
    for e in edges {
        nodes.insert(e.from.as_str());
        nodes.insert(e.to.as_str());
        adj.entry(e.from.as_str()).or_default().push(*e);
    }

    type RwState<'a> = (&'a str, usize);
    type RwParentMap<'a> = BTreeMap<RwState<'a>, (RwState<'a>, &'a DepEdge)>;

    let mut best: Option<Vec<DepEdge>> = None;
    for start in nodes {
        // BFS over `(node, rw_used)`
        let mut parent: RwParentMap<'_> = BTreeMap::new();
        let mut q: VecDeque<RwState<'_>> = VecDeque::new();
        if let Some(out) = adj.get(start) {
            for &e in out {
                let rw_add = usize::from(e.kind == DepEdgeKind::Rw);
                if rw_add > max_rw {
                    continue;
                }
                if e.to == start {
                    return Some(vec![e.clone()]);
                }
                let key = (e.to.as_str(), rw_add);
                if let std::collections::btree_map::Entry::Vacant(v) = parent.entry(key) {
                    v.insert(((start, 0), e));
                    q.push_back(key);
                }
            }
        }
        while let Some((u, rw_used)) = q.pop_front() {
            if let Some(out) = adj.get(u) {
                for &e in out {
                    let next_rw = rw_used + usize::from(e.kind == DepEdgeKind::Rw);
                    if next_rw > max_rw {
                        continue;
                    }
                    if e.to == start {
                        let mut cyc = vec![e.clone()];
                        let mut cur = (u, rw_used);
                        while cur.0 != start {
                            let (prev, pe) = parent[&cur];
                            cyc.push(pe.clone());
                            cur = prev;
                        }
                        cyc.reverse();
                        if best.as_ref().is_none_or(|b| cyc.len() < b.len()) {
                            best = Some(cyc);
                        }
                        break;
                    }
                    let key = (e.to.as_str(), next_rw);
                    if let std::collections::btree_map::Entry::Vacant(v) = parent.entry(key) {
                        v.insert(((u, rw_used), e));
                        q.push_back(key);
                    }
                }
            }
        }
    }
    best
}

pub fn format_cycle(cycle: &[DepEdge]) -> String {
    if cycle.is_empty() {
        return "<none>".to_string();
    }
    let mut out = String::new();
    for (i, e) in cycle.iter().enumerate() {
        if i == 0 {
            out.push_str(&e.from);
        }
        let _ = write!(out, " --{}({})--> {}", e.kind.as_str(), e.key, e.to);
    }
    out
}

// ---------------------------------------------------------------------------
// 6. JSONL History Parser & JSON Report Formatter (Zero Dependencies)
// ---------------------------------------------------------------------------

/// Parse a newline-delimited JSON consistency history file supporting:
/// - Native ILVM JSONL:
///   - `{"init": {"x": "0", "y": "0"}}`
///   - `{"version_order": {"x": ["1", "2"]}}`
///   - `{"id": "op1", "session": "s1", "kind": "write", "key": "x", "value": "1", "start": 0, "end": 1}`
///   - `{"tx": "T1", "status": "committed", "ops": [{"kind": "read", "key": "x", "value": "0"}, ...]}`
/// - Jepsen / Elle (VLDB 2020) JSONL:
///   - Elle `rw-register` & `list-append`: `{"index": 1, "process": 0, "type": "ok"|"fail"|"info"|"invoke", "f": "txn", "value": [["r", "x", [1, 2]], ["append", "y", 3]]}`
///   - Jepsen KV register: `{"index": 0, "time": 10, "process": 0, "type": "invoke"|"ok"|"fail", "f": "read"|"write", "key": "x", "value": 1}`
pub fn parse_history_jsonl(src: &str) -> Result<ConsistencyHistory, Diagnostic> {
    let mut hist = ConsistencyHistory::default();
    let mut auto_id = 0usize;
    let mut auto_tx_id = 0usize;
    // Track in-flight Jepsen KV `invoke` per process -> `(start_ts, opt_key)`
    let mut pending_kv_invoke: BTreeMap<String, (u64, Option<String>)> = BTreeMap::new();
    let mut seen_ww_pairs: BTreeSet<(String, String, String)> = BTreeSet::new();

    for (line_no, raw) in src.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with("//") || line.starts_with('#') {
            continue;
        }
        let obj = parse_simple_json_object(line).map_err(|msg| {
            Diagnostic::new(
                None,
                "E_HISTORY_PARSE",
                format!("history line {}: {msg}", line_no + 1),
            )
        })?;

        if let Some(HJson::Obj(init_map)) = obj.get("init") {
            for (k, v) in init_map {
                hist.initial_values.insert(k.clone(), hjson_to_str(v));
            }
            continue;
        }
        if let Some(HJson::Obj(vo_map)) = obj.get("version_order") {
            for (k, v) in vo_map {
                if let HJson::Arr(items) = v {
                    hist.version_order
                        .insert(k.clone(), items.iter().map(hjson_to_str).collect());
                }
            }
            continue;
        }

        // Jepsen / Elle event auto-detection (`"type"` in invoke/ok/fail/info AND `"f"` present)
        if let (Some(ty_v), Some(f_v)) = (obj.get("type"), obj.get("f")) {
            let ev_type = hjson_to_str(ty_v).to_ascii_lowercase();
            let ev_f = hjson_to_str(f_v).to_ascii_lowercase();
            let proc_id = obj
                .get("process")
                .map(|p| format!("p{}", hjson_to_str(p)))
                .unwrap_or_else(|| "p0".to_string());
            let ts = obj
                .get("time")
                .and_then(hjson_to_u64)
                .or_else(|| obj.get("index").and_then(hjson_to_u64))
                .unwrap_or(line_no as u64);

            // Case 1: Elle transactional history (`f == "txn"` or `"tx"`)
            if ev_f == "txn" || ev_f == "tx" {
                if ev_type == "invoke" {
                    continue;
                }
                let status = match ev_type.as_str() {
                    "ok" => TxStatus::Committed,
                    "fail" => TxStatus::Aborted,
                    "info" => TxStatus::Indeterminate,
                    _ => continue,
                };
                auto_tx_id += 1;
                let tx_id = obj
                    .get("tx")
                    .map(hjson_to_str)
                    .or_else(|| obj.get("index").map(|ix| format!("T{}", hjson_to_str(ix))))
                    .unwrap_or_else(|| format!("T{auto_tx_id}"));
                let mut ops = Vec::new();
                let mut last_seen_list_tail: BTreeMap<String, String> = BTreeMap::new();
                if let Some(HJson::Arr(mops)) = obj.get("value") {
                    for mop in mops {
                        let HJson::Arr(parts) = mop else {
                            return Err(Diagnostic::new(
                                None,
                                "E_HISTORY_PARSE",
                                format!(
                                    "line {}: Elle txn micro-op must be [op, key, val] array",
                                    line_no + 1
                                ),
                            ));
                        };
                        if parts.len() < 2 {
                            continue;
                        }
                        let op_tag = hjson_to_str(&parts[0]).to_ascii_lowercase();
                        let key = hjson_to_str(&parts[1]);
                        let val_j = parts.get(2).unwrap_or(&HJson::Null);
                        match op_tag.as_str() {
                            "r" | "read" => match val_j {
                                HJson::Arr(elems) => {
                                    // Elle `list-append` read!
                                    hist.list_append_keys.insert(key.clone());
                                    hist.initial_values
                                        .entry(key.clone())
                                        .or_insert_with(|| "[]".to_string());
                                    let str_elems: Vec<String> =
                                        elems.iter().map(hjson_to_str).collect();
                                    if status == TxStatus::Committed {
                                        for pair in str_elems.windows(2) {
                                            let rec = (
                                                key.clone(),
                                                pair[0].clone(),
                                                pair[1].clone(),
                                            );
                                            if seen_ww_pairs.insert(rec.clone()) {
                                                hist.explicit_ww_pairs.push(rec);
                                            }
                                        }
                                        if !str_elems.is_empty() {
                                            hist.list_observations.push((
                                                tx_id.clone(),
                                                key.clone(),
                                                str_elems.clone(),
                                            ));
                                        }
                                    }
                                    let observed = str_elems
                                        .last()
                                        .cloned()
                                        .unwrap_or_else(|| "[]".to_string());
                                    if observed != "[]" {
                                        last_seen_list_tail.insert(key.clone(), observed.clone());
                                    }
                                    ops.push(TxOp {
                                        kind: OpKind::Read,
                                        key,
                                        value: observed,
                                    });
                                }
                                HJson::Null => {
                                    ops.push(TxOp {
                                        kind: OpKind::Read,
                                        key,
                                        value: "__elle_null__".to_string(),
                                    });
                                }
                                other => {
                                    ops.push(TxOp {
                                        kind: OpKind::Read,
                                        key,
                                        value: hjson_to_str(other),
                                    });
                                }
                            },
                            "w" | "write" => {
                                ops.push(TxOp {
                                    kind: OpKind::Write,
                                    key,
                                    value: hjson_to_str(val_j),
                                });
                            }
                            "append" | "a" => {
                                hist.list_append_keys.insert(key.clone());
                                hist.initial_values
                                    .entry(key.clone())
                                    .or_insert_with(|| "[]".to_string());
                                let v_new = hjson_to_str(val_j);
                                if status == TxStatus::Committed
                                    && let Some(prev_tail) = last_seen_list_tail.get(&key)
                                    && prev_tail != &v_new
                                {
                                    let rec = (key.clone(), prev_tail.clone(), v_new.clone());
                                    if seen_ww_pairs.insert(rec.clone()) {
                                        hist.explicit_ww_pairs.push(rec);
                                    }
                                }
                                last_seen_list_tail.insert(key.clone(), v_new.clone());
                                ops.push(TxOp {
                                    kind: OpKind::Write,
                                    key,
                                    value: v_new,
                                });
                            }
                            other => {
                                return Err(Diagnostic::new(
                                    None,
                                    "E_HISTORY_PARSE",
                                    format!(
                                        "line {}: unknown Elle micro-op '{other}' (expected r|w|append)",
                                        line_no + 1
                                    ),
                                ));
                            }
                        }
                    }
                }
                hist.transactions.push(Transaction {
                    id: tx_id,
                    status,
                    ops,
                });
                continue;
            }

            // Case 2: Jepsen KV Register (`f == "read"|"r"|"write"|"w"`)
            let kv_kind = match ev_f.as_str() {
                "read" | "r" | "get" => Some(OpKind::Read),
                "write" | "w" | "set" | "put" => Some(OpKind::Write),
                _ => None,
            };
            if let Some(kind) = kv_kind {
                // Support `{"key":"x","value":1}`, `{"value":["x",1]}`, or single-register `{"value":1}`
                let (key_opt, val_str) = if let Some(k) = obj.get("key") {
                    let v = match obj.get("value") {
                        Some(HJson::Null) | None => "0".to_string(),
                        Some(other) => hjson_to_str(other),
                    };
                    (Some(hjson_to_str(k)), v)
                } else if let Some(HJson::Arr(pair)) = obj.get("value")
                    && pair.len() >= 2
                {
                    let v = match &pair[1] {
                        HJson::Null => "0".to_string(),
                        other => hjson_to_str(other),
                    };
                    (Some(hjson_to_str(&pair[0])), v)
                } else {
                    let v = match obj.get("value") {
                        Some(HJson::Null) | None => "0".to_string(),
                        Some(other) => hjson_to_str(other),
                    };
                    (None, v)
                };

                match ev_type.as_str() {
                    "invoke" => {
                        pending_kv_invoke.insert(proc_id, (ts, key_opt));
                    }
                    "fail" | "info" => {
                        pending_kv_invoke.remove(&proc_id);
                    }
                    "ok" => {
                        let (start, inv_key) = pending_kv_invoke
                            .remove(&proc_id)
                            .unwrap_or((ts, None));
                        let key = key_opt
                            .or(inv_key)
                            .unwrap_or_else(|| "_reg".to_string());
                        auto_id += 1;
                        let id = obj
                            .get("index")
                            .map(|ix| format!("op{}", hjson_to_str(ix)))
                            .unwrap_or_else(|| format!("op{auto_id}"));
                        hist.session_ops.push(SessionOp {
                            id,
                            session: proc_id,
                            kind,
                            key,
                            value: val_str,
                            start,
                            end: ts.max(start),
                        });
                    }
                    _ => {}
                }
                continue;
            }
        }

        if let Some(tx_id_val) = obj.get("tx") {
            let tx_id = hjson_to_str(tx_id_val);
            let status = match obj.get("status").map(hjson_to_str).as_deref() {
                Some("aborted") | Some("abort") => TxStatus::Aborted,
                _ => TxStatus::Committed,
            };
            let mut ops = Vec::new();
            if let Some(HJson::Arr(arr)) = obj.get("ops") {
                for item in arr {
                    let HJson::Obj(om) = item else {
                        return Err(Diagnostic::new(
                            None,
                            "E_HISTORY_PARSE",
                            format!("line {}: tx op must be object", line_no + 1),
                        ));
                    };
                    let kind = parse_op_kind(om.get("kind"), line_no + 1)?;
                    let key = om
                        .get("key")
                        .map(hjson_to_str)
                        .ok_or_else(|| {
                            Diagnostic::new(
                                None,
                                "E_HISTORY_PARSE",
                                format!("line {}: tx op missing 'key'", line_no + 1),
                            )
                        })?;
                    let value = om.get("value").map(hjson_to_str).unwrap_or_default();
                    ops.push(TxOp { kind, key, value });
                }
            }
            hist.transactions.push(Transaction {
                id: tx_id,
                status,
                ops,
            });
            continue;
        }

        // Otherwise parse as a `SessionOp`.
        auto_id += 1;
        let id = obj
            .get("id")
            .map(hjson_to_str)
            .unwrap_or_else(|| format!("op{auto_id}"));
        let session = obj
            .get("session")
            .map(hjson_to_str)
            .unwrap_or_else(|| "s0".to_string());
        let kind = parse_op_kind(obj.get("kind"), line_no + 1)?;
        let key = obj.get("key").map(hjson_to_str).ok_or_else(|| {
            Diagnostic::new(
                None,
                "E_HISTORY_PARSE",
                format!("line {}: op missing 'key'", line_no + 1),
            )
        })?;
        let value = obj.get("value").map(hjson_to_str).unwrap_or_default();
        let start = obj.get("start").and_then(hjson_to_u64).unwrap_or(0);
        let end = obj.get("end").and_then(hjson_to_u64).unwrap_or(start);
        hist.session_ops.push(SessionOp {
            id,
            session,
            kind,
            key,
            value,
            start,
            end,
        });
    }

    // Post-pass: resolve Elle `["r", k, null]` reads using full knowledge of `list_append_keys`.
    for tx in &mut hist.transactions {
        for op in &mut tx.ops {
            if op.kind == OpKind::Read && op.value == "__elle_null__" {
                if hist.list_append_keys.contains(&op.key) {
                    op.value = "[]".to_string();
                } else {
                    op.value = hist
                        .initial_values
                        .get(&op.key)
                        .cloned()
                        .unwrap_or_else(|| "0".to_string());
                }
            }
        }
    }

    Ok(hist)
}

fn parse_op_kind(v: Option<&HJson>, line: usize) -> Result<OpKind, Diagnostic> {
    match v.map(hjson_to_str).as_deref() {
        Some("read") | Some("r") | Some("get") => Ok(OpKind::Read),
        Some("write") | Some("w") | Some("set") | Some("put") => Ok(OpKind::Write),
        other => Err(Diagnostic::new(
            None,
            "E_HISTORY_PARSE",
            format!("line {line}: invalid op kind {other:?} (expected 'read' or 'write')"),
        )),
    }
}

pub fn format_consistency_report_json(rep: &ConsistencyReport) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    let _ = writeln!(out, "  \"model\": \"{}\",", rep.model.as_str());
    let _ = writeln!(out, "  \"ok\": {},", rep.ok);
    let _ = writeln!(
        out,
        "  \"operations_checked\": {},",
        rep.operations_checked
    );
    let _ = writeln!(
        out,
        "  \"transactions_checked\": {},",
        rep.transactions_checked
    );
    let _ = writeln!(out, "  \"dsg_edges\": {},", rep.dsg_edges);
    if let Some(ref order) = rep.witness_order {
        let items: Vec<String> = order.iter().map(|s| format!("\"{}\"", json_esc(s))).collect();
        let _ = writeln!(out, "  \"witness_order\": [{}],", items.join(", "));
    } else {
        out.push_str("  \"witness_order\": null,\n");
    }
    out.push_str("  \"violations\": [\n");
    for (i, v) in rep.violations.iter().enumerate() {
        let _ = writeln!(out, "    {{");
        let _ = writeln!(out, "      \"anomaly\": \"{}\",", json_esc(&v.anomaly));
        let _ = writeln!(
            out,
            "      \"description\": \"{}\",",
            json_esc(&v.description)
        );
        let _ = writeln!(
            out,
            "      \"cycle\": \"{}\"",
            json_esc(&format_cycle(&v.cycle))
        );
        let _ = writeln!(
            out,
            "    }}{}",
            if i + 1 < rep.violations.len() { "," } else { "" }
        );
    }
    out.push_str("  ]\n}\n");
    out
}

#[derive(Debug, Clone)]
enum HJson {
    Null,
    Bool(bool),
    Num(i64),
    Str(String),
    Arr(Vec<HJson>),
    Obj(BTreeMap<String, HJson>),
}

fn hjson_to_str(v: &HJson) -> String {
    match v {
        HJson::Str(s) => s.clone(),
        HJson::Num(n) => n.to_string(),
        HJson::Bool(b) => b.to_string(),
        HJson::Null => "null".to_string(),
        _ => String::new(),
    }
}

fn hjson_to_u64(v: &HJson) -> Option<u64> {
    match v {
        HJson::Num(n) if *n >= 0 => Some(*n as u64),
        HJson::Str(s) => s.parse().ok(),
        _ => None,
    }
}

fn parse_simple_json_object(src: &str) -> Result<BTreeMap<String, HJson>, String> {
    let mut p = HJsonParser {
        b: src.as_bytes(),
        i: 0,
    };
    match p.val()? {
        HJson::Obj(m) => Ok(m),
        _ => Err("expected JSON object".to_string()),
    }
}

struct HJsonParser<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> HJsonParser<'a> {
    fn ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\t' | b'\r' | b'\n') {
            self.i += 1;
        }
    }
    fn peek(&mut self) -> Option<u8> {
        self.ws();
        self.b.get(self.i).copied()
    }
    fn val(&mut self) -> Result<HJson, String> {
        match self.peek() {
            Some(b'{') => self.obj(),
            Some(b'[') => self.arr(),
            Some(b'"') => self.str().map(HJson::Str),
            Some(b't') if self.b[self.i..].starts_with(b"true") => {
                self.i += 4;
                Ok(HJson::Bool(true))
            }
            Some(b'f') if self.b[self.i..].starts_with(b"false") => {
                self.i += 5;
                Ok(HJson::Bool(false))
            }
            Some(b'n') if self.b[self.i..].starts_with(b"null") => {
                self.i += 4;
                Ok(HJson::Null)
            }
            Some(c) if c.is_ascii_digit() || c == b'-' => {
                let st = self.i;
                if c == b'-' {
                    self.i += 1;
                }
                while self.i < self.b.len() && self.b[self.i].is_ascii_digit() {
                    self.i += 1;
                }
                let s = std::str::from_utf8(&self.b[st..self.i]).map_err(|e| e.to_string())?;
                s.parse::<i64>()
                    .map(HJson::Num)
                    .map_err(|e| e.to_string())
            }
            other => Err(format!("unexpected token {other:?} at byte {}", self.i)),
        }
    }
    fn str(&mut self) -> Result<String, String> {
        self.ws();
        if self.b.get(self.i) != Some(&b'"') {
            return Err("expected '\"'".to_string());
        }
        self.i += 1;
        let mut out = String::new();
        while self.i < self.b.len() {
            let c = self.b[self.i];
            self.i += 1;
            if c == b'"' {
                return Ok(out);
            }
            if c == b'\\' && self.i < self.b.len() {
                let e = self.b[self.i];
                self.i += 1;
                match e {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'n' => out.push('\n'),
                    b't' => out.push('\t'),
                    other => out.push(other as char),
                }
            } else {
                out.push(c as char);
            }
        }
        Err("unterminated string".to_string())
    }
    fn arr(&mut self) -> Result<HJson, String> {
        self.i += 1;
        let mut out = Vec::new();
        if self.peek() == Some(b']') {
            self.i += 1;
            return Ok(HJson::Arr(out));
        }
        loop {
            out.push(self.val()?);
            match self.peek() {
                Some(b',') => self.i += 1,
                Some(b']') => {
                    self.i += 1;
                    return Ok(HJson::Arr(out));
                }
                _ => return Err("expected ',' or ']'".to_string()),
            }
        }
    }
    fn obj(&mut self) -> Result<HJson, String> {
        self.i += 1;
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.i += 1;
            return Ok(HJson::Obj(map));
        }
        loop {
            let k = self.str()?;
            self.ws();
            if self.b.get(self.i) != Some(&b':') {
                return Err("expected ':'".to_string());
            }
            self.i += 1;
            let v = self.val()?;
            map.insert(k, v);
            match self.peek() {
                Some(b',') => self.i += 1,
                Some(b'}') => {
                    self.i += 1;
                    return Ok(HJson::Obj(map));
                }
                _ => return Err("expected ',' or '}'".to_string()),
            }
        }
    }
}
