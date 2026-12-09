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
    Cas,
}

/// A single single-key operation in a session / KV history.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SessionOp {
    pub id: String,
    pub session: String,
    pub kind: OpKind,
    pub key: String,
    pub value: String,
    /// For `OpKind::Cas`: expected compare value before swapping to `value`.
    pub expected: Option<String>,
    /// For `OpKind::Cas`: `true` if `:ok` (swapped), `false` if `:fail` (compare mismatch).
    pub succeeded: bool,
    /// `true` for crashed / unreturned (`:info`) `Write` or `Cas` operations that may
    /// optionally linearize at any point `>= start` or never take effect.
    pub indeterminate: bool,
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

fn check_adya_isolation<'a>(
    history: &'a ConsistencyHistory,
    model: ConsistencyModel,
) -> ConsistencyReport {
    let mut violations = Vec::new();
    let txs = &history.transactions;
    let total_ops: usize = txs.iter().map(|t| t.ops.len()).sum();

    let tx_status: BTreeMap<&str, TxStatus> =
        txs.iter().map(|t| (t.id.as_str(), t.status)).collect();

    // Map `(key, value) -> (tx_id, is_final_write_in_tx, write_order_idx)` (zero-copy `&str`)
    let mut value_writer: BTreeMap<(&str, &str), (&str, bool, usize)> = BTreeMap::new();
    let mut inferred_versions: BTreeMap<&str, Vec<(&str, &str)>> = BTreeMap::new(); // key -> [(val, tx_id)]
    let mut committed_writers_by_key: BTreeMap<&str, Vec<(&str, &str)>> = BTreeMap::new();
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
                    (op.key.as_str(), op.value.as_str()),
                    (tx.id.as_str(), is_final, write_seq),
                );
                if tx.status == TxStatus::Committed && is_final {
                    inferred_versions
                        .entry(op.key.as_str())
                        .or_default()
                        .push((op.value.as_str(), tx.id.as_str()));
                    committed_writers_by_key
                        .entry(op.key.as_str())
                        .or_default()
                        .push((op.value.as_str(), tx.id.as_str()));
                }
                write_seq += 1;
            }
        }
    }

    // Resolve version order per key: explicit `history.version_order` takes precedence over
    // inferred committed-write order. Each entry is `(val, writer_tx_id)` prefixed with `"T_init"`.
    let mut key_versions: BTreeMap<&str, Vec<(&str, &str)>> = BTreeMap::new();
    let mut all_keys: BTreeSet<&str> = BTreeSet::new();
    for k in history.initial_values.keys() {
        all_keys.insert(k.as_str());
    }
    for k in history.version_order.keys() {
        all_keys.insert(k.as_str());
    }
    for k in inferred_versions.keys() {
        all_keys.insert(*k);
    }
    for tx in txs {
        for op in &tx.ops {
            all_keys.insert(op.key.as_str());
        }
    }

    for &key in &all_keys {
        let init_val = history
            .initial_values
            .get(key)
            .map(String::as_str)
            .unwrap_or("0");
        let mut chain = vec![(init_val, "T_init")];
        if let Some(explicit) = history.version_order.get(key) {
            for val in explicit {
                if val.as_str() == init_val && chain.len() == 1 {
                    continue;
                }
                if let Some(&(tx_id, _, _)) = value_writer.get(&(key, val.as_str())) {
                    chain.push((val.as_str(), tx_id));
                } else if let Some(tx) = txs.iter().find(|t| t.id == *val)
                    && let Some(wop) = tx
                        .ops
                        .iter()
                        .rev()
                        .find(|o| o.kind == OpKind::Write && o.key == key)
                {
                    chain.push((wop.value.as_str(), tx.id.as_str()));
                }
            }
        } else if let Some(inf) = inferred_versions.get(key) {
            for &(val, tid) in inf {
                if val != init_val || tid != "T_init" {
                    chain.push((val, tid));
                }
            }
        }
        key_versions.insert(key, chain);
    }

    // Build DSG edges over committed transactions (plus G1a/G1b/INTERNAL/fork checks).
    let mut edges: Vec<DepEdge> = Vec::new();
    let mut seen_edges: BTreeSet<(&str, &str, DepEdgeKind, &str)> = BTreeSet::new();
    let mut add_edge = |from: &'a str, to: &'a str, kind: DepEdgeKind, key: &'a str| {
        if from == to || from == "T_init" || to == "T_init" {
            return;
        }
        if seen_edges.insert((from, to, kind, key)) {
            edges.push(DepEdge {
                from: from.to_string(),
                to: to.to_string(),
                kind,
                key: key.to_string(),
            });
        }
    };

    // 1. `ww` edges from explicit Elle `list-append` pairs, unobserved-write tail inference,
    //    and intra-transaction WFR (`r(k)=v1` followed by `w(k)=v2` => `v1 << v2`).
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
        if let (Some(&(t1, _, _)), Some(&(t2, _, _))) = (
            value_writer.get(&(k.as_str(), v_prev.as_str())),
            value_writer.get(&(k.as_str(), v_next.as_str())),
        ) {
            add_edge(t1, t2, DepEdgeKind::Ww, k.as_str());
        }
    }

    // 1b. Elle `list-append` full-list checks (O(sum |L|) linear time!):
    //   - Aborted element hidden inside a longer observed list (`G1a`)
    //   - Forked / incompatible list prefixes on the same key (`G0`)
    //   - Unobserved-Write Tail Rule (Elle VLDB 2020 §3.2): if all observed lists on `k` are
    //     compatible prefixes of longest list `L_max = [..., v_last]`, then any committed final
    //     write `u` not in `L_max` MUST follow `v_last` (`v_last << u`)!
    let mut g1a_seen = false;
    let mut g1b_seen = false;
    if !history.list_observations.is_empty() {
        let mut by_key: BTreeMap<&str, Vec<(&str, &[String])>> = BTreeMap::new();
        for (tx_id, key, elems) in &history.list_observations {
            if !g1a_seen && model != ConsistencyModel::ReadUncommitted {
                for elem in elems {
                    if let Some(&(writer_tx, _, _)) =
                        value_writer.get(&(key.as_str(), elem.as_str()))
                        && writer_tx != tx_id.as_str()
                        && tx_status.get(writer_tx) == Some(&TxStatus::Aborted)
                    {
                        g1a_seen = true;
                        violations.push(ConsistencyViolation {
                            anomaly: "G1a".to_string(),
                            description: format!(
                                "Aborted Read (G1a): committed {tx_id} observed aborted element {key}={elem} from {writer_tx} inside list [{}]",
                                elems.join(", ")
                            ),
                            cycle: vec![DepEdge {
                                from: writer_tx.to_string(),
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
            let Some(&(t_max, list_max)) = obs_list.iter().max_by_key(|(_, l)| l.len()) else {
                continue;
            };
            let mut key_forked = false;
            for &(t_a, list_a) in &obs_list {
                if let Some(div) = (0..list_a.len()).find(|&idx| list_a[idx] != list_max[idx]) {
                    key_forked = true;
                    if !fork_reported {
                        let mut witness = Vec::new();
                        let va = list_a[div].as_str();
                        let vb = list_max[div].as_str();
                        if let (Some(&(wa, _, _)), Some(&(wb, _, _))) =
                            (value_writer.get(&(key, va)), value_writer.get(&(key, vb)))
                            && wa != wb
                        {
                            witness.push(DepEdge {
                                from: wa.to_string(),
                                to: wb.to_string(),
                                kind: DepEdgeKind::Ww,
                                key: key.to_string(),
                            });
                            witness.push(DepEdge {
                                from: wb.to_string(),
                                to: wa.to_string(),
                                kind: DepEdgeKind::Ww,
                                key: key.to_string(),
                            });
                        }
                        violations.push(ConsistencyViolation {
                            anomaly: "G0".to_string(),
                            description: format!(
                                "Incompatible list-append order (forked version history on '{key}'): {t_a} observed [{}] vs {t_max} observed [{}]",
                                list_a.join(", "),
                                list_max.join(", ")
                            ),
                            cycle: witness,
                        });
                        fork_reported = true;
                    }
                    break;
                }
            }

            // Elle Unobserved-Write Tail Rule: every committed append `u` missing from `list_max`
            // strictly follows `list_max.last()`.
            if !key_forked
                && let Some(v_last) = list_max.last().map(String::as_str)
                && let Some(writers) = committed_writers_by_key.get(key)
            {
                let obs_set: BTreeSet<&str> = list_max.iter().map(String::as_str).collect();
                let last_writer = value_writer.get(&(key, v_last)).map(|&(t, _, _)| t);
                for &(u_val, u_tx) in writers {
                    if !obs_set.contains(u_val) {
                        keys_with_explicit_ww.insert(key);
                        ww_successors
                            .entry((key, v_last))
                            .or_default()
                            .insert(u_val);
                        ww_has_pred.insert((key, u_val));
                        if let Some(lw) = last_writer {
                            add_edge(lw, u_tx, DepEdgeKind::Ww, key);
                        }
                    }
                }
            }
        }
    }

    // 1c. Intra-transaction internal consistency (`INTERNAL`: broken RYW at RC+, non-repeatable
    //     read at SI+) & intra-tx WFR version order (`r(k)=v1` then `w(k)=v2` => `v1 << v2`).
    let mut wfr_successors: BTreeMap<(&str, &str), BTreeSet<&str>> = BTreeMap::new();
    let mut internal_seen = false;
    for tx in txs {
        if tx.status != TxStatus::Committed {
            continue;
        }
        let mut last_seen: BTreeMap<&str, (&str, bool)> = BTreeMap::new();
        for op in &tx.ops {
            let k = op.key.as_str();
            let v = op.value.as_str();
            match op.kind {
                OpKind::Read => {
                    if let Some(&(prev_v, was_write)) = last_seen.get(k)
                        && prev_v != v
                        && !internal_seen
                    {
                        if was_write && model != ConsistencyModel::ReadUncommitted {
                            internal_seen = true;
                            violations.push(ConsistencyViolation {
                                anomaly: "INTERNAL".to_string(),
                                description: format!(
                                    "Internal Read-Your-Writes violation in {}: wrote {k}={prev_v} then read {k}={v}",
                                    tx.id
                                ),
                                cycle: Vec::new(),
                            });
                        } else if !was_write
                            && matches!(
                                model,
                                ConsistencyModel::SnapshotIsolation | ConsistencyModel::Serializable
                            )
                        {
                            internal_seen = true;
                            violations.push(ConsistencyViolation {
                                anomaly: "INTERNAL".to_string(),
                                description: format!(
                                    "Internal non-repeatable read in {}: read {k}={prev_v} then read {k}={v}",
                                    tx.id
                                ),
                                cycle: Vec::new(),
                            });
                        }
                    }
                    last_seen.insert(k, (v, false));
                }
                OpKind::Write => {
                    if !history.list_append_keys.contains(k)
                        && let Some(&(prev_v, false)) = last_seen.get(k)
                        && prev_v != v
                    {
                        wfr_successors.entry((k, prev_v)).or_default().insert(v);
                        if let Some(&(prev_writer, _, _)) = value_writer.get(&(k, prev_v))
                            && tx_status.get(prev_writer) == Some(&TxStatus::Committed)
                        {
                            add_edge(prev_writer, tx.id.as_str(), DepEdgeKind::Ww, k);
                        }
                    }
                    last_seen.insert(k, (v, true));
                }
                OpKind::Cas => {}
            }
        }
    }

    for (&key, chain) in &key_versions {
        if keys_with_explicit_ww.contains(key) || history.list_append_keys.contains(key) {
            continue;
        }
        for pair in chain.windows(2) {
            let (_, t1) = pair[0];
            let (_, t2) = pair[1];
            add_edge(t1, t2, DepEdgeKind::Ww, key);
        }
    }

    // Pre-index predecessor-less head committed writers per `list-append` key for O(1) `"[]"` reads.
    let mut head_writers_by_key: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (&key, writers) in &committed_writers_by_key {
        if keys_with_explicit_ww.contains(key) || history.list_append_keys.contains(key) {
            let heads: Vec<&str> = writers
                .iter()
                .filter(|&&(v, _)| !ww_has_pred.contains(&(key, v)))
                .map(|&(_, tid)| tid)
                .collect();
            head_writers_by_key.insert(key, heads);
        }
    }

    // 2. `wr`, `rw`, `G1a` (Aborted Read), and `G1b` (Intermediate Read) from every read op.
    for tx in txs {
        if tx.status != TxStatus::Committed {
            continue;
        }
        for op in &tx.ops {
            if op.kind != OpKind::Read {
                continue;
            }
            let k = op.key.as_str();
            let v = op.value.as_str();
            if let Some(&(writer_tx, is_final, _)) = value_writer.get(&(k, v))
                && writer_tx != tx.id.as_str()
            {
                let w_status = tx_status.get(writer_tx).copied();
                if w_status == Some(TxStatus::Aborted) {
                    if !g1a_seen && model != ConsistencyModel::ReadUncommitted {
                        g1a_seen = true;
                        violations.push(ConsistencyViolation {
                            anomaly: "G1a".to_string(),
                            description: format!(
                                "Aborted Read (G1a): committed {} read {k}={v} written by aborted {writer_tx}",
                                tx.id
                            ),
                            cycle: vec![DepEdge {
                                from: writer_tx.to_string(),
                                to: tx.id.clone(),
                                kind: DepEdgeKind::Wr,
                                key: op.key.clone(),
                            }],
                        });
                    }
                    continue;
                }
                if !is_final && !g1b_seen && model != ConsistencyModel::ReadUncommitted {
                    g1b_seen = true;
                    violations.push(ConsistencyViolation {
                        anomaly: "G1b".to_string(),
                        description: format!(
                            "Intermediate Read (G1b): committed {} read intermediate overwritten value {k}={v} from {writer_tx}",
                            tx.id
                        ),
                        cycle: vec![DepEdge {
                            from: writer_tx.to_string(),
                            to: tx.id.clone(),
                            kind: DepEdgeKind::Wr,
                            key: op.key.clone(),
                        }],
                    });
                }
                add_edge(writer_tx, tx.id.as_str(), DepEdgeKind::Wr, k);
            }

            // `rw` anti-dependency:
            if keys_with_explicit_ww.contains(k) || history.list_append_keys.contains(k) {
                if v == "[]" {
                    if let Some(heads) = head_writers_by_key.get(k) {
                        for &writer_tx in heads {
                            if writer_tx != tx.id.as_str() {
                                add_edge(tx.id.as_str(), writer_tx, DepEdgeKind::Rw, k);
                            }
                        }
                    }
                } else if let Some(next_vals) = ww_successors.get(&(k, v)) {
                    for &nv in next_vals {
                        if let Some(&(next_writer, _, _)) = value_writer.get(&(k, nv))
                            && next_writer != tx.id.as_str()
                        {
                            add_edge(tx.id.as_str(), next_writer, DepEdgeKind::Rw, k);
                        }
                    }
                }
            } else {
                if let Some(chain) = key_versions.get(k)
                    && let Some(pos) = chain.iter().position(|&(cv, _)| cv == v)
                {
                    for &(_, next_writer) in &chain[pos + 1..] {
                        if next_writer != tx.id.as_str() {
                            add_edge(tx.id.as_str(), next_writer, DepEdgeKind::Rw, k);
                            break; // direct item anti-dependency to immediate successor version
                        }
                    }
                }
                if let Some(next_vals) = wfr_successors.get(&(k, v)) {
                    for &nv in next_vals {
                        if let Some(&(next_writer, _, _)) = value_writer.get(&(k, nv))
                            && next_writer != tx.id.as_str()
                        {
                            add_edge(tx.id.as_str(), next_writer, DepEdgeKind::Rw, k);
                        }
                    }
                }
            }
        }
    }

    // 3. Cycle detection stratified by Adya / Cerone-Gotsman anomaly class (O(V + E) Tarjan SCC):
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

    // G-SI (Snapshot Isolation — Adya / Cerone-Gotsman `G-nonadjacent` subsuming `G-single` / Lost Update):
    // Any cycle in ww ∪ wr ∪ rw containing >=1 `rw` edge and NO two consecutive (adjacent) `rw` edges!
    if matches!(
        model,
        ConsistencyModel::SnapshotIsolation | ConsistencyModel::Serializable
    ) {
        let all_refs: Vec<&DepEdge> = edges.iter().collect();
        if let Some(cyc) = find_shortest_nonadjacent_rw_cycle(&all_refs) {
            violations.push(ConsistencyViolation {
                anomaly: "G-SI".to_string(),
                description: format!(
                    "Snapshot Isolation anomaly (G-SI / non-adjacent rw cycle): {}",
                    format_cycle(&cyc)
                ),
                cycle: cyc,
            });
        }
    }

    // G2-item (Serializable): any cycle in ww ∪ wr ∪ rw (catches Write Skew with adjacent `rw` edges!)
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
                        OpKind::Cas => {
                            if op.succeeded {
                                last_write.insert(op.key.as_str(), op);
                            }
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

/// Exact Wing-Gong / Porcupine memoized frontier search for Sequential or Linearizable total order.
/// Supports `Read`, `Write`, `Cas` (`ok` / `fail`), and unreturned/crashed (`indeterminate`) ops.
/// Uses exact Greedy Non-Mutating Reduction (for enabled `Read` & failed `Cas`), key partitioning
/// under `Linearizable`, and compact bitset + interned-u32 memoization.
fn search_linearization(history: &ConsistencyHistory, enforce_rt: bool) -> Option<Vec<String>> {
    let ops = &history.session_ops;
    if ops.is_empty() {
        return Some(Vec::new());
    }
    // Under Linearizability (`enforce_rt`), distinct keys do not share register state and all
    // real-time constraints are captured by `[start, end]`, so keys linearize independently!
    if enforce_rt {
        let mut by_key: BTreeMap<&str, Vec<&SessionOp>> = BTreeMap::new();
        for op in ops {
            by_key.entry(op.key.as_str()).or_default().push(op);
        }
        if by_key.len() > 1 {
            let mut combined = Vec::with_capacity(ops.len());
            for key_ops in by_key.values() {
                let sub = search_linearization_slice(key_ops, &history.initial_values, true)?;
                combined.extend(sub);
            }
            return Some(combined);
        }
    }
    let refs: Vec<&SessionOp> = ops.iter().collect();
    search_linearization_slice(&refs, &history.initial_values, enforce_rt)
}

struct CompactOp {
    orig_id: String,
    key: usize,
    kind: OpKind,
    val: u32,
    expected: u32,
    succeeded: bool,
    indeterminate: bool,
    start: u64,
    end: u64,
}

fn search_linearization_slice<'a>(
    raw_ops: &[&'a SessionOp],
    initial_values: &'a BTreeMap<String, String>,
    enforce_rt: bool,
) -> Option<Vec<String>> {
    let n = raw_ops.len();
    if n == 0 {
        return Some(Vec::new());
    }

    // Sort indices by `(end, start, orig_idx)` so completed ops precede indeterminate (`u64::MAX`).
    let mut perm: Vec<usize> = (0..n).collect();
    perm.sort_by_key(|&i| (raw_ops[i].end, raw_ops[i].start, i));
    let mut inv_perm = vec![0usize; n];
    for (sorted_pos, &orig_idx) in perm.iter().enumerate() {
        inv_perm[orig_idx] = sorted_pos;
    }

    // Intern keys & values into compact `usize`/`u32` IDs.
    let mut key_intern: BTreeMap<&'a str, usize> = BTreeMap::new();
    let mut val_intern: BTreeMap<&'a str, u32> = BTreeMap::new();
    let mut next_val_id = 0u32;
    let mut intern_val = |s: &'a str| -> u32 {
        if let Some(&id) = val_intern.get(s) {
            id
        } else {
            let id = next_val_id;
            next_val_id += 1;
            val_intern.insert(s, id);
            id
        }
    };

    for op in raw_ops {
        let len = key_intern.len();
        key_intern.entry(op.key.as_str()).or_insert(len);
    }
    let num_keys = key_intern.len();
    let mut init_kv = vec![0u32; num_keys];
    for (&k, &kid) in &key_intern {
        let iv = initial_values
            .get(k)
            .map(String::as_str)
            .unwrap_or("0");
        init_kv[kid] = intern_val(iv);
    }

    let mut cops: Vec<CompactOp> = Vec::with_capacity(n);
    let mut rem_required = 0usize;
    for &orig_idx in &perm {
        let op = raw_ops[orig_idx];
        let kid = key_intern[op.key.as_str()];
        let val = intern_val(op.value.as_str());
        let expected = op
            .expected
            .as_deref()
            .map(&mut intern_val)
            .unwrap_or(0);
        if !op.indeterminate {
            rem_required += 1;
        }
        cops.push(CompactOp {
            orig_id: op.id.clone(),
            key: kid,
            kind: op.kind,
            val,
            expected,
            succeeded: op.succeeded,
            indeterminate: op.indeterminate,
            start: op.start,
            end: op.end,
        });
    }

    let words = n.div_ceil(64);
    let mut prereq_masks: Vec<Vec<u64>> = vec![vec![0u64; words]; n];
    // 1. Session order (`so`) on original program order
    let mut last_in_sess: BTreeMap<&str, usize> = BTreeMap::new();
    for (orig_idx, op) in raw_ops.iter().enumerate() {
        let cur_s = inv_perm[orig_idx];
        if let Some(&prev_s) = last_in_sess.get(op.session.as_str())
            && !cops[prev_s].indeterminate
        {
            prereq_masks[cur_s][prev_s / 64] |= 1u64 << (prev_s % 64);
        }
        if !op.indeterminate {
            last_in_sess.insert(op.session.as_str(), cur_s);
        }
    }
    // 2. Real-time order (`rt`): `!i.indeterminate && i.end < j.start => i <_rt j`
    if enforce_rt {
        for i in 0..n {
            if cops[i].indeterminate {
                continue;
            }
            for j in 0..n {
                if i != j && cops[i].end < cops[j].start {
                    prereq_masks[j][i / 64] |= 1u64 << (i % 64);
                }
            }
        }
    }

    let mut done = vec![0u64; words];
    let mut order: Vec<usize> = Vec::with_capacity(n);
    let mut failed_memo: BTreeSet<(Vec<u64>, Vec<u32>)> = BTreeSet::new();

    if dfs_linearize(
        &cops,
        &prereq_masks,
        &mut done,
        &mut init_kv,
        rem_required,
        &mut order,
        &mut failed_memo,
        enforce_rt,
    ) {
        Some(order.into_iter().map(|i| cops[i].orig_id.clone()).collect())
    } else {
        None
    }
}

#[inline]
fn bit_is_set(bits: &[u64], idx: usize) -> bool {
    (bits[idx / 64] & (1u64 << (idx % 64))) != 0
}

#[inline]
fn bit_set(bits: &mut [u64], idx: usize) {
    bits[idx / 64] |= 1u64 << (idx % 64);
}

#[inline]
fn bit_clear(bits: &mut [u64], idx: usize) {
    bits[idx / 64] &= !(1u64 << (idx % 64));
}

#[inline]
fn prereqs_met(mask: &[u64], done: &[u64]) -> bool {
    for (&m, &d) in mask.iter().zip(done.iter()) {
        if (m & !d) != 0 {
            return false;
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn dfs_linearize(
    ops: &[CompactOp],
    prereq_masks: &[Vec<u64>],
    done: &mut [u64],
    kv: &mut [u32],
    mut rem_required: usize,
    order: &mut Vec<usize>,
    failed_memo: &mut BTreeSet<(Vec<u64>, Vec<u32>)>,
    enforce_rt: bool,
) -> bool {
    // Exact Greedy Non-Mutating Reduction: any enabled completed `Read` (matching `kv`)
    // or failed `Cas` (`kv != expected`) strictly dominates deferring it!
    let mut greedy_taken: Vec<usize> = Vec::new();
    loop {
        if rem_required == 0 {
            return true;
        }
        let mut progressed = false;
        for i in 0..ops.len() {
            if bit_is_set(done, i) || ops[i].indeterminate {
                continue;
            }
            let op = &ops[i];
            let is_enabled_noop = match op.kind {
                OpKind::Read => kv[op.key] == op.val,
                OpKind::Cas => !op.succeeded && kv[op.key] != op.expected,
                OpKind::Write => false,
            };
            if is_enabled_noop && prereqs_met(&prereq_masks[i], done) {
                bit_set(done, i);
                order.push(i);
                greedy_taken.push(i);
                rem_required -= 1;
                progressed = true;
            }
        }
        if !progressed {
            break;
        }
    }

    if rem_required == 0 {
        return true;
    }

    const MEMO_BUDGET: usize = 500_000;
    if failed_memo.len() >= MEMO_BUDGET {
        for i in greedy_taken.into_iter().rev() {
            order.pop();
            bit_clear(done, i);
        }
        return false;
    }

    let memo_key = (done.to_vec(), kv.to_vec());
    if failed_memo.contains(&memo_key) {
        for i in greedy_taken.into_iter().rev() {
            order.pop();
            bit_clear(done, i);
        }
        return false;
    }

    // Earliest completion time of any remaining required op (`ops` is sorted by `end`)
    let min_end = if enforce_rt {
        ops.iter()
            .enumerate()
            .find(|&(idx, o)| !o.indeterminate && !bit_is_set(done, idx))
            .map(|(_, o)| o.end)
            .unwrap_or(u64::MAX)
    } else {
        u64::MAX
    };

    for i in 0..ops.len() {
        if bit_is_set(done, i) {
            continue;
        }
        let op = &ops[i];
        if enforce_rt && op.start > min_end {
            continue;
        }
        if !prereqs_met(&prereq_masks[i], done) {
            continue;
        }
        match op.kind {
            OpKind::Read => {
                // Matching reads were already greedily taken above; non-matching reads cannot run.
            }
            OpKind::Write => {
                // An indeterminate write that doesn't change state has no dependents & isn't required.
                if op.indeterminate && kv[op.key] == op.val {
                    continue;
                }
                let prev = kv[op.key];
                kv[op.key] = op.val;
                bit_set(done, i);
                order.push(i);
                let next_rem = rem_required - usize::from(!op.indeterminate);
                if dfs_linearize(
                    ops,
                    prereq_masks,
                    done,
                    kv,
                    next_rem,
                    order,
                    failed_memo,
                    enforce_rt,
                ) {
                    return true;
                }
                order.pop();
                bit_clear(done, i);
                kv[op.key] = prev;
            }
            OpKind::Cas => {
                if !op.succeeded {
                    // Failed CAS was already greedily taken if `kv != expected`; if `kv == expected`, cannot run.
                    continue;
                }
                if kv[op.key] != op.expected {
                    continue;
                }
                if op.indeterminate && kv[op.key] == op.val {
                    continue;
                }
                let prev = kv[op.key];
                kv[op.key] = op.val;
                bit_set(done, i);
                order.push(i);
                let next_rem = rem_required - usize::from(!op.indeterminate);
                if dfs_linearize(
                    ops,
                    prereq_masks,
                    done,
                    kv,
                    next_rem,
                    order,
                    failed_memo,
                    enforce_rt,
                ) {
                    return true;
                }
                order.pop();
                bit_clear(done, i);
                kv[op.key] = prev;
            }
        }
    }

    failed_memo.insert(memo_key);
    for i in greedy_taken.into_iter().rev() {
        order.pop();
        bit_clear(done, i);
    }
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

/// Iterative Tarjan's Strongly Connected Components in `O(V + E)` (stack-safe on 500k+ nodes).
/// Returns all non-trivial SCCs (`|SCC| >= 2` or containing a self-loop).
fn tarjan_nontrivial_sccs(num_nodes: usize, adj: &[Vec<(usize, usize)>]) -> Vec<Vec<usize>> {
    let mut index_counter = 0usize;
    let mut indices = vec![usize::MAX; num_nodes];
    let mut lowlink = vec![0usize; num_nodes];
    let mut on_stack = vec![false; num_nodes];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut sccs: Vec<Vec<usize>> = Vec::new();

    for start in 0..num_nodes {
        if indices[start] != usize::MAX {
            continue;
        }
        indices[start] = index_counter;
        lowlink[start] = index_counter;
        index_counter += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));

        while let Some((u, edge_pos)) = call_stack.pop() {
            if edge_pos < adj[u].len() {
                call_stack.push((u, edge_pos + 1));
                let (v, _) = adj[u][edge_pos];
                if indices[v] == usize::MAX {
                    indices[v] = index_counter;
                    lowlink[v] = index_counter;
                    index_counter += 1;
                    tarjan_stack.push(v);
                    on_stack[v] = true;
                    call_stack.push((v, 0));
                } else if on_stack[v] {
                    lowlink[u] = lowlink[u].min(indices[v]);
                }
            } else {
                if let Some(&(parent, _)) = call_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[u]);
                }
                if lowlink[u] == indices[u] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == u {
                            break;
                        }
                    }
                    let has_self_loop =
                        comp.len() == 1 && adj[u].iter().any(|&(v, _)| v == u);
                    if comp.len() >= 2 || has_self_loop {
                        sccs.push(comp);
                    }
                }
            }
        }
    }
    sccs
}

/// Shortest directed cycle via `O(V + E)` Tarjan SCC condensation + bounded BFS inside the
/// smallest non-trivial SCC (eliminates `O(V^2)` blowup on 100k+ transaction histories).
fn find_shortest_cycle(edges: &[&DepEdge]) -> Option<Vec<DepEdge>> {
    if edges.is_empty() {
        return None;
    }
    let mut node_id: BTreeMap<&str, usize> = BTreeMap::new();
    let mut adj: Vec<Vec<(usize, usize)>> = Vec::new();
    for (eidx, e) in edges.iter().enumerate() {
        let u = if let Some(&id) = node_id.get(e.from.as_str()) {
            id
        } else {
            let id = adj.len();
            node_id.insert(e.from.as_str(), id);
            adj.push(Vec::new());
            id
        };
        let v = if let Some(&id) = node_id.get(e.to.as_str()) {
            id
        } else {
            let id = adj.len();
            node_id.insert(e.to.as_str(), id);
            adj.push(Vec::new());
            id
        };
        adj[u].push((v, eidx));
    }

    let mut sccs = tarjan_nontrivial_sccs(adj.len(), &adj);
    if sccs.is_empty() {
        return None;
    }
    // Search the smallest non-trivial SCC first (yields the tightest human-readable cycle fastest).
    sccs.sort_by_key(Vec::len);
    let target_scc = &sccs[0];
    let mut in_scc = vec![false; adj.len()];
    for &u in target_scc {
        in_scc[u] = true;
    }

    const MAX_BFS_SEEDS: usize = 64;
    let mut best: Option<Vec<usize>> = None;
    let mut parent: Vec<(usize, usize)> = vec![(usize::MAX, usize::MAX); adj.len()];
    let mut visited_gen = vec![0u32; adj.len()];
    let mut gen_id = 0u32;

    for &start in target_scc.iter().take(MAX_BFS_SEEDS) {
        gen_id += 1;
        let mut q: VecDeque<(usize, usize)> = VecDeque::new();
        let best_len = best.as_ref().map_or(usize::MAX, Vec::len);
        for &(v, eidx) in &adj[start] {
            if !in_scc[v] {
                continue;
            }
            if v == start {
                return Some(vec![edges[eidx].clone()]);
            }
            if visited_gen[v] != gen_id {
                visited_gen[v] = gen_id;
                parent[v] = (start, eidx);
                if 1 < best_len {
                    q.push_back((v, 1));
                }
            }
        }
        'bfs: while let Some((u, dist)) = q.pop_front() {
            if dist + 1 >= best_len {
                break;
            }
            for &(v, eidx) in &adj[u] {
                if !in_scc[v] {
                    continue;
                }
                if v == start {
                    let mut cyc = vec![eidx];
                    let mut cur = u;
                    while cur != start {
                        let (prev, pe) = parent[cur];
                        cyc.push(pe);
                        cur = prev;
                    }
                    cyc.reverse();
                    if best.as_ref().is_none_or(|b| cyc.len() < b.len()) {
                        best = Some(cyc);
                    }
                    break 'bfs;
                }
                if visited_gen[v] != gen_id {
                    visited_gen[v] = gen_id;
                    parent[v] = (u, eidx);
                    q.push_back((v, dist + 1));
                }
            }
        }
        if best.as_ref().is_some_and(|b| b.len() <= 2) {
            break;
        }
    }

    best.map(|idxs| idxs.into_iter().map(|i| edges[i].clone()).collect())
}

/// Exact Adya / Cerone-Gotsman `G-nonadjacent` Snapshot Isolation cycle detector in `O(V + E)`:
/// Finds a shortest directed cycle containing >=1 `rw` edge and NO two consecutive (adjacent)
/// `rw` edges (subsuming `G-single` / Lost Update while allowing Write Skew `rw-rw` cycles).
///
/// Exact 2-state graph reduction:
/// - state `2*u`     (`last_was_rw = 0`): may take any `ww`/`wr` (-> `2*v`) or `rw` (-> `2*v + 1`).
/// - state `2*u + 1` (`last_was_rw = 1`): may ONLY take `ww`/`wr` (-> `2*v`), NEVER `rw`!
///
/// A non-trivial SCC in this `2V`-node graph contains a `G-SI` cycle iff it contains at least one
/// odd state `2*u + 1`.
fn find_shortest_nonadjacent_rw_cycle(edges: &[&DepEdge]) -> Option<Vec<DepEdge>> {
    if edges.is_empty() {
        return None;
    }
    let mut node_id: BTreeMap<&str, usize> = BTreeMap::new();
    let mut num_nodes = 0usize;
    let mut mapped: Vec<(usize, usize, usize)> = Vec::with_capacity(edges.len());
    for (eidx, e) in edges.iter().enumerate() {
        let u = *node_id.entry(e.from.as_str()).or_insert_with(|| {
            let id = num_nodes;
            num_nodes += 1;
            id
        });
        let v = *node_id.entry(e.to.as_str()).or_insert_with(|| {
            let id = num_nodes;
            num_nodes += 1;
            id
        });
        mapped.push((u, v, eidx));
    }

    let total_states = num_nodes * 2;
    let mut adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); total_states];
    for (u, v, eidx) in mapped {
        if edges[eidx].kind == DepEdgeKind::Rw {
            adj[2 * u].push((2 * v + 1, eidx));
        } else {
            adj[2 * u].push((2 * v, eidx));
            adj[2 * u + 1].push((2 * v, eidx));
        }
    }

    let mut sccs: Vec<Vec<usize>> = tarjan_nontrivial_sccs(total_states, &adj)
        .into_iter()
        .filter(|comp| comp.iter().any(|&st| st % 2 == 1))
        .collect();
    if sccs.is_empty() {
        return None;
    }
    sccs.sort_by_key(Vec::len);
    let target_scc = &sccs[0];
    let mut in_scc = vec![false; total_states];
    for &s in target_scc {
        in_scc[s] = true;
    }

    const MAX_BFS_SEEDS: usize = 64;
    let mut best: Option<Vec<usize>> = None;
    let mut parent: Vec<(usize, usize)> = vec![(usize::MAX, usize::MAX); total_states];
    let mut visited_gen = vec![0u32; total_states];
    let mut gen_id = 0u32;

    // Seed exclusively from odd states (`2*u + 1`), guaranteeing every found cycle uses >=1 `rw` edge!
    for &start in target_scc.iter().filter(|&&s| s % 2 == 1).take(MAX_BFS_SEEDS) {
        gen_id += 1;
        let mut q: VecDeque<(usize, usize)> = VecDeque::new();
        let best_len = best.as_ref().map_or(usize::MAX, Vec::len);
        for &(v, eidx) in &adj[start] {
            if !in_scc[v] {
                continue;
            }
            if v == start {
                return Some(vec![edges[eidx].clone()]);
            }
            if visited_gen[v] != gen_id {
                visited_gen[v] = gen_id;
                parent[v] = (start, eidx);
                if 1 < best_len {
                    q.push_back((v, 1));
                }
            }
        }
        'bfs: while let Some((u, dist)) = q.pop_front() {
            if dist + 1 >= best_len {
                break;
            }
            for &(v, eidx) in &adj[u] {
                if !in_scc[v] {
                    continue;
                }
                if v == start {
                    let mut cyc = vec![eidx];
                    let mut cur = u;
                    while cur != start {
                        let (prev, pe) = parent[cur];
                        cyc.push(pe);
                        cur = prev;
                    }
                    cyc.reverse();
                    if best.as_ref().is_none_or(|b| cyc.len() < b.len()) {
                        best = Some(cyc);
                    }
                    break 'bfs;
                }
                if visited_gen[v] != gen_id {
                    visited_gen[v] = gen_id;
                    parent[v] = (u, eidx);
                    q.push_back((v, dist + 1));
                }
            }
        }
        if best.as_ref().is_some_and(|b| b.len() <= 2) {
            break;
        }
    }

    best.map(|idxs| idxs.into_iter().map(|i| edges[i].clone()).collect())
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
    // Track in-flight Jepsen KV `invoke` per process ->
    // `(start_ts, opt_key, kind, expected_opt, value_str, id_hint)`
    type PendingKvInvoke = (u64, Option<String>, OpKind, Option<String>, String, Option<String>);
    let mut pending_kv_invoke: BTreeMap<String, PendingKvInvoke> = BTreeMap::new();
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

        // Jepsen / Elle event auto-detection whenever `"type"` is in `invoke|ok|fail|info`
        // (supports omitted `"f"` on Elle `txn`, `:process :nemesis` fault events, and `:cas`).
        if let Some(ty_v) = obj.get("type") {
            let ev_type = hjson_to_str(ty_v).to_ascii_lowercase();
            if matches!(ev_type.as_str(), "invoke" | "ok" | "fail" | "info") {
                if obj
                    .get("process")
                    .map(|p| hjson_to_str(p).eq_ignore_ascii_case("nemesis"))
                    .unwrap_or(false)
                {
                    continue;
                }
                let ev_f_opt = obj
                    .get("f")
                    .map(|f| hjson_to_str(f).to_ascii_lowercase())
                    .filter(|s| !s.is_empty() && s != "null");
                let inferred_txn = ev_f_opt.is_none()
                    && matches!(
                        obj.get("value"),
                        Some(HJson::Arr(items))
                            if items.is_empty() || matches!(items.first(), Some(HJson::Arr(_)))
                    );
                let ev_f = if inferred_txn {
                    "txn".to_string()
                } else if let Some(f) = ev_f_opt {
                    f
                } else {
                    continue;
                };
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
                                            last_seen_list_tail
                                                .insert(key.clone(), observed.clone());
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

                // Case 2: Jepsen KV / CAS Register (`read` | `write` | `cas`)
                let kv_kind = match ev_f.as_str() {
                    "read" | "r" | "get" => Some(OpKind::Read),
                    "write" | "w" | "set" | "put" => Some(OpKind::Write),
                    "cas" | "compare-and-swap" | "compare_and_swap" => Some(OpKind::Cas),
                    _ => None,
                };
                if let Some(kind) = kv_kind {
                    let (key_opt, expected_opt, val_str, saw_null_val) = if kind == OpKind::Cas {
                        // Support `{"key":"x","value":[from,to]}`, `{"value":[from,to]}`, or `{"value":["x",from,to]}`
                        if let Some(k) = obj.get("key") {
                            if let Some(HJson::Arr(pair)) = obj.get("value")
                                && pair.len() >= 2
                            {
                                (
                                    Some(hjson_to_str(k)),
                                    Some(hjson_to_str(&pair[0])),
                                    hjson_to_str(&pair[1]),
                                    false,
                                )
                            } else {
                                (Some(hjson_to_str(k)), None, String::new(), false)
                            }
                        } else if let Some(HJson::Arr(arr)) = obj.get("value") {
                            if arr.len() >= 3 {
                                (
                                    Some(hjson_to_str(&arr[0])),
                                    Some(hjson_to_str(&arr[1])),
                                    hjson_to_str(&arr[2]),
                                    false,
                                )
                            } else if arr.len() == 2 {
                                (
                                    None,
                                    Some(hjson_to_str(&arr[0])),
                                    hjson_to_str(&arr[1]),
                                    false,
                                )
                            } else {
                                (None, None, String::new(), false)
                            }
                        } else {
                            (None, None, String::new(), false)
                        }
                    } else if let Some(k) = obj.get("key") {
                        let (v, is_null) = match obj.get("value") {
                            Some(HJson::Null) | None => ("null".to_string(), true),
                            Some(other) => (hjson_to_str(other), false),
                        };
                        (Some(hjson_to_str(k)), None, v, is_null)
                    } else if let Some(HJson::Arr(pair)) = obj.get("value")
                        && pair.len() >= 2
                    {
                        let (v, is_null) = match &pair[1] {
                            HJson::Null => ("null".to_string(), true),
                            other => (hjson_to_str(other), false),
                        };
                        (Some(hjson_to_str(&pair[0])), None, v, is_null)
                    } else {
                        let (v, is_null) = match obj.get("value") {
                            Some(HJson::Null) | None => ("null".to_string(), true),
                            Some(other) => (hjson_to_str(other), false),
                        };
                        (None, None, v, is_null)
                    };

                    let id_hint = obj
                        .get("index")
                        .map(|ix| format!("op{}", hjson_to_str(ix)));

                    match ev_type.as_str() {
                        "invoke" => {
                            pending_kv_invoke.insert(
                                proc_id,
                                (ts, key_opt, kind, expected_opt, val_str, id_hint),
                            );
                        }
                        "ok" => {
                            let (start, inv_key, _, inv_exp, inv_val, _) = pending_kv_invoke
                                .remove(&proc_id)
                                .unwrap_or((ts, None, kind, None, String::new(), None));
                            let key = key_opt
                                .or(inv_key)
                                .unwrap_or_else(|| "_reg".to_string());
                            let final_val = if val_str.is_empty() && !inv_val.is_empty() {
                                inv_val
                            } else {
                                val_str
                            };
                            if kind == OpKind::Read && saw_null_val {
                                hist.initial_values
                                    .entry(key.clone())
                                    .or_insert_with(|| "null".to_string());
                            }
                            auto_id += 1;
                            let id = id_hint.unwrap_or_else(|| format!("op{auto_id}"));
                            hist.session_ops.push(SessionOp {
                                id,
                                session: proc_id,
                                kind,
                                key,
                                value: final_val,
                                expected: expected_opt.or(inv_exp),
                                succeeded: true,
                                indeterminate: false,
                                start,
                                end: ts.max(start),
                            });
                        }
                        "fail" => {
                            let inv = pending_kv_invoke.remove(&proc_id);
                            if kind == OpKind::Cas {
                                let (start, inv_key, _, inv_exp, inv_val, _) = inv.unwrap_or((
                                    ts,
                                    None,
                                    kind,
                                    None,
                                    String::new(),
                                    None,
                                ));
                                let key = key_opt
                                    .or(inv_key)
                                    .unwrap_or_else(|| "_reg".to_string());
                                let final_val = if val_str.is_empty() {
                                    inv_val
                                } else {
                                    val_str
                                };
                                auto_id += 1;
                                let id = id_hint.unwrap_or_else(|| format!("op{auto_id}"));
                                hist.session_ops.push(SessionOp {
                                    id,
                                    session: proc_id,
                                    kind: OpKind::Cas,
                                    key,
                                    value: final_val,
                                    expected: expected_opt.or(inv_exp),
                                    succeeded: false,
                                    indeterminate: false,
                                    start,
                                    end: ts.max(start),
                                });
                            }
                        }
                        "info" => {
                            let inv = pending_kv_invoke.remove(&proc_id);
                            if matches!(kind, OpKind::Write | OpKind::Cas) {
                                let (start, inv_key, _, inv_exp, inv_val, inv_id) = inv
                                    .unwrap_or((ts, None, kind, None, String::new(), None));
                                let key = key_opt
                                    .or(inv_key)
                                    .unwrap_or_else(|| "_reg".to_string());
                                let final_val = if val_str.is_empty() || val_str == "null" {
                                    inv_val
                                } else {
                                    val_str
                                };
                                auto_id += 1;
                                let id = id_hint
                                    .or(inv_id)
                                    .unwrap_or_else(|| format!("op{auto_id}"));
                                hist.session_ops.push(SessionOp {
                                    id,
                                    session: proc_id,
                                    kind,
                                    key,
                                    value: final_val,
                                    expected: expected_opt.or(inv_exp),
                                    succeeded: true,
                                    indeterminate: true,
                                    start,
                                    end: u64::MAX,
                                });
                            }
                        }
                        _ => {}
                    }
                }
                // Skip other Jepsen auxiliary/nemesis events (e.g. `f: "leave"`, `"partition"`, etc.)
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
        let expected = obj.get("expected").map(hjson_to_str);
        let succeeded = match obj.get("ok") {
            Some(HJson::Bool(b)) => *b,
            _ => true,
        };
        let indeterminate = matches!(obj.get("indeterminate"), Some(HJson::Bool(true)));
        let start = obj.get("start").and_then(hjson_to_u64).unwrap_or(0);
        let end = obj.get("end").and_then(hjson_to_u64).unwrap_or(start);
        hist.session_ops.push(SessionOp {
            id,
            session,
            kind,
            key,
            value,
            expected,
            succeeded,
            indeterminate,
            start,
            end,
        });
    }

    // Flush uncompleted in-flight Jepsen KV `Write`/`Cas` invocations as indeterminate ops
    // (Herlihy-Wing / Porcupine semantics: may optionally take effect at any time >= start).
    for (proc_id, (start, inv_key, kind, inv_exp, inv_val, inv_id)) in pending_kv_invoke {
        if matches!(kind, OpKind::Write | OpKind::Cas) {
            auto_id += 1;
            let id = inv_id.unwrap_or_else(|| format!("op{auto_id}"));
            let key = inv_key.unwrap_or_else(|| "_reg".to_string());
            hist.session_ops.push(SessionOp {
                id,
                session: proc_id,
                kind,
                key,
                value: inv_val,
                expected: inv_exp,
                succeeded: true,
                indeterminate: true,
                start,
                end: u64::MAX,
            });
        }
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
        Some("cas") | Some("compare-and-swap") | Some("compare_and_swap") => Ok(OpKind::Cas),
        other => Err(Diagnostic::new(
            None,
            "E_HISTORY_PARSE",
            format!("line {line}: invalid op kind {other:?} (expected 'read', 'write', or 'cas')"),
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
