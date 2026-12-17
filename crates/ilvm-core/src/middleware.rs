//! Abstract Middleware Environment Presets & Consistency-Typed Ports (`INV-ILVM-41`).
//!
//! Zero new core `.ilvm` syntax, 100% pure, zero I/O, zero external dependencies,
//! `#![forbid(unsafe_code)]`.
//!
//! Compiles canonical abstract middleware environment models onto ILVM's existing 6 primitives:
//! - `Storage(Linearizable | Sequential | Causal | Eventual | ReadCommitted | SnapshotIsolation | Serializable)`
//!   — catches Lost Update under `RC`, Write Skew under `SI`, and RYW/Stale Read under `Eventual`,
//!   while proving them eliminated under `SI`/`SER`/`Linearizable`.
//! - `Cache(LookAside | LookAsideFenced)` — catches DB + Look-Aside Cache stale-fill races and
//!   proves monotonic version fencing eliminates stale cache resurrection.
//! - `Queue(AtLeastOnce | AtLeastOnceIdempotent | PartitionFifo)` — catches duplicate consumer
//!   side effects under at-least-once delivery and proves `idempotent(op_id)` prevents double-apply.
//!
//! Also emits zero-dependency Rust consistency-typed Port traits, adversarial in-memory stubs,
//! `GuardedPort<P>` online consistency monitors, and `verify_port_conformance` TCKs.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::ast::{
    BinOp, Diagnostic, EffectDecl, EffectKind, Expr, InvariantDecl, QuantifierDomain, Span,
    StateField, TypeExpr, UnaryOp,
};
use crate::checker::{CheckConfig, check_module, json_esc};
use crate::consistency::{
    ConsistencyHistory, ConsistencyModel, ConsistencyReport, check_consistency, format_cycle,
};
use crate::ir::{IrAction, IrCheckpoint, IrFlow, IrModule, to_pascal_case};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MiddlewarePreset {
    StorageRcLostUpdate,
    StorageSiLostUpdateSafe,
    StorageSiWriteSkew,
    StorageSerWriteSkewSafe,
    StorageEventualStaleRead,
    StorageLinearizableReadSafe,
    CacheLookAsideUnfenced,
    CacheLookAsideFenced,
    QueueAtLeastOnceRaw,
    QueueAtLeastOnceIdempotent,
    QueuePartitionFifo,
}

impl MiddlewarePreset {
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "storage:rc" | "storage:rc-lost-update" => Some(Self::StorageRcLostUpdate),
            "storage:si-lost-update" => Some(Self::StorageSiLostUpdateSafe),
            "storage:si" | "storage:si-write-skew" => Some(Self::StorageSiWriteSkew),
            "storage:ser" | "storage:serializable" => Some(Self::StorageSerWriteSkewSafe),
            "storage:eventual" => Some(Self::StorageEventualStaleRead),
            "storage:linearizable" | "storage:causal" | "storage:sequential" => {
                Some(Self::StorageLinearizableReadSafe)
            }
            "cache:lookaside" | "cache:look-aside" => Some(Self::CacheLookAsideUnfenced),
            "cache:lookaside-fenced" | "cache:look-aside-fenced" => {
                Some(Self::CacheLookAsideFenced)
            }
            "queue:at-least-once" | "queue:at_least_once" => Some(Self::QueueAtLeastOnceRaw),
            "queue:at-least-once-idempotent" | "queue:idempotent" => {
                Some(Self::QueueAtLeastOnceIdempotent)
            }
            "queue:partition-fifo" | "queue:fifo" => Some(Self::QueuePartitionFifo),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::StorageRcLostUpdate => "storage:rc",
            Self::StorageSiLostUpdateSafe => "storage:si-lost-update",
            Self::StorageSiWriteSkew => "storage:si",
            Self::StorageSerWriteSkewSafe => "storage:ser",
            Self::StorageEventualStaleRead => "storage:eventual",
            Self::StorageLinearizableReadSafe => "storage:linearizable",
            Self::CacheLookAsideUnfenced => "cache:lookaside",
            Self::CacheLookAsideFenced => "cache:lookaside-fenced",
            Self::QueueAtLeastOnceRaw => "queue:at-least-once",
            Self::QueueAtLeastOnceIdempotent => "queue:at-least-once-idempotent",
            Self::QueuePartitionFifo => "queue:partition-fifo",
        }
    }

    pub fn required_consistency(self) -> ConsistencyModel {
        match self {
            Self::StorageRcLostUpdate => ConsistencyModel::ReadCommitted,
            Self::StorageSiLostUpdateSafe | Self::StorageSiWriteSkew => {
                ConsistencyModel::SnapshotIsolation
            }
            Self::StorageSerWriteSkewSafe => ConsistencyModel::Serializable,
            Self::StorageEventualStaleRead | Self::CacheLookAsideUnfenced => {
                ConsistencyModel::ReadYourWrites
            }
            Self::StorageLinearizableReadSafe
            | Self::CacheLookAsideFenced
            | Self::QueueAtLeastOnceRaw
            | Self::QueueAtLeastOnceIdempotent
            | Self::QueuePartitionFifo => ConsistencyModel::Linearizable,
        }
    }

    pub fn all() -> &'static [Self] {
        &[
            Self::StorageRcLostUpdate,
            Self::StorageSiLostUpdateSafe,
            Self::StorageSiWriteSkew,
            Self::StorageSerWriteSkewSafe,
            Self::StorageEventualStaleRead,
            Self::StorageLinearizableReadSafe,
            Self::CacheLookAsideUnfenced,
            Self::CacheLookAsideFenced,
            Self::QueueAtLeastOnceRaw,
            Self::QueueAtLeastOnceIdempotent,
            Self::QueuePartitionFifo,
        ]
    }
}

/// Emit a standalone, valid `.ilvm` abstract middleware environment specification compiled
/// exclusively onto ILVM's 6 core primitives (0 new syntax).
pub fn emit_middleware_preset_ilvm(preset: MiddlewarePreset) -> &'static str {
    match preset {
        // 1. Read Committed (RC): Lost Update when two transactions read balance=0 and write +1
        //    without First-Committer-Wins version checking.
        MiddlewarePreset::StorageRcLostUpdate => r#"module middleware_storage_rc_lost_update version 1

type TxStage = enum { Idle, ReadDone, Committed }

state RcStore {
  balance: u64 = 0,
  monotonic committed_ops: u64 = 0,
  t1: TxStage = Idle,
  t2: TxStage = Idle,
  t1_snap: u64 = 0,
  t2_snap: u64 = 0,
}

effects {
  mutating commit_write() -> ();
}

invariant INV_NO_LOST_UPDATE "every committed increment must be reflected in balance (fails under RC Lost Update)" {
  balance == committed_ops
}

flow t1_read() requires t1 == Idle {
  t1_snap = balance;
  t1 = ReadDone;
  return Ok();
}

flow t2_read() requires t2 == Idle {
  t2_snap = balance;
  t2 = ReadDone;
  return Ok();
}

flow t1_commit() requires t1 == ReadDone && committed_ops < 2 {
  @t1_write
  perform commit_write() on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  balance = t1_snap + 1;
  committed_ops = committed_ops + 1;
  t1 = Committed;
  return Ok();
}

flow t2_commit() requires t2 == ReadDone && committed_ops < 2 {
  @t2_write
  perform commit_write() on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  balance = t2_snap + 1;
  committed_ops = committed_ops + 1;
  t2 = Committed;
  return Ok();
}
"#,
        // 2. Snapshot Isolation (SI) First-Committer-Wins prevents Lost Update on the same key.
        MiddlewarePreset::StorageSiLostUpdateSafe => r#"module middleware_storage_si_fcw_safe version 1

type TxStage = enum { Idle, ReadDone, Committed, Aborted }

state SiFcwStore {
  balance: u64 = 0,
  monotonic ver: u64 = 0,
  monotonic committed_ops: u64 = 0,
  t1: TxStage = Idle,
  t2: TxStage = Idle,
  t1_snap: u64 = 0,
  t2_snap: u64 = 0,
  t1_ver: u64 = 0,
  t2_ver: u64 = 0,
}

effects {
  mutating commit_cas() -> ();
}

invariant INV_NO_LOST_UPDATE "First-Committer-Wins SI rejects stale concurrent writes to the same key" {
  balance == committed_ops
}

flow t1_read() requires t1 == Idle {
  t1_snap = balance;
  t1_ver = ver;
  t1 = ReadDone;
  return Ok();
}

flow t2_read() requires t2 == Idle {
  t2_snap = balance;
  t2_ver = ver;
  t2 = ReadDone;
  return Ok();
}

flow t1_commit() requires t1 == ReadDone && committed_ops < 2 {
  @t1_cas
  perform commit_cas() on {
    Rejected => { t1 = Aborted; return Err("rej"); }
    Ambiguous => { t1 = Aborted; return Err("amb"); }
  };
  if ver == t1_ver {
    balance = t1_snap + 1;
    ver = ver + 1;
    committed_ops = committed_ops + 1;
    t1 = Committed;
    return Ok();
  } else {
    t1 = Aborted;
    return Err("fcw_conflict");
  }
}

flow t2_commit() requires t2 == ReadDone && committed_ops < 2 {
  @t2_cas
  perform commit_cas() on {
    Rejected => { t2 = Aborted; return Err("rej"); }
    Ambiguous => { t2 = Aborted; return Err("amb"); }
  };
  if ver == t2_ver {
    balance = t2_snap + 1;
    ver = ver + 1;
    committed_ops = committed_ops + 1;
    t2 = Committed;
    return Ok();
  } else {
    t2 = Aborted;
    return Err("fcw_conflict");
  }
}
"#,
        // 3. Snapshot Isolation (SI): Classic Write Skew (two doctors check both on-call on
        //    disjoint snapshots and write disjoint keys `doc_a` / `doc_b`, passing FCW!).
        MiddlewarePreset::StorageSiWriteSkew => r#"module middleware_storage_si_write_skew version 1

type DocStage = enum { Idle, SnapshotChecked, Committed }

state OnCallSi {
  doc_a_on_call: bool = true,
  doc_b_on_call: bool = true,
  tx_a: DocStage = Idle,
  tx_b: DocStage = Idle,
  tx_a_saw_both: bool = false,
  tx_b_saw_both: bool = false,
}

effects {
  mutating commit_disjoint() -> ();
}

invariant INV_AT_LEAST_ONE_ON_CALL "at least one doctor must remain on call (broken by SI Write Skew G2-item)" {
  doc_a_on_call || doc_b_on_call
}

flow tx_a_begin() requires tx_a == Idle {
  tx_a_saw_both = doc_a_on_call && doc_b_on_call;
  tx_a = SnapshotChecked;
  return Ok();
}

flow tx_b_begin() requires tx_b == Idle {
  tx_b_saw_both = doc_a_on_call && doc_b_on_call;
  tx_b = SnapshotChecked;
  return Ok();
}

flow tx_a_leave() requires tx_a == SnapshotChecked && tx_a_saw_both {
  @tx_a_commit
  perform commit_disjoint() on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  doc_a_on_call = false;
  tx_a = Committed;
  return Ok();
}

flow tx_b_leave() requires tx_b == SnapshotChecked && tx_b_saw_both {
  @tx_b_commit
  perform commit_disjoint() on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  doc_b_on_call = false;
  tx_b = Committed;
  return Ok();
}
"#,
        // 4. Serializable (SSI / SER): Predicate read-set validation prevents Write Skew.
        MiddlewarePreset::StorageSerWriteSkewSafe => r#"module middleware_storage_ser_write_skew_safe version 1

type DocStage = enum { Idle, SnapshotChecked, Committed, Aborted }

state OnCallSer {
  doc_a_on_call: bool = true,
  doc_b_on_call: bool = true,
  monotonic read_set_ver: u64 = 0,
  tx_a: DocStage = Idle,
  tx_b: DocStage = Idle,
  tx_a_ver: u64 = 0,
  tx_b_ver: u64 = 0,
  tx_a_saw_both: bool = false,
  tx_b_saw_both: bool = false,
}

effects {
  mutating commit_ssi() -> ();
}

invariant INV_AT_LEAST_ONE_ON_CALL "Serializable (SSI) read-set validation prevents Write Skew" {
  doc_a_on_call || doc_b_on_call
}

flow tx_a_begin() requires tx_a == Idle {
  tx_a_saw_both = doc_a_on_call && doc_b_on_call;
  tx_a_ver = read_set_ver;
  tx_a = SnapshotChecked;
  return Ok();
}

flow tx_b_begin() requires tx_b == Idle {
  tx_b_saw_both = doc_a_on_call && doc_b_on_call;
  tx_b_ver = read_set_ver;
  tx_b = SnapshotChecked;
  return Ok();
}

flow tx_a_leave() requires tx_a == SnapshotChecked && tx_a_saw_both {
  @tx_a_commit
  perform commit_ssi() on {
    Rejected => { tx_a = Aborted; return Err("rej"); }
    Ambiguous => { tx_a = Aborted; return Err("amb"); }
  };
  if read_set_ver == tx_a_ver {
    doc_a_on_call = false;
    read_set_ver = read_set_ver + 1;
    tx_a = Committed;
    return Ok();
  } else {
    tx_a = Aborted;
    return Err("ssi_rw_conflict");
  }
}

flow tx_b_leave() requires tx_b == SnapshotChecked && tx_b_saw_both {
  @tx_b_commit
  perform commit_ssi() on {
    Rejected => { tx_b = Aborted; return Err("rej"); }
    Ambiguous => { tx_b = Aborted; return Err("amb"); }
  };
  if read_set_ver == tx_b_ver {
    doc_b_on_call = false;
    read_set_ver = read_set_ver + 1;
    tx_b = Committed;
    return Ok();
  } else {
    tx_b = Aborted;
    return Err("ssi_rw_conflict");
  }
}
"#,
        // 5. Eventual Consistency: `readonly stale_allowed` exposes non-RYW stale reads.
        MiddlewarePreset::StorageEventualStaleRead => r#"module middleware_storage_eventual_stale version 1

type Val = enum { V0, V1 }

state EventualClient {
  primary_val: Val = V0,
  wrote_v1: bool = false,
  observed: Val = V0,
  read_done: bool = false,
}

effects {
  mutating write_v1() -> () apply { primary_val = V1; };
  readonly stale_allowed read_replica(cur: Val) -> Val;
}

invariant INV_READ_YOUR_WRITES "after writing V1, reading must observe V1 (broken by Eventual stale replica)" {
  (wrote_v1 && read_done) => observed == V1
}

flow do_write() requires !wrote_v1 {
  @w1
  perform write_v1() on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  wrote_v1 = true;
  return Ok();
}

flow do_read() requires wrote_v1 && !read_done {
  @r1
  let v = perform read_replica(primary_val) on {
    Rejected => { return Err("rej"); }
  };
  observed = v;
  read_done = true;
  return Ok();
}
"#,
        // 6. Linearizable Storage: strongly consistent reads always observe latest committed write.
        MiddlewarePreset::StorageLinearizableReadSafe => r#"module middleware_storage_linearizable_safe version 1

type Val = enum { V0, V1 }

state LinClient {
  primary_val: Val = V0,
  wrote_v1: bool = false,
  observed: Val = V0,
  read_done: bool = false,
}

effects {
  mutating write_v1() -> () apply { primary_val = V1; };
  readonly read_linearizable(cur: Val) -> Val;
}

invariant INV_READ_YOUR_WRITES "Linearizable read always observes previously committed write V1" {
  (wrote_v1 && read_done) => observed == V1
}

flow do_write() requires !wrote_v1 {
  @w1
  perform write_v1() on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  wrote_v1 = true;
  return Ok();
}

flow do_read() requires wrote_v1 && !read_done {
  @r1
  let v = perform read_linearizable(primary_val) on {
    Rejected => { return Err("rej"); }
  };
  observed = v;
  read_done = true;
  return Ok();
}
"#,
        // 7. Cache-Aside (Unfenced): ReadMiss loads V1, concurrent DB write updates to V2 +
        //    invalidates cache, then slow reader fills cache with stale V1!
        MiddlewarePreset::CacheLookAsideUnfenced => r#"module middleware_cache_lookaside_unfenced version 1

type Val = enum { Empty, V1, V2 }
type ReaderStage = enum { Idle, LoadedFromDb }

state CacheAside {
  db_val: Val = V1,
  cache_val: Val = Empty,
  reader: ReaderStage = Idle,
  reader_loaded: Val = Empty,
}

effects {
  mutating db_update() -> ();
}

invariant INV_CACHE_COHERENT "populated cache must never hold stale V1 after DB advanced to V2" {
  (db_val == V2 && cache_val != Empty) => cache_val == V2
}

flow reader_miss_load() requires reader == Idle && cache_val == Empty {
  reader_loaded = db_val;
  reader = LoadedFromDb;
  return Ok();
}

flow writer_update_and_invalidate() requires db_val == V1 {
  @db_wr
  perform db_update() on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  db_val = V2;
  cache_val = Empty;
  return Ok();
}

flow reader_populate_cache() requires reader == LoadedFromDb {
  cache_val = reader_loaded;
  reader = Idle;
  return Ok();
}
"#,
        // 8. Cache-Aside (Monotonic Version Fenced): cache populate checks version >= db_ver.
        MiddlewarePreset::CacheLookAsideFenced => r#"module middleware_cache_lookaside_fenced version 1

type Val = enum { Empty, V1, V2 }
type ReaderStage = enum { Idle, LoadedFromDb }

state CacheAsideFenced {
  db_val: Val = V1,
  monotonic db_ver: u64 = 1,
  cache_val: Val = Empty,
  monotonic cache_ver: u64 = 0,
  reader: ReaderStage = Idle,
  reader_loaded: Val = Empty,
  reader_ver: u64 = 0,
}

effects {
  mutating db_update() -> ();
}

invariant INV_CACHE_COHERENT "version-fenced cache populate never installs stale V1 over V2" {
  (db_val == V2 && cache_val != Empty) => cache_val == V2
}

flow reader_miss_load() requires reader == Idle && cache_val == Empty {
  reader_loaded = db_val;
  reader_ver = db_ver;
  reader = LoadedFromDb;
  return Ok();
}

flow writer_update_and_invalidate() requires db_val == V1 {
  @db_wr
  perform db_update() on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  db_val = V2;
  db_ver = db_ver + 1;
  cache_val = Empty;
  cache_ver = db_ver;
  return Ok();
}

flow reader_populate_cache() requires reader == LoadedFromDb {
  if reader_ver >= cache_ver {
    cache_val = reader_loaded;
    cache_ver = reader_ver;
  }
  reader = Idle;
  return Ok();
}
"#,
        // 9. Queue At-Least-Once (Raw): retry after Ambiguous without `idempotent(op_id)` double-applies!
        MiddlewarePreset::QueueAtLeastOnceRaw => r#"module middleware_queue_at_least_once_raw version 1

type MsgId = enum { M1 }

state RawConsumer {
  done: bool = false,
  monotonic charges: u64 = 0,
}

effects {
  mutating charge_wallet(msg: MsgId) -> () apply { charges = charges + 1; };
}

invariant INV_NO_DOUBLE_CHARGE "at-least-once redelivery must not double-charge a single message" {
  charges <= 1
}

flow deliver(m: MsgId) requires !done {
  @apply_charge
  perform charge_wallet(m) on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("redeliver_later"); }
  };
  done = true;
  return Ok();
}
"#,
        // 10. Queue At-Least-Once (Idempotent): `mutating idempotent(msg)` guarantees at-most-once apply!
        MiddlewarePreset::QueueAtLeastOnceIdempotent => r#"module middleware_queue_at_least_once_idempotent version 1

type MsgId = enum { M1 }

state IdempotentConsumer {
  done: bool = false,
  monotonic charges: u64 = 0,
}

effects {
  mutating idempotent(msg) charge_wallet(msg: MsgId) -> () apply { charges = charges + 1; };
}

invariant INV_NO_DOUBLE_CHARGE "idempotent(msg) guarantees at-most-once side effect under redelivery" {
  charges <= 1
}

flow deliver(m: MsgId) requires !done {
  @apply_charge
  perform charge_wallet(m) on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("redeliver_later"); }
  };
  done = true;
  return Ok();
}
"#,
        // 11. Partition FIFO Queue: monotonic partition offset rejects stale/out-of-order redelivery.
        MiddlewarePreset::QueuePartitionFifo => r#"module middleware_queue_partition_fifo version 1

state FifoConsumer {
  monotonic last_offset: u64 = 0,
  monotonic applied_count: u64 = 0,
}

effects {
  mutating apply_record() -> ();
}

invariant INV_FIFO_MONOTONIC "applied_count never exceeds last_offset under partition FIFO ordering" {
  applied_count <= last_offset
}

flow consume_next() requires last_offset < 3 {
  let next_off = last_offset + 1;
  @apply_rec
  perform apply_record() on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  last_offset = next_off;
  applied_count = applied_count + 1;
  return Ok();
}
"#,
    }
}

// ---------------------------------------------------------------------------
// Composable User-App × Middleware Environment Overlay (`ilvm check --env`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StorageEnv {
    ReadCommitted,
    SnapshotIsolation,
    Serializable,
    Eventual,
    Linearizable,
}

impl StorageEnv {
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "rc" | "read-committed" | "read_committed" => Some(Self::ReadCommitted),
            "si" | "snapshot-isolation" | "snapshot_isolation" => Some(Self::SnapshotIsolation),
            "ser" | "serializable" | "ssi" => Some(Self::Serializable),
            "eventual" | "stale" => Some(Self::Eventual),
            "linearizable" | "lin" | "strict" | "causal" | "sequential" => {
                Some(Self::Linearizable)
            }
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::ReadCommitted => "storage:rc",
            Self::SnapshotIsolation => "storage:si",
            Self::Serializable => "storage:ser",
            Self::Eventual => "storage:eventual",
            Self::Linearizable => "storage:linearizable",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CacheEnv {
    LookAside,
    LookAsideFenced,
}

impl CacheEnv {
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "lookaside" | "look-aside" | "look_aside" | "unfenced" => Some(Self::LookAside),
            "lookaside-fenced" | "look-aside-fenced" | "lookaside_fenced" | "fenced" => {
                Some(Self::LookAsideFenced)
            }
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::LookAside => "cache:lookaside",
            Self::LookAsideFenced => "cache:lookaside-fenced",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QueueEnv {
    AtLeastOnce,
    AtLeastOnceIdempotent,
    PartitionFifo,
}

impl QueueEnv {
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "at-least-once" | "at_least_once" | "alo" => Some(Self::AtLeastOnce),
            "at-least-once-idempotent" | "at_least_once_idempotent" | "idempotent" => {
                Some(Self::AtLeastOnceIdempotent)
            }
            "partition-fifo" | "partition_fifo" | "fifo" => Some(Self::PartitionFifo),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::AtLeastOnce => "queue:at_least_once",
            Self::AtLeastOnceIdempotent => "queue:at_least_once_idempotent",
            Self::PartitionFifo => "queue:partition_fifo",
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MiddlewareEnvSpec {
    pub storage: Option<StorageEnv>,
    pub cache: Option<CacheEnv>,
    pub queue: Option<QueueEnv>,
}

impl MiddlewareEnvSpec {
    /// Parse a comma-separated `--env` specification such as:
    /// `storage:si,cache:lookaside,queue:at_least_once`
    pub fn parse(spec: &str) -> Result<Self, String> {
        let mut out = Self::default();
        let mut count = 0usize;
        for raw in spec.split(',') {
            let tok = raw.trim();
            if tok.is_empty() {
                continue;
            }
            count += 1;
            let Some((layer, val)) = tok.split_once(':') else {
                return Err(format!(
                    "invalid --env token '{tok}' (expected <storage|cache|queue>:<mode>)"
                ));
            };
            match layer.trim().to_ascii_lowercase().as_str() {
                "storage" | "db" => {
                    let Some(s) = StorageEnv::parse(val) else {
                        return Err(format!(
                            "unknown storage env '{val}' (expected rc|si|ser|eventual|linearizable)"
                        ));
                    };
                    out.storage = Some(s);
                }
                "cache" => {
                    let Some(c) = CacheEnv::parse(val) else {
                        return Err(format!(
                            "unknown cache env '{val}' (expected lookaside|lookaside-fenced)"
                        ));
                    };
                    out.cache = Some(c);
                }
                "queue" | "mq" => {
                    let Some(q) = QueueEnv::parse(val) else {
                        return Err(format!(
                            "unknown queue env '{val}' (expected at_least_once|at_least_once_idempotent|partition_fifo)"
                        ));
                    };
                    out.queue = Some(q);
                }
                other => {
                    return Err(format!(
                        "unknown --env layer '{other}' (expected storage|cache|queue)"
                    ));
                }
            }
        }
        if count == 0 {
            return Err(
                "empty --env spec (expected e.g. storage:si,cache:lookaside,queue:at_least_once)"
                    .to_string(),
            );
        }
        Ok(out)
    }

    pub fn describe(&self) -> String {
        let mut parts = Vec::new();
        if let Some(s) = self.storage {
            parts.push(s.as_str());
        }
        if let Some(c) = self.cache {
            parts.push(c.as_str());
        }
        if let Some(q) = self.queue {
            parts.push(q.as_str());
        }
        parts.join(",")
    }
}

#[derive(Debug, Clone)]
pub struct ComposedMiddleware {
    pub ir: IrModule,
    pub recommended_concurrency: usize,
    pub layers_applied: Vec<String>,
}

/// Compose an arbitrary user `.ilvm` `IrModule` with adversarial middleware environment overlays
/// (`storage:rc|si|ser|eventual|linearizable`, `cache:lookaside|lookaside-fenced`,
/// `queue:at_least_once|at_least_once_idempotent|partition_fifo`) using 100% pure IR-to-IR
/// compilation onto ILVM's existing 6 primitives (zero new syntax, zero I/O, alpha-invariant).
pub fn compose_module_with_env(ir: &IrModule, env: &MiddlewareEnvSpec) -> ComposedMiddleware {
    let mut out = ir.clone();
    let mut recommended_concurrency = 1usize;
    let mut layers_applied = Vec::new();
    let synth_span = Span { line: 0, col: 0 };

    // Snapshot user state metadata BEFORE injecting middleware ghost fields.
    let user_storage_fields: BTreeMap<String, (TypeExpr, bool)> = ir
        .fields
        .iter()
        .filter(|f| !f.ghost && !f.lease)
        .map(|f| (f.name.clone(), (f.ty.clone(), f.monotonic)))
        .collect();
    let user_non_mono_fields: BTreeSet<String> = user_storage_fields
        .iter()
        .filter(|(_, (_, mono))| !*mono)
        .map(|(k, _)| k.clone())
        .collect();

    // -----------------------------------------------------------------------
    // 1. Queue Overlay (`queue:at_least_once` vs `idempotent` / `partition_fifo`)
    // -----------------------------------------------------------------------
    if let Some(qenv) = env.queue {
        layers_applied.push(qenv.as_str().to_string());
        if qenv == QueueEnv::AtLeastOnce {
            let mut non_idemp_effects: BTreeSet<String> = BTreeSet::new();
            for fl in &mut out.flows {
                for cp in &mut fl.checkpoints {
                    if cp.quorum.is_some() {
                        continue;
                    }
                    let is_non_idemp_mut = out.effects.get(&cp.effect).is_some_and(|e| {
                        e.kind == EffectKind::Mutating && e.idempotent_key.is_none()
                    });
                    if is_non_idemp_mut {
                        let eff_name = cp.effect.clone();
                        let flag_name = format!("__mw_mq_dup_{eff_name}");
                        non_idemp_effects.insert(eff_name);
                        let mut new_amb = vec![IrAction::Assign {
                            field: flag_name,
                            expr: Expr::Bool(true),
                        }];
                        new_amb.extend(cp.on_ambiguous.clone());
                        cp.on_ambiguous = new_amb;
                    }
                }
            }
            for eff_name in non_idemp_effects {
                let flag_name = format!("__mw_mq_dup_{eff_name}");
                out.fields.push(StateField {
                    name: flag_name.clone(),
                    ty: TypeExpr::Bool,
                    init: Expr::Bool(false),
                    monotonic: false,
                    ghost: true,
                    lease: false,
                    guarded_by: None,
                    hidden: false,
                    span: synth_span,
                });
                out.invariants.push(InvariantDecl {
                    id: format!("INV_MW_MQ_IDEMPOTENT_{eff_name}"),
                    description: format!(
                        "at-least-once MQ redelivery after Ambiguous duplicates non-idempotent mutating effect '{eff_name}' (add `idempotent(op_id)` or use `queue:at_least_once_idempotent`)"
                    ),
                    expr: Expr::Unary {
                        op: UnaryOp::Not,
                        expr: Box::new(Expr::Ident(flag_name)),
                    },
                    span: synth_span,
                });
            }
        }
    }

    // -----------------------------------------------------------------------
    // 2. Storage Isolation Overlay (`rc` | `si` | `ser` | `eventual` | `linearizable`)
    // -----------------------------------------------------------------------
    if let Some(senv) = env.storage {
        layers_applied.push(senv.as_str().to_string());
        match senv {
            StorageEnv::Eventual => {
                for eff in out.effects.values_mut() {
                    if eff.kind == EffectKind::ReadOnly {
                        eff.stale_allowed = true;
                    }
                }
            }
            StorageEnv::Linearizable => {
                // Linearizable storage preserves atomic single-step semantics; no weakening.
            }
            StorageEnv::ReadCommitted
            | StorageEnv::SnapshotIsolation
            | StorageEnv::Serializable => {
                recommended_concurrency = 2;

                // Gather per-flow read/write sets over user storage fields.
                let mut all_written: BTreeSet<String> = BTreeSet::new();
                let mut flow_rw: Vec<(BTreeSet<String>, BTreeSet<String>)> = Vec::new();
                for fl in &out.flows {
                    let mut reads = BTreeSet::new();
                    let mut writes = BTreeSet::new();
                    let mut locs: BTreeSet<String> =
                        fl.params.iter().map(|p| p.name.clone()).collect();
                    if let Some(req) = &fl.requires {
                        mw_collect_expr_reads(req, &locs, &user_storage_fields, &mut reads);
                    }
                    mw_collect_action_rw(
                        &fl.start,
                        &mut locs,
                        &user_storage_fields,
                        &mut reads,
                        &mut writes,
                    );
                    for cp in &fl.checkpoints {
                        let mut cp_locs: BTreeSet<String> =
                            cp.live_locals.iter().map(|(n, _)| n.clone()).collect();
                        if let Some((b, _)) = &cp.bind {
                            cp_locs.insert(b.clone());
                        }
                        mw_collect_action_rw(
                            &cp.on_ok,
                            &mut cp_locs,
                            &user_storage_fields,
                            &mut reads,
                            &mut writes,
                        );
                    }
                    all_written.extend(writes.iter().cloned());
                    flow_rw.push((reads, writes));
                }

                if !all_written.is_empty() {
                    // Add per-field MVCC version counters & 2-tx commit budget (prevents u64 clipping).
                    out.fields.push(StateField {
                        name: "__mw_tx_commits".to_string(),
                        ty: TypeExpr::U64,
                        init: Expr::U64(0),
                        monotonic: false,
                        ghost: true,
                        lease: false,
                        guarded_by: None,
                        hidden: false,
                        span: synth_span,
                    });
                    for wf in &all_written {
                        out.fields.push(StateField {
                            name: format!("__mw_ver_{wf}"),
                            ty: TypeExpr::U64,
                            init: Expr::U64(0),
                            monotonic: false,
                            ghost: true,
                            lease: false,
                            guarded_by: None,
                            hidden: false,
                            span: synth_span,
                        });
                    }

                    let mut need_synth_tx_effect = false;
                    for (fl, (reads, writes)) in out.flows.iter_mut().zip(flow_rw) {
                        if writes.is_empty() {
                            continue;
                        }
                        let ver_check_fields: BTreeSet<String> = match senv {
                            StorageEnv::ReadCommitted => BTreeSet::new(),
                            StorageEnv::SnapshotIsolation => {
                                writes.intersection(&all_written).cloned().collect()
                            }
                            StorageEnv::Serializable => reads
                                .union(&writes)
                                .filter(|f| all_written.contains(*f))
                                .cloned()
                                .collect(),
                            _ => BTreeSet::new(),
                        };

                        // Bound transaction commits to 2 so MVCC version counters stay in {0,1,2} (< max_u64).
                        let budget_guard = Expr::Binary {
                            op: BinOp::Lt,
                            left: Box::new(Expr::Ident("__mw_tx_commits".to_string())),
                            right: Box::new(Expr::U64(2)),
                        };
                        fl.requires = Some(match fl.requires.take() {
                            Some(prev) => Expr::Binary {
                                op: BinOp::And,
                                left: Box::new(prev),
                                right: Box::new(budget_guard),
                            },
                            None => budget_guard,
                        });

                        if fl.checkpoints.is_empty() {
                            // Atomic flow -> split into 2-phase MVCC Begin (snapshot read) -> Commit!
                            need_synth_tx_effect = true;
                            let snap_fields: Vec<(String, TypeExpr)> = reads
                                .iter()
                                .filter(|f| user_non_mono_fields.contains(*f))
                                .filter_map(|f| {
                                    user_storage_fields
                                        .get(f)
                                        .map(|(ty, _)| (f.clone(), ty.clone()))
                                })
                                .collect();
                            let snap_set: BTreeSet<String> =
                                snap_fields.iter().map(|(f, _)| f.clone()).collect();

                            let cp_label = format!("__mw_tx_{}", fl.name);
                            let mut live_locals: Vec<(String, TypeExpr)> = fl
                                .params
                                .iter()
                                .map(|p| (p.name.clone(), p.ty.clone()))
                                .collect();
                            let mut captured_locals: Vec<String> =
                                fl.params.iter().map(|p| p.name.clone()).collect();
                            let mut new_start: Vec<IrAction> = Vec::new();

                            for (sf, sty) in &snap_fields {
                                let lname = format!("__mw_snap_{sf}");
                                new_start.push(IrAction::Let {
                                    name: lname.clone(),
                                    expr: Expr::Ident(sf.clone()),
                                });
                                live_locals.push((lname.clone(), sty.clone()));
                                captured_locals.push(lname);
                            }
                            for vf in &ver_check_fields {
                                let lname = format!("__mw_sver_{vf}");
                                new_start.push(IrAction::Let {
                                    name: lname.clone(),
                                    expr: Expr::Ident(format!("__mw_ver_{vf}")),
                                });
                                live_locals.push((lname.clone(), TypeExpr::U64));
                                captured_locals.push(lname);
                            }
                            new_start.push(IrAction::ParkAt {
                                checkpoint: cp_label.clone(),
                                captured_locals,
                                effect: "__mw_tx_commit".to_string(),
                                args: Vec::new(),
                            });

                            let orig_start = std::mem::replace(&mut fl.start, new_start);
                            let mut param_locs: BTreeSet<String> =
                                fl.params.iter().map(|p| p.name.clone()).collect();
                            let rewritten = mw_rewrite_actions_with_snapshots(
                                &orig_start,
                                &snap_set,
                                &mut param_locs,
                            );
                            let commit_actions =
                                mw_append_commit_bumps(&rewritten, &writes, true);
                            let guarded_on_ok =
                                mw_wrap_isolation_check(commit_actions, &ver_check_fields, senv);

                            fl.checkpoints.push(IrCheckpoint {
                                label: cp_label.clone(),
                                variant_name: to_pascal_case(&cp_label),
                                live_locals,
                                effect: "__mw_tx_commit".to_string(),
                                args: Vec::new(),
                                bind: None,
                                rejected_bind: None,
                                quorum: None,
                                interrupts: Vec::new(),
                                on_ok: guarded_on_ok,
                                on_rejected: vec![IrAction::ReturnErr(
                                    "mw_tx_aborted".to_string(),
                                )],
                                on_ambiguous: vec![IrAction::ReturnErr(
                                    "mw_tx_aborted".to_string(),
                                )],
                            });
                        } else {
                            // Flow already has user checkpoints: capture snapshot versions at start,
                            // thread through live_locals/ParkAt, and enforce FCW/SSI at committing checkpoints!
                            let mut ver_lets: Vec<IrAction> = Vec::new();
                            for vf in &ver_check_fields {
                                ver_lets.push(IrAction::Let {
                                    name: format!("__mw_sver_{vf}"),
                                    expr: Expr::Ident(format!("__mw_ver_{vf}")),
                                });
                            }
                            let extra_names: Vec<String> = ver_check_fields
                                .iter()
                                .map(|vf| format!("__mw_sver_{vf}"))
                                .collect();
                            let mut patched_start = ver_lets;
                            patched_start.extend(mw_thread_locals_and_bump_writes(
                                &fl.start,
                                &extra_names,
                                &all_written,
                            ));
                            fl.start = patched_start;

                            for cp in &mut fl.checkpoints {
                                for ename in &extra_names {
                                    if !cp.live_locals.iter().any(|(n, _)| n == ename) {
                                        cp.live_locals.push((ename.clone(), TypeExpr::U64));
                                    }
                                }
                                let mut cp_reads = BTreeSet::new();
                                let mut cp_writes = BTreeSet::new();
                                let mut cp_locs: BTreeSet<String> =
                                    cp.live_locals.iter().map(|(n, _)| n.clone()).collect();
                                if let Some((b, _)) = &cp.bind {
                                    cp_locs.insert(b.clone());
                                }
                                mw_collect_action_rw(
                                    &cp.on_ok,
                                    &mut cp_locs,
                                    &user_storage_fields,
                                    &mut cp_reads,
                                    &mut cp_writes,
                                );
                                let threaded = mw_thread_locals_and_bump_writes(
                                    &cp.on_ok,
                                    &extra_names,
                                    &all_written,
                                );
                                if !cp_writes.is_empty() {
                                    let bumped =
                                        mw_append_commit_bumps(&threaded, &BTreeSet::new(), true);
                                    cp.on_ok =
                                        mw_wrap_isolation_check(bumped, &ver_check_fields, senv);
                                } else {
                                    cp.on_ok = threaded;
                                }
                            }
                        }
                    }

                    if need_synth_tx_effect && !out.effects.contains_key("__mw_tx_commit") {
                        out.effects.insert(
                            "__mw_tx_commit".to_string(),
                            EffectDecl {
                                name: "__mw_tx_commit".to_string(),
                                kind: EffectKind::ReadOnly,
                                idempotent_key: None,
                                stale_allowed: false,
                                requires_cap: None,
                                reveals: Vec::new(),
                                rejects: None,
                                params: Vec::new(),
                                ret: TypeExpr::Unit,
                                apply: Vec::new(),
                                span: synth_span,
                            },
                        );
                    }
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // 3. Look-Aside Cache Overlay (`cache:lookaside` vs `cache:lookaside-fenced`)
    // -----------------------------------------------------------------------
    if let Some(cenv) = env.cache {
        layers_applied.push(cenv.as_str().to_string());
        if !user_non_mono_fields.is_empty() {
            // Check if any user flow actually mutates a non-monotonic storage field.
            let mut db_mutated = false;
            for fl in &out.flows {
                let mut r = BTreeSet::new();
                let mut w = BTreeSet::new();
                let mut l = fl.params.iter().map(|p| p.name.clone()).collect();
                mw_collect_action_rw(&fl.start, &mut l, &user_storage_fields, &mut r, &mut w);
                for cp in &fl.checkpoints {
                    let mut cl = cp.live_locals.iter().map(|(n, _)| n.clone()).collect();
                    mw_collect_action_rw(&cp.on_ok, &mut cl, &user_storage_fields, &mut r, &mut w);
                }
                if w.iter().any(|f| user_non_mono_fields.contains(f)) {
                    db_mutated = true;
                    break;
                }
            }

            if db_mutated {
                for (fname, fty, finit) in [
                    ("__mw_db_ver", TypeExpr::U64, Expr::U64(0)),
                    ("__mw_cache_ver", TypeExpr::U64, Expr::U64(0)),
                    ("__mw_cache_load_ver", TypeExpr::U64, Expr::U64(0)),
                    ("__mw_cache_loading", TypeExpr::Bool, Expr::Bool(false)),
                    ("__mw_cache_stale", TypeExpr::Bool, Expr::Bool(false)),
                ] {
                    out.fields.push(StateField {
                        name: fname.to_string(),
                        ty: fty,
                        init: finit,
                        monotonic: false,
                        ghost: true,
                        lease: false,
                        guarded_by: None,
                        hidden: false,
                        span: synth_span,
                    });
                }

                out.invariants.push(InvariantDecl {
                    id: "INV_MW_CACHE_COHERENT".to_string(),
                    description: "Look-Aside Cache must never resurrect a stale DB version after a concurrent write (use `cache:lookaside-fenced` for monotonic version fencing)".to_string(),
                    expr: Expr::Unary {
                        op: UnaryOp::Not,
                        expr: Box::new(Expr::Ident("__mw_cache_stale".to_string())),
                    },
                    span: synth_span,
                });

                // Instrument every user flow write to a DB field to bump `__mw_db_ver` & invalidate cache.
                for fl in &mut out.flows {
                    fl.start = mw_instrument_cache_invalidation(&fl.start, &user_non_mono_fields);
                    for cp in &mut fl.checkpoints {
                        cp.on_ok =
                            mw_instrument_cache_invalidation(&cp.on_ok, &user_non_mono_fields);
                    }
                }

                // Add concurrent Look-Aside Cache reader begin-load & fill flows.
                out.flows.push(IrFlow {
                    name: "__mw_cache_begin_load".to_string(),
                    params: Vec::new(),
                    reveals: Vec::new(),
                    requires: Some(Expr::Binary {
                        op: BinOp::And,
                        left: Box::new(Expr::Unary {
                            op: UnaryOp::Not,
                            expr: Box::new(Expr::Ident("__mw_cache_loading".to_string())),
                        }),
                        right: Box::new(Expr::Binary {
                            op: BinOp::Lt,
                            left: Box::new(Expr::Ident("__mw_db_ver".to_string())),
                            right: Box::new(Expr::U64(2)),
                        }),
                    }),
                    start: vec![
                        IrAction::Assign {
                            field: "__mw_cache_load_ver".to_string(),
                            expr: Expr::Ident("__mw_db_ver".to_string()),
                        },
                        IrAction::Assign {
                            field: "__mw_cache_loading".to_string(),
                            expr: Expr::Bool(true),
                        },
                        IrAction::ReturnOk(None),
                    ],
                    checkpoints: Vec::new(),
                });

                let fill_actions = match cenv {
                    CacheEnv::LookAside => vec![
                        IrAction::If {
                            cond: Expr::Binary {
                                op: BinOp::Lt,
                                left: Box::new(Expr::Ident("__mw_cache_load_ver".to_string())),
                                right: Box::new(Expr::Ident("__mw_db_ver".to_string())),
                            },
                            then_actions: vec![IrAction::Assign {
                                field: "__mw_cache_stale".to_string(),
                                expr: Expr::Bool(true),
                            }],
                            else_actions: Vec::new(),
                        },
                        IrAction::Assign {
                            field: "__mw_cache_ver".to_string(),
                            expr: Expr::Ident("__mw_cache_load_ver".to_string()),
                        },
                        IrAction::Assign {
                            field: "__mw_cache_loading".to_string(),
                            expr: Expr::Bool(false),
                        },
                        IrAction::ReturnOk(None),
                    ],
                    CacheEnv::LookAsideFenced => vec![
                        IrAction::If {
                            cond: Expr::Binary {
                                op: BinOp::Ge,
                                left: Box::new(Expr::Ident("__mw_cache_load_ver".to_string())),
                                right: Box::new(Expr::Ident("__mw_db_ver".to_string())),
                            },
                            then_actions: vec![IrAction::Assign {
                                field: "__mw_cache_ver".to_string(),
                                expr: Expr::Ident("__mw_cache_load_ver".to_string()),
                            }],
                            else_actions: Vec::new(),
                        },
                        IrAction::Assign {
                            field: "__mw_cache_loading".to_string(),
                            expr: Expr::Bool(false),
                        },
                        IrAction::ReturnOk(None),
                    ],
                };
                out.flows.push(IrFlow {
                    name: "__mw_cache_fill".to_string(),
                    params: Vec::new(),
                    reveals: Vec::new(),
                    requires: Some(Expr::Ident("__mw_cache_loading".to_string())),
                    start: fill_actions,
                    checkpoints: Vec::new(),
                });
            }
        }
    }

    ComposedMiddleware {
        ir: out,
        recommended_concurrency,
        layers_applied,
    }
}

fn mw_collect_expr_reads(
    expr: &Expr,
    locals: &BTreeSet<String>,
    storage: &BTreeMap<String, (TypeExpr, bool)>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        Expr::Ident(n) => {
            if !locals.contains(n) && storage.contains_key(n) {
                out.insert(n.clone());
            }
        }
        Expr::Unary { expr, .. } | Expr::Some(expr) | Expr::Secret(expr) => {
            mw_collect_expr_reads(expr, locals, storage, out);
        }
        Expr::Binary { left, right, .. } => {
            mw_collect_expr_reads(left, locals, storage, out);
            mw_collect_expr_reads(right, locals, storage, out);
        }
        Expr::FieldAccess { receiver, .. } => {
            mw_collect_expr_reads(receiver, locals, storage, out);
        }
        Expr::FnCall { args, .. } => {
            for a in args {
                mw_collect_expr_reads(a, locals, storage, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            mw_collect_expr_reads(receiver, locals, storage, out);
            for a in args {
                mw_collect_expr_reads(a, locals, storage, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            mw_collect_expr_reads(cond, locals, storage, out);
            mw_collect_expr_reads(then_expr, locals, storage, out);
            mw_collect_expr_reads(else_expr, locals, storage, out);
        }
        Expr::SetLit(xs) => {
            for x in xs {
                mw_collect_expr_reads(x, locals, storage, out);
            }
        }
        Expr::MapLit(entries) => {
            for (k, v) in entries {
                mw_collect_expr_reads(k, locals, storage, out);
                mw_collect_expr_reads(v, locals, storage, out);
            }
        }
        Expr::StructLit { fields, .. } => {
            for (_, v) in fields {
                mw_collect_expr_reads(v, locals, storage, out);
            }
        }
        Expr::Quantifier {
            var, domain, body, ..
        } => {
            if let QuantifierDomain::Expr(de) = domain {
                mw_collect_expr_reads(de, locals, storage, out);
            }
            let mut inner = locals.clone();
            inner.insert(var.clone());
            mw_collect_expr_reads(body, &inner, storage, out);
        }
        Expr::Bool(_)
        | Expr::U64(_)
        | Expr::Str(_)
        | Expr::Unit
        | Expr::None
        | Expr::Opaque(_)
        | Expr::EnumVariant { .. } => {}
    }
}

fn mw_collect_action_rw(
    actions: &[IrAction],
    locals: &mut BTreeSet<String>,
    storage: &BTreeMap<String, (TypeExpr, bool)>,
    reads: &mut BTreeSet<String>,
    writes: &mut BTreeSet<String>,
) {
    for act in actions {
        match act {
            IrAction::Let { name, expr } => {
                mw_collect_expr_reads(expr, locals, storage, reads);
                locals.insert(name.clone());
            }
            IrAction::Assign { field, expr } => {
                mw_collect_expr_reads(expr, locals, storage, reads);
                if storage.contains_key(field) {
                    writes.insert(field.clone());
                }
            }
            IrAction::SetInsert { field, expr } | IrAction::SetRemove { field, expr } => {
                mw_collect_expr_reads(expr, locals, storage, reads);
                if storage.contains_key(field) {
                    reads.insert(field.clone());
                    writes.insert(field.clone());
                }
            }
            IrAction::MapInsert { field, key, value } => {
                mw_collect_expr_reads(key, locals, storage, reads);
                mw_collect_expr_reads(value, locals, storage, reads);
                if storage.contains_key(field) {
                    reads.insert(field.clone());
                    writes.insert(field.clone());
                }
            }
            IrAction::If {
                cond,
                then_actions,
                else_actions,
            } => {
                mw_collect_expr_reads(cond, locals, storage, reads);
                let mut tl = locals.clone();
                let mut el = locals.clone();
                mw_collect_action_rw(then_actions, &mut tl, storage, reads, writes);
                mw_collect_action_rw(else_actions, &mut el, storage, reads, writes);
            }
            IrAction::ParkAt { args, .. } => {
                for a in args {
                    mw_collect_expr_reads(a, locals, storage, reads);
                }
            }
            IrAction::ParkQuorum { branches, .. } => {
                for b in branches {
                    for a in &b.args {
                        mw_collect_expr_reads(a, locals, storage, reads);
                    }
                }
            }
            IrAction::ReturnOk(Some(e)) => {
                mw_collect_expr_reads(e, locals, storage, reads);
            }
            IrAction::ReturnOk(None) | IrAction::ReturnErr(_) => {}
        }
    }
}

fn mw_rewrite_expr_with_snapshots(
    expr: &Expr,
    snap_fields: &BTreeSet<String>,
    locals: &BTreeSet<String>,
) -> Expr {
    match expr {
        Expr::Ident(n) => {
            if !locals.contains(n) && snap_fields.contains(n) {
                Expr::Ident(format!("__mw_snap_{n}"))
            } else {
                expr.clone()
            }
        }
        Expr::Unary { op, expr } => Expr::Unary {
            op: *op,
            expr: Box::new(mw_rewrite_expr_with_snapshots(expr, snap_fields, locals)),
        },
        Expr::Binary { op, left, right } => Expr::Binary {
            op: *op,
            left: Box::new(mw_rewrite_expr_with_snapshots(left, snap_fields, locals)),
            right: Box::new(mw_rewrite_expr_with_snapshots(right, snap_fields, locals)),
        },
        Expr::Some(e) => Expr::Some(Box::new(mw_rewrite_expr_with_snapshots(
            e,
            snap_fields,
            locals,
        ))),
        Expr::Secret(e) => Expr::Secret(Box::new(mw_rewrite_expr_with_snapshots(
            e,
            snap_fields,
            locals,
        ))),
        Expr::FieldAccess { receiver, field } => Expr::FieldAccess {
            receiver: Box::new(mw_rewrite_expr_with_snapshots(
                receiver,
                snap_fields,
                locals,
            )),
            field: field.clone(),
        },
        Expr::FnCall { name, args } => Expr::FnCall {
            name: name.clone(),
            args: args
                .iter()
                .map(|a| mw_rewrite_expr_with_snapshots(a, snap_fields, locals))
                .collect(),
        },
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => Expr::MethodCall {
            receiver: Box::new(mw_rewrite_expr_with_snapshots(
                receiver,
                snap_fields,
                locals,
            )),
            method: method.clone(),
            args: args
                .iter()
                .map(|a| mw_rewrite_expr_with_snapshots(a, snap_fields, locals))
                .collect(),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr::IfExpr {
            cond: Box::new(mw_rewrite_expr_with_snapshots(cond, snap_fields, locals)),
            then_expr: Box::new(mw_rewrite_expr_with_snapshots(
                then_expr,
                snap_fields,
                locals,
            )),
            else_expr: Box::new(mw_rewrite_expr_with_snapshots(
                else_expr,
                snap_fields,
                locals,
            )),
        },
        Expr::SetLit(xs) => Expr::SetLit(
            xs.iter()
                .map(|x| mw_rewrite_expr_with_snapshots(x, snap_fields, locals))
                .collect(),
        ),
        Expr::MapLit(entries) => Expr::MapLit(
            entries
                .iter()
                .map(|(k, v)| {
                    (
                        mw_rewrite_expr_with_snapshots(k, snap_fields, locals),
                        mw_rewrite_expr_with_snapshots(v, snap_fields, locals),
                    )
                })
                .collect(),
        ),
        Expr::StructLit {
            struct_name,
            fields,
        } => Expr::StructLit {
            struct_name: struct_name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| {
                    (
                        k.clone(),
                        mw_rewrite_expr_with_snapshots(v, snap_fields, locals),
                    )
                })
                .collect(),
        },
        Expr::Quantifier {
            kind,
            var,
            domain,
            body,
        } => {
            let new_dom = match domain {
                QuantifierDomain::Expr(de) => QuantifierDomain::Expr(Box::new(
                    mw_rewrite_expr_with_snapshots(de, snap_fields, locals),
                )),
                QuantifierDomain::EnumType(et) => QuantifierDomain::EnumType(et.clone()),
            };
            let mut inner = locals.clone();
            inner.insert(var.clone());
            Expr::Quantifier {
                kind: *kind,
                var: var.clone(),
                domain: new_dom,
                body: Box::new(mw_rewrite_expr_with_snapshots(body, snap_fields, &inner)),
            }
        }
        _ => expr.clone(),
    }
}

fn mw_rewrite_actions_with_snapshots(
    actions: &[IrAction],
    snap_fields: &BTreeSet<String>,
    locals: &mut BTreeSet<String>,
) -> Vec<IrAction> {
    let mut out = Vec::with_capacity(actions.len());
    for act in actions {
        match act {
            IrAction::Let { name, expr } => {
                let re = mw_rewrite_expr_with_snapshots(expr, snap_fields, locals);
                locals.insert(name.clone());
                out.push(IrAction::Let {
                    name: name.clone(),
                    expr: re,
                });
            }
            IrAction::Assign { field, expr } => {
                let re = mw_rewrite_expr_with_snapshots(expr, snap_fields, locals);
                out.push(IrAction::Assign {
                    field: field.clone(),
                    expr: re.clone(),
                });
                // Preserve intra-transaction Read-Your-Own-Writes on snapshot locals.
                if snap_fields.contains(field) {
                    out.push(IrAction::Let {
                        name: format!("__mw_snap_{field}"),
                        expr: re,
                    });
                }
            }
            IrAction::SetInsert { field, expr } => {
                let re = mw_rewrite_expr_with_snapshots(expr, snap_fields, locals);
                out.push(IrAction::SetInsert {
                    field: field.clone(),
                    expr: re,
                });
            }
            IrAction::SetRemove { field, expr } => {
                let re = mw_rewrite_expr_with_snapshots(expr, snap_fields, locals);
                out.push(IrAction::SetRemove {
                    field: field.clone(),
                    expr: re,
                });
            }
            IrAction::MapInsert { field, key, value } => {
                out.push(IrAction::MapInsert {
                    field: field.clone(),
                    key: mw_rewrite_expr_with_snapshots(key, snap_fields, locals),
                    value: mw_rewrite_expr_with_snapshots(value, snap_fields, locals),
                });
            }
            IrAction::If {
                cond,
                then_actions,
                else_actions,
            } => {
                let rc = mw_rewrite_expr_with_snapshots(cond, snap_fields, locals);
                let mut tl = locals.clone();
                let mut el = locals.clone();
                out.push(IrAction::If {
                    cond: rc,
                    then_actions: mw_rewrite_actions_with_snapshots(
                        then_actions,
                        snap_fields,
                        &mut tl,
                    ),
                    else_actions: mw_rewrite_actions_with_snapshots(
                        else_actions,
                        snap_fields,
                        &mut el,
                    ),
                });
            }
            IrAction::ReturnOk(Some(e)) => {
                out.push(IrAction::ReturnOk(Some(mw_rewrite_expr_with_snapshots(
                    e,
                    snap_fields,
                    locals,
                ))));
            }
            other => out.push(other.clone()),
        }
    }
    out
}

fn mw_ver_bump_actions(fields: &BTreeSet<String>, bump_commits: bool) -> Vec<IrAction> {
    let mut bumps = Vec::new();
    for wf in fields {
        let vf = format!("__mw_ver_{wf}");
        bumps.push(IrAction::Assign {
            field: vf.clone(),
            expr: Expr::Binary {
                op: BinOp::Add,
                left: Box::new(Expr::Ident(vf)),
                right: Box::new(Expr::U64(1)),
            },
        });
    }
    if bump_commits {
        bumps.push(IrAction::Assign {
            field: "__mw_tx_commits".to_string(),
            expr: Expr::Binary {
                op: BinOp::Add,
                left: Box::new(Expr::Ident("__mw_tx_commits".to_string())),
                right: Box::new(Expr::U64(1)),
            },
        });
    }
    bumps
}

fn mw_append_commit_bumps(
    actions: &[IrAction],
    writes: &BTreeSet<String>,
    bump_commits: bool,
) -> Vec<IrAction> {
    let mut out = Vec::new();
    let mut saw_terminal = false;
    for act in actions {
        match act {
            IrAction::ReturnOk(_) => {
                out.extend(mw_ver_bump_actions(writes, bump_commits));
                out.push(act.clone());
                saw_terminal = true;
            }
            IrAction::ReturnErr(_) => {
                out.push(act.clone());
                saw_terminal = true;
            }
            IrAction::If {
                cond,
                then_actions,
                else_actions,
            } => {
                out.push(IrAction::If {
                    cond: cond.clone(),
                    then_actions: mw_append_commit_bumps(then_actions, writes, bump_commits),
                    else_actions: mw_append_commit_bumps(else_actions, writes, bump_commits),
                });
            }
            other => out.push(other.clone()),
        }
    }
    if !saw_terminal && !actions.is_empty() && !matches!(actions.last(), Some(IrAction::If { .. })) {
        out.extend(mw_ver_bump_actions(writes, bump_commits));
    }
    out
}

fn mw_wrap_isolation_check(
    commit_actions: Vec<IrAction>,
    ver_check_fields: &BTreeSet<String>,
    senv: StorageEnv,
) -> Vec<IrAction> {
    if ver_check_fields.is_empty() {
        return commit_actions;
    }
    let mut cond_opt: Option<Expr> = None;
    for vf in ver_check_fields {
        let eq = Expr::Binary {
            op: BinOp::Eq,
            left: Box::new(Expr::Ident(format!("__mw_ver_{vf}"))),
            right: Box::new(Expr::Ident(format!("__mw_sver_{vf}"))),
        };
        cond_opt = Some(match cond_opt {
            Some(prev) => Expr::Binary {
                op: BinOp::And,
                left: Box::new(prev),
                right: Box::new(eq),
            },
            None => eq,
        });
    }
    let err_tag = match senv {
        StorageEnv::SnapshotIsolation => "si_fcw_conflict",
        StorageEnv::Serializable => "ssi_conflict",
        _ => "mw_conflict",
    };
    vec![IrAction::If {
        cond: cond_opt.unwrap_or(Expr::Bool(true)),
        then_actions: commit_actions,
        else_actions: vec![IrAction::ReturnErr(err_tag.to_string())],
    }]
}

fn mw_thread_locals_and_bump_writes(
    actions: &[IrAction],
    extra_locals: &[String],
    tracked_writes: &BTreeSet<String>,
) -> Vec<IrAction> {
    let mut out = Vec::with_capacity(actions.len());
    for act in actions {
        match act {
            IrAction::ParkAt {
                checkpoint,
                captured_locals,
                effect,
                args,
            } => {
                let mut caps = captured_locals.clone();
                for el in extra_locals {
                    if !caps.contains(el) {
                        caps.push(el.clone());
                    }
                }
                out.push(IrAction::ParkAt {
                    checkpoint: checkpoint.clone(),
                    captured_locals: caps,
                    effect: effect.clone(),
                    args: args.clone(),
                });
            }
            IrAction::ParkQuorum {
                checkpoint,
                captured_locals,
                required,
                branches,
            } => {
                let mut caps = captured_locals.clone();
                for el in extra_locals {
                    if !caps.contains(el) {
                        caps.push(el.clone());
                    }
                }
                out.push(IrAction::ParkQuorum {
                    checkpoint: checkpoint.clone(),
                    captured_locals: caps,
                    required: *required,
                    branches: branches.clone(),
                });
            }
            IrAction::Assign { field, .. }
            | IrAction::SetInsert { field, .. }
            | IrAction::SetRemove { field, .. }
            | IrAction::MapInsert { field, .. } => {
                out.push(act.clone());
                if tracked_writes.contains(field) {
                    let vf = format!("__mw_ver_{field}");
                    out.push(IrAction::Assign {
                        field: vf.clone(),
                        expr: Expr::Binary {
                            op: BinOp::Add,
                            left: Box::new(Expr::Ident(vf)),
                            right: Box::new(Expr::U64(1)),
                        },
                    });
                }
            }
            IrAction::If {
                cond,
                then_actions,
                else_actions,
            } => {
                out.push(IrAction::If {
                    cond: cond.clone(),
                    then_actions: mw_thread_locals_and_bump_writes(
                        then_actions,
                        extra_locals,
                        tracked_writes,
                    ),
                    else_actions: mw_thread_locals_and_bump_writes(
                        else_actions,
                        extra_locals,
                        tracked_writes,
                    ),
                });
            }
            other => out.push(other.clone()),
        }
    }
    out
}

fn mw_instrument_cache_invalidation(
    actions: &[IrAction],
    db_fields: &BTreeSet<String>,
) -> Vec<IrAction> {
    let mut out = Vec::with_capacity(actions.len());
    for act in actions {
        match act {
            IrAction::Assign { field, .. }
            | IrAction::SetInsert { field, .. }
            | IrAction::SetRemove { field, .. }
            | IrAction::MapInsert { field, .. } => {
                out.push(act.clone());
                if db_fields.contains(field) {
                    out.push(IrAction::If {
                        cond: Expr::Binary {
                            op: BinOp::Lt,
                            left: Box::new(Expr::Ident("__mw_db_ver".to_string())),
                            right: Box::new(Expr::U64(3)),
                        },
                        then_actions: vec![IrAction::Assign {
                            field: "__mw_db_ver".to_string(),
                            expr: Expr::Binary {
                                op: BinOp::Add,
                                left: Box::new(Expr::Ident("__mw_db_ver".to_string())),
                                right: Box::new(Expr::U64(1)),
                            },
                        }],
                        else_actions: Vec::new(),
                    });
                    out.push(IrAction::Assign {
                        field: "__mw_cache_stale".to_string(),
                        expr: Expr::Bool(false),
                    });
                }
            }
            IrAction::If {
                cond,
                then_actions,
                else_actions,
            } => {
                out.push(IrAction::If {
                    cond: cond.clone(),
                    then_actions: mw_instrument_cache_invalidation(then_actions, db_fields),
                    else_actions: mw_instrument_cache_invalidation(else_actions, db_fields),
                });
            }
            other => out.push(other.clone()),
        }
    }
    out
}

pub use crate::middleware_ports::{
    MiddlewareAdapter, MiddlewarePortLang, emit_middleware_adapter_skeleton,
    emit_middleware_port_for_lang, emit_middleware_port_go, emit_middleware_port_java,
    emit_middleware_port_rust, emit_middleware_port_ts,
};

// ---------------------------------------------------------------------------
// 4. Assume-Guarantee Runtime Assumption Grounding (`consistency` <-> Kernel)
// ---------------------------------------------------------------------------

impl StorageEnv {
    /// Map a declared storage environment layer to its corresponding axiomatic consistency model.
    pub fn to_consistency_model(self) -> ConsistencyModel {
        match self {
            Self::ReadCommitted => ConsistencyModel::ReadCommitted,
            Self::SnapshotIsolation => ConsistencyModel::SnapshotIsolation,
            Self::Serializable => ConsistencyModel::Serializable,
            Self::Linearizable => ConsistencyModel::Linearizable,
            Self::Eventual => ConsistencyModel::ReadYourWrites,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GroundingVerdict {
    /// Runtime trace satisfied the declared middleware assumption AND app invariants hold.
    AssumptionHeldAppSafe,
    /// Runtime trace satisfied the declared assumption, yet app ALREADY violates an invariant.
    AssumptionHeldAppAlreadyBuggy,
    /// Runtime trace broke the declared assumption, AND re-checking the app under the
    /// empirically degraded middleware environment BREAKS a business invariant!
    AssumptionBrokenAppImpacted,
    /// Runtime trace broke the declared assumption, YET re-checking the app under the
    /// empirically degraded environment STILL PASSES all business invariants!
    AssumptionBrokenAppImmune,
}

impl GroundingVerdict {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::AssumptionHeldAppSafe => "ASSUMPTION_HELD_APP_SAFE",
            Self::AssumptionHeldAppAlreadyBuggy => "ASSUMPTION_HELD_APP_ALREADY_BUGGY",
            Self::AssumptionBrokenAppImpacted => "ASSUMPTION_BROKEN_APP_IMPACTED",
            Self::AssumptionBrokenAppImmune => "ASSUMPTION_BROKEN_APP_IMMUNE",
        }
    }

    pub fn app_impacted(self) -> bool {
        matches!(
            self,
            Self::AssumptionBrokenAppImpacted | Self::AssumptionHeldAppAlreadyBuggy
        )
    }

    pub fn assumption_held(self) -> bool {
        matches!(
            self,
            Self::AssumptionHeldAppSafe | Self::AssumptionHeldAppAlreadyBuggy
        )
    }
}

#[derive(Debug, Clone)]
pub struct AssumptionGroundingReport {
    pub module_name: String,
    pub verdict: GroundingVerdict,
    pub declared_storage: String,
    pub observed_storage: String,
    pub declared_check_ok: bool,
    pub declared_states_explored: usize,
    pub observed_check_ok: bool,
    pub observed_states_explored: usize,
    pub trace_report: ConsistencyReport,
    pub broken_invariant_id: Option<String>,
    pub broken_invariant_desc: Option<String>,
    pub counterexample_steps: Vec<String>,
}

fn storage_env_to_grounding_tier(s: StorageEnv) -> crate::assumption_grounding_v1::StorageTier {
    use crate::assumption_grounding_v1::StorageTier;
    match s {
        StorageEnv::Serializable => StorageTier::Serializable,
        StorageEnv::SnapshotIsolation => StorageTier::SnapshotIsolation,
        StorageEnv::Linearizable => StorageTier::Linearizable,
        StorageEnv::ReadCommitted => StorageTier::ReadCommitted,
        StorageEnv::Eventual => StorageTier::Eventual,
    }
}

fn grounding_tier_to_storage_env(t: crate::assumption_grounding_v1::StorageTier) -> StorageEnv {
    use crate::assumption_grounding_v1::StorageTier;
    match t {
        StorageTier::Serializable => StorageEnv::Serializable,
        StorageTier::SnapshotIsolation => StorageEnv::SnapshotIsolation,
        StorageTier::Linearizable => StorageEnv::Linearizable,
        StorageTier::ReadCommitted => StorageEnv::ReadCommitted,
        StorageTier::Eventual => StorageEnv::Eventual,
    }
}

/// Drive the self-hosted `assumption_grounding_v1` pure core (`spec/assumption_grounding.ilvm`,
/// `INV-ILVM-44`) with online RV `OnViolation::FailFast` monitoring after every transition.
fn drive_assumption_grounding_verified<
    P: crate::assumption_grounding_v1::AssumptionGroundingStatePort,
>(
    machine: &mut crate::assumption_grounding_v1::Machine,
    start: crate::assumption_grounding_v1::Input,
    port: &mut P,
    max_steps: usize,
) -> Result<Option<Result<(), &'static str>>, String> {
    use crate::assumption_grounding_v1::{Effect, Input, OnViolation, ViolationEvent};
    let mut pending: Option<Effect> = None;
    let mut violation: Option<ViolationEvent> = None;
    let mut fin = machine
        .observe(
            start,
            OnViolation::FailFast,
            |e| pending = Some(e),
            |v| violation = Some(v),
        )
        .map_err(|e| format!("assumption_grounding_v1 RV violation: {e}"))?;
    if let Some(v) = violation {
        return Err(format!("assumption_grounding_v1 RV violation {}: {}", v.invariant_id, v.description));
    }
    let mut steps = 0usize;
    while let Some(eff) = pending.take() {
        if steps >= max_steps {
            return Err("assumption_grounding_v1 max_steps exceeded".to_string());
        }
        steps += 1;
        let outcome = port.execute(eff, &mut machine.state);
        fin = machine
            .observe(
                Input::Resume(outcome),
                OnViolation::FailFast,
                |e| pending = Some(e),
                |v| violation = Some(v),
            )
            .map_err(|e| format!("assumption_grounding_v1 RV violation: {e}"))?;
        if let Some(v) = violation {
            return Err(format!("assumption_grounding_v1 RV violation {}: {}", v.invariant_id, v.description));
        }
    }
    Ok(fin)
}

struct CoreGroundingPort<'a> {
    module: &'a IrModule,
    eff_declared: &'a MiddlewareEnvSpec,
    declared_storage: StorageEnv,
    history: &'a ConsistencyHistory,
    checked_model: ConsistencyModel,
    base_cfg: &'a CheckConfig,
    rep_decl: Option<crate::checker::CheckReport>,
    trace_report: Option<ConsistencyReport>,
    degraded_storage: Option<StorageEnv>,
    observed_label: String,
    rep_deg: Option<crate::checker::CheckReport>,
    fatal_diag: Option<Diagnostic>,
}

impl crate::assumption_grounding_v1::AssumptionGroundingStatePort for CoreGroundingPort<'_> {
    fn execute(
        &mut self,
        effect: crate::assumption_grounding_v1::Effect,
        state: &mut crate::assumption_grounding_v1::AssumptionGroundingState,
    ) -> crate::assumption_grounding_v1::EffectOutcome {
        use crate::assumption_grounding_v1::{
            CheckOutcome, Effect, EffectOutcome, TraceOutcome,
        };
        match effect {
            Effect::SealDeclaredCheck => {
                let composed_decl = compose_module_with_env(self.module, self.eff_declared);
                let mut cfg_decl = self.base_cfg.clone();
                cfg_decl.max_concurrent_frames = cfg_decl
                    .max_concurrent_frames
                    .max(composed_decl.recommended_concurrency);
                match check_module(&composed_decl.ir, &cfg_decl) {
                    Ok(rep) => {
                        self.rep_decl = Some(rep);
                        state.declared_sealed = true;
                        EffectOutcome::SealDeclaredCheckOk
                    }
                    Err(diag) => {
                        self.fatal_diag = Some(diag);
                        EffectOutcome::Rejected
                    }
                }
            }
            Effect::ReadDeclaredOutcome => match &self.rep_decl {
                Some(rep) if rep.is_ok() => {
                    EffectOutcome::ReadDeclaredOutcomeOk(CheckOutcome::Safe)
                }
                Some(_) => EffectOutcome::ReadDeclaredOutcomeOk(CheckOutcome::Buggy),
                None => EffectOutcome::Rejected,
            },
            Effect::SealTraceAudit => {
                let rep = check_consistency(self.history, self.checked_model);
                self.trace_report = Some(rep);
                state.trace_sealed = true;
                EffectOutcome::SealTraceAuditOk
            }
            Effect::ReadTraceOutcome => match &self.trace_report {
                Some(rep) if rep.ok => {
                    self.observed_label = self.declared_storage.as_str().to_string();
                    EffectOutcome::ReadTraceOutcomeOk(TraceOutcome::Conforms)
                }
                Some(_) => EffectOutcome::ReadTraceOutcomeOk(TraceOutcome::Violated),
                None => EffectOutcome::Rejected,
            },
            Effect::InferDegradedTier => {
                let (deg, label) = match self.declared_storage {
                    StorageEnv::Serializable => {
                        if check_consistency(self.history, ConsistencyModel::SnapshotIsolation).ok {
                            (StorageEnv::SnapshotIsolation, "storage:si".to_string())
                        } else if check_consistency(self.history, ConsistencyModel::ReadCommitted).ok
                        {
                            (StorageEnv::ReadCommitted, "storage:rc".to_string())
                        } else {
                            (
                                StorageEnv::ReadCommitted,
                                "storage:below-rc (re-checked as storage:rc)".to_string(),
                            )
                        }
                    }
                    StorageEnv::SnapshotIsolation => {
                        if check_consistency(self.history, ConsistencyModel::ReadCommitted).ok {
                            (StorageEnv::ReadCommitted, "storage:rc".to_string())
                        } else {
                            (
                                StorageEnv::ReadCommitted,
                                "storage:below-rc (re-checked as storage:rc)".to_string(),
                            )
                        }
                    }
                    StorageEnv::Linearizable
                    | StorageEnv::ReadCommitted
                    | StorageEnv::Eventual => {
                        (StorageEnv::Eventual, "storage:eventual".to_string())
                    }
                };
                self.degraded_storage = Some(deg);
                self.observed_label = label;
                EffectOutcome::InferDegradedTierOk(storage_env_to_grounding_tier(deg))
            }
            Effect::SealDegradedCheck => {
                let deg = self
                    .degraded_storage
                    .unwrap_or_else(|| grounding_tier_to_storage_env(state.observed_level));
                let mut degraded_env = self.eff_declared.clone();
                degraded_env.storage = Some(deg);
                let composed_deg = compose_module_with_env(self.module, &degraded_env);
                let mut cfg_deg = self.base_cfg.clone();
                cfg_deg.max_concurrent_frames = cfg_deg
                    .max_concurrent_frames
                    .max(composed_deg.recommended_concurrency);
                match check_module(&composed_deg.ir, &cfg_deg) {
                    Ok(rep) => {
                        self.rep_deg = Some(rep);
                        state.degraded_sealed = true;
                        EffectOutcome::SealDegradedCheckOk
                    }
                    Err(diag) => {
                        self.fatal_diag = Some(diag);
                        EffectOutcome::Rejected
                    }
                }
            }
            Effect::ReadDegradedOutcome => match &self.rep_deg {
                Some(rep) if rep.is_ok() => {
                    EffectOutcome::ReadDegradedOutcomeOk(CheckOutcome::Safe)
                }
                Some(_) => EffectOutcome::ReadDegradedOutcomeOk(CheckOutcome::Buggy),
                None => EffectOutcome::Rejected,
            },
        }
    }
}

/// Closed-loop Assume-Guarantee Runtime Grounding (`INV-ILVM-44`):
/// Driven end-to-end by the self-hosted `assumption_grounding_v1` pure decision core
/// (`spec/assumption_grounding.ilvm`) with online RV `OnViolation::FailFast` monitoring:
/// 1. Verifies `module` in `ilvm-core`'s BFS kernel under `declared_env` (`Assume(env) |- App |= Inv`).
/// 2. Audits real runtime `history` via `consistency::check_consistency` against the declared storage SLA.
/// 3. If the real middleware broke its SLA, infers the strongest empirically observed storage level
///    on the strict degradation lattice and automatically re-verifies `module` under that degraded `--env`,
///    classifying whether the anomaly actually breaks a business invariant (`IMPACTED`) or the app is
///    formally immune (`IMMUNE`).
pub fn ground_middleware_assumption(
    module: &IrModule,
    declared_env: &MiddlewareEnvSpec,
    history: &ConsistencyHistory,
    model_override: Option<ConsistencyModel>,
    base_cfg: &CheckConfig,
) -> Result<AssumptionGroundingReport, Diagnostic> {
    use crate::assumption_grounding_v1::{GroundingVerdictKind, Input, Machine};

    let declared_storage = declared_env.storage.unwrap_or(StorageEnv::Serializable);
    let mut eff_declared = declared_env.clone();
    eff_declared.storage = Some(declared_storage);
    let checked_model = model_override.unwrap_or_else(|| declared_storage.to_consistency_model());

    let mut machine = Machine::new();
    let mut port = CoreGroundingPort {
        module,
        eff_declared: &eff_declared,
        declared_storage,
        history,
        checked_model,
        base_cfg,
        rep_decl: None,
        trace_report: None,
        degraded_storage: None,
        observed_label: declared_storage.as_str().to_string(),
        rep_deg: None,
        fatal_diag: None,
    };

    if let Err(rv_err) = drive_assumption_grounding_verified(
        &mut machine,
        Input::StartEvaluateGrounding {
            declared: storage_env_to_grounding_tier(declared_storage),
        },
        &mut port,
        16,
    ) {
        return Err(Diagnostic::new(None, "E_ASSUMPTION_GROUNDING_RV", rv_err));
    }

    if let Some(diag) = port.fatal_diag.take() {
        return Err(diag);
    }

    let rep_decl = port.rep_decl.ok_or_else(|| {
        Diagnostic::new(
            None,
            "E_ASSUMPTION_GROUNDING_FAIL_CLOSED",
            "self-hosted assumption_grounding_v1 terminated without nominal BFS report",
        )
    })?;
    let trace_report = port.trace_report.ok_or_else(|| {
        Diagnostic::new(
            None,
            "E_ASSUMPTION_GROUNDING_FAIL_CLOSED",
            "self-hosted assumption_grounding_v1 terminated without trace consistency report",
        )
    })?;

    let declared_check_ok = rep_decl.is_ok();
    let extract_failure = |rep: &crate::checker::CheckReport| {
        if let Some(ref cex) = rep.violation {
            (
                Some(cex.invariant_id.clone()),
                Some(cex.business_description.clone()),
                cex.trace.iter().map(|s| s.event.clone()).collect(),
            )
        } else {
            (
                Some("LIVENESS".to_string()),
                rep.liveness_violation
                    .as_ref()
                    .map(|l| l.business_description.clone()),
                Vec::new(),
            )
        }
    };

    let (verdict, observed_check_ok, observed_states_explored, inv_id, inv_desc, steps) =
        match machine.state.verdict {
            GroundingVerdictKind::Safe => (
                GroundingVerdict::AssumptionHeldAppSafe,
                declared_check_ok,
                rep_decl.states_explored,
                None,
                None,
                Vec::new(),
            ),
            GroundingVerdictKind::AlreadyBuggy => {
                let (id, desc, st) = extract_failure(&rep_decl);
                (
                    GroundingVerdict::AssumptionHeldAppAlreadyBuggy,
                    declared_check_ok,
                    rep_decl.states_explored,
                    id,
                    desc,
                    st,
                )
            }
            GroundingVerdictKind::BrokenImmune => {
                let deg_states = port
                    .rep_deg
                    .as_ref()
                    .map(|r| r.states_explored)
                    .unwrap_or(0);
                (
                    GroundingVerdict::AssumptionBrokenAppImmune,
                    true,
                    deg_states,
                    None,
                    None,
                    Vec::new(),
                )
            }
            GroundingVerdictKind::BrokenImpacted => {
                let rep_deg = port.rep_deg.as_ref().ok_or_else(|| {
                    Diagnostic::new(
                        None,
                        "E_ASSUMPTION_GROUNDING_FAIL_CLOSED",
                        "self-hosted assumption_grounding_v1 reached BrokenImpacted without degraded BFS report",
                    )
                })?;
                let (id, desc, st) = extract_failure(rep_deg);
                (
                    GroundingVerdict::AssumptionBrokenAppImpacted,
                    false,
                    rep_deg.states_explored,
                    id,
                    desc,
                    st,
                )
            }
            GroundingVerdictKind::Pending | GroundingVerdictKind::FailClosedError => {
                return Err(Diagnostic::new(
                    None,
                    "E_ASSUMPTION_GROUNDING_FAIL_CLOSED",
                    format!(
                        "self-hosted assumption_grounding_v1 failed closed (phase={:?}, verdict={:?})",
                        machine.state.phase, machine.state.verdict
                    ),
                ));
            }
        };

    Ok(AssumptionGroundingReport {
        module_name: module.name.clone(),
        verdict,
        declared_storage: declared_storage.as_str().to_string(),
        observed_storage: port.observed_label,
        declared_check_ok,
        declared_states_explored: rep_decl.states_explored,
        observed_check_ok,
        observed_states_explored,
        trace_report,
        broken_invariant_id: inv_id,
        broken_invariant_desc: inv_desc,
        counterexample_steps: steps,
    })
}

pub fn format_assumption_grounding_json(rep: &AssumptionGroundingReport) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    let _ = writeln!(out, "  \"module\": \"{}\",", json_esc(&rep.module_name));
    let _ = writeln!(out, "  \"verdict\": \"{}\",", rep.verdict.as_str());
    let _ = writeln!(
        out,
        "  \"assumption_held\": {},",
        rep.verdict.assumption_held()
    );
    let _ = writeln!(out, "  \"app_impacted\": {},", rep.verdict.app_impacted());
    let _ = writeln!(
        out,
        "  \"declared_storage\": \"{}\",",
        json_esc(&rep.declared_storage)
    );
    let _ = writeln!(
        out,
        "  \"observed_storage\": \"{}\",",
        json_esc(&rep.observed_storage)
    );
    let _ = writeln!(
        out,
        "  \"declared_check_ok\": {},",
        rep.declared_check_ok
    );
    let _ = writeln!(
        out,
        "  \"declared_states_explored\": {},",
        rep.declared_states_explored
    );
    let _ = writeln!(
        out,
        "  \"observed_check_ok\": {},",
        rep.observed_check_ok
    );
    let _ = writeln!(
        out,
        "  \"observed_states_explored\": {},",
        rep.observed_states_explored
    );
    let _ = writeln!(
        out,
        "  \"trace_model\": \"{}\",",
        rep.trace_report.model.as_str()
    );
    let _ = writeln!(out, "  \"trace_ok\": {},", rep.trace_report.ok);
    out.push_str("  \"trace_anomalies\": [");
    for (i, v) in rep.trace_report.violations.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(
            out,
            "{{\"anomaly\": \"{}\", \"cycle\": \"{}\"}}",
            json_esc(&v.anomaly),
            json_esc(&format_cycle(&v.cycle))
        );
    }
    out.push_str("],\n");
    match &rep.broken_invariant_id {
        Some(id) => {
            let _ = writeln!(out, "  \"broken_invariant\": \"{}\",", json_esc(id));
        }
        None => out.push_str("  \"broken_invariant\": null,\n"),
    }
    match &rep.broken_invariant_desc {
        Some(desc) => {
            let _ = writeln!(
                out,
                "  \"broken_invariant_description\": \"{}\",",
                json_esc(desc)
            );
        }
        None => out.push_str("  \"broken_invariant_description\": null,\n"),
    }
    let steps: Vec<String> = rep
        .counterexample_steps
        .iter()
        .map(|s| format!("\"{}\"", json_esc(s)))
        .collect();
    let _ = writeln!(out, "  \"counterexample_steps\": [{}]", steps.join(", "));
    out.push_str("}\n");
    out
}
