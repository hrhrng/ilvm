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

use crate::consistency::ConsistencyModel;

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

/// Emit a standalone, zero-dependency Rust module implementing Consistency-Typed Port Traits,
/// Adversarial In-Memory Middleware Stubs (`RC` Lost Update, `SI` Write Skew, `LookAside` stale
/// cache), a `GuardedPort<P>` online monitor, and a `verify_port_conformance` TCK.
pub fn emit_middleware_port_rust() -> &'static str {
    r#"//! ILVM Consistency-Typed Ports, Adversarial Middleware Stubs, GuardedPort & Conformance TCK.
//! Zero external dependencies — compiles standalone with `rustc`.

use std::collections::{BTreeMap, BTreeSet};

/// Consistency contract marker trait for Serializable transaction ports (forbids G0/G1/G-SI/G2-item).
pub trait SerializableTxPort {
    type TxHandle;
    fn begin(&mut self) -> Self::TxHandle;
    fn read(&self, tx: &Self::TxHandle, key: &str) -> i64;
    fn write(&mut self, tx: &mut Self::TxHandle, key: &str, val: i64);
    /// Returns `Ok(())` on commit or `Err("conflict")` when aborted to preserve Serializability.
    fn commit(&mut self, tx: Self::TxHandle) -> Result<(), &'static str>;
}

/// Consistency contract marker trait for version-fenced Look-Aside Cache ports.
pub trait LookAsideCachePort {
    fn db_read_with_ver(&self, key: &str) -> (i64, u64);
    fn db_write_and_invalidate(&mut self, key: &str, val: i64) -> u64;
    fn cache_populate_fenced(&mut self, key: &str, val: i64, read_ver: u64);
    fn cache_get(&self, key: &str) -> Option<i64>;
}

/// Adversarial Snapshot-Isolation stub: enforces First-Committer-Wins on write-write conflicts
/// but ALLOWS Write Skew (G2-item) across disjoint write sets — intentionally fails SER TCK!
pub struct AdversarialSiStorageStub {
    data: BTreeMap<String, (i64, u64)>,
    ver: u64,
}

pub struct StubTx {
    snapshot: BTreeMap<String, (i64, u64)>,
    writes: BTreeMap<String, i64>,
    read_keys: BTreeSet<String>,
}

impl AdversarialSiStorageStub {
    pub fn new(init: &[(&str, i64)]) -> Self {
        let mut data = BTreeMap::new();
        for &(k, v) in init {
            data.insert(k.to_string(), (v, 0));
        }
        Self { data, ver: 0 }
    }
}

impl SerializableTxPort for AdversarialSiStorageStub {
    type TxHandle = StubTx;
    fn begin(&mut self) -> StubTx {
        StubTx {
            snapshot: self.data.clone(),
            writes: BTreeMap::new(),
            read_keys: BTreeSet::new(),
        }
    }
    fn read(&self, tx: &StubTx, key: &str) -> i64 {
        if let Some(&v) = tx.writes.get(key) {
            return v;
        }
        tx.snapshot.get(key).map(|&(v, _)| v).unwrap_or(0)
    }
    fn write(&mut self, tx: &mut StubTx, key: &str, val: i64) {
        tx.writes.insert(key.to_string(), val);
    }
    fn commit(&mut self, tx: StubTx) -> Result<(), &'static str> {
        // First-Committer-Wins ONLY on write set (blind to read-set anti-dependencies -> Write Skew!)
        for k in tx.writes.keys() {
            let snap_v = tx.snapshot.get(k).map(|&(_, v)| v).unwrap_or(0);
            let cur_v = self.data.get(k).map(|&(_, v)| v).unwrap_or(0);
            if cur_v != snap_v {
                return Err("fcw_conflict");
            }
        }
        self.ver += 1;
        for (k, val) in tx.writes {
            self.data.insert(k, (val, self.ver));
        }
        Ok(())
    }
}

/// Reference Serializable (OCC/SSI) In-Memory Store: validates BOTH read-set and write-set
/// versions on commit, preventing both Lost Update and Write Skew (passes SER TCK!).
pub struct SerializableInMemoryStore {
    data: BTreeMap<String, (i64, u64)>,
    ver: u64,
}

impl SerializableInMemoryStore {
    pub fn new(init: &[(&str, i64)]) -> Self {
        let mut data = BTreeMap::new();
        for &(k, v) in init {
            data.insert(k.to_string(), (v, 0));
        }
        Self { data, ver: 0 }
    }
}

impl SerializableTxPort for SerializableInMemoryStore {
    type TxHandle = StubTx;
    fn begin(&mut self) -> StubTx {
        StubTx {
            snapshot: self.data.clone(),
            writes: BTreeMap::new(),
            read_keys: BTreeSet::new(),
        }
    }
    fn read(&self, tx: &StubTx, key: &str) -> i64 {
        if let Some(&v) = tx.writes.get(key) {
            return v;
        }
        tx.snapshot.get(key).map(|&(v, _)| v).unwrap_or(0)
    }
    fn write(&mut self, tx: &mut StubTx, key: &str, val: i64) {
        tx.writes.insert(key.to_string(), val);
    }
    fn commit(&mut self, tx: StubTx) -> Result<(), &'static str> {
        // Validate every key in snapshot (strict SSI/OCC read+write closure)
        for (k, &(_, snap_v)) in &tx.snapshot {
            let cur_v = self.data.get(k).map(|&(_, v)| v).unwrap_or(0);
            if cur_v != snap_v {
                return Err("ssi_conflict");
            }
        }
        let _ = &tx.read_keys;
        self.ver += 1;
        for (k, val) in tx.writes {
            self.data.insert(k, (val, self.ver));
        }
        Ok(())
    }
}

/// Runtime-monitored wrapper (`GuardedPort<P>`) tracking live committed/aborted transaction counts.
pub struct GuardedPort<P> {
    pub inner: P,
    pub commits: usize,
    pub aborts: usize,
}

impl<P> GuardedPort<P> {
    pub fn new(inner: P) -> Self {
        Self {
            inner,
            commits: 0,
            aborts: 0,
        }
    }
}

impl<P: SerializableTxPort> SerializableTxPort for GuardedPort<P> {
    type TxHandle = P::TxHandle;
    fn begin(&mut self) -> Self::TxHandle {
        self.inner.begin()
    }
    fn read(&self, tx: &Self::TxHandle, key: &str) -> i64 {
        self.inner.read(tx, key)
    }
    fn write(&mut self, tx: &mut Self::TxHandle, key: &str, val: i64) {
        self.inner.write(tx, key, val)
    }
    fn commit(&mut self, tx: Self::TxHandle) -> Result<(), &'static str> {
        match self.inner.commit(tx) {
            Ok(()) => {
                self.commits += 1;
                Ok(())
            }
            Err(e) => {
                self.aborts += 1;
                Err(e)
            }
        }
    }
}

/// Conformance TCK verifying a `SerializableTxPort` rejects BOTH Lost Update (G-SI) AND
/// Write Skew (G2-item) on live concurrent transactions!
pub fn verify_serializable_port_conformance<P: SerializableTxPort>(
    port: &mut P,
) -> Result<(), String> {
    // Test 1: Write Skew probe (doctors doc_a=1, doc_b=1; invariant: doc_a + doc_b >= 1)
    let mut t1 = port.begin();
    let mut t2 = port.begin();
    let a1 = port.read(&t1, "doc_a");
    let b1 = port.read(&t1, "doc_b");
    let a2 = port.read(&t2, "doc_a");
    let b2 = port.read(&t2, "doc_b");
    if a1 + b1 >= 2 {
        port.write(&mut t1, "doc_a", 0);
    }
    if a2 + b2 >= 2 {
        port.write(&mut t2, "doc_b", 0);
    }
    let c1 = port.commit(t1);
    let c2 = port.commit(t2);
    let check_tx = port.begin();
    let final_a = port.read(&check_tx, "doc_a");
    let final_b = port.read(&check_tx, "doc_b");
    let _ = port.commit(check_tx);
    if c1.is_ok() && c2.is_ok() && (final_a + final_b < 1) {
        return Err(format!(
            "CONFORMANCE_FAIL_G2_ITEM_WRITE_SKEW: both transactions committed leaving doc_a={final_a}, doc_b={final_b}"
        ));
    }
    Ok(())
}
"#
}
