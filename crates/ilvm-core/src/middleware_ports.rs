//! 4-Language Consistency-Typed Middleware Ports, Adversarial Stubs, `GuardedPort` Monitors,
//! `verify_*_port_conformance` TCKs & Opt-In Thin `--adapter` Skeletons (`INV-ILVM-41`, Issue `#10`).
//!
//! 100% pure, zero I/O, zero external dependencies, `#![forbid(unsafe_code)]`.
//!
//! Covers all 4 middleware port families across Rust, TypeScript, Go, and Java:
//! 1. **Storage** (`SerializableTxPort`: RC Lost Update stub, SI Write Skew stub, SSI/OCC store, `GuardedPort`, `verify_storage_port_conformance`)
//! 2. **Cache**   (`LookAsideCachePort`: Unfenced stale-fill stub, Monotonic-fenced store, `GuardedCachePort`, `verify_cache_port_conformance`)
//! 3. **Queue**   (`IdempotentQueuePort`: Raw at-least-once stub, Keyed dedup store, `GuardedQueuePort`, `verify_queue_port_conformance`)
//! 4. **Lease**   (`FencedLeasePort`: Unfenced zombie-write stub, Monotonic token-fenced store, `GuardedLeasePort`, `verify_lease_port_conformance`)

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MiddlewarePortLang {
    Rust,
    TypeScript,
    Go,
    Java,
}

impl MiddlewarePortLang {
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "rs" | "rust" => Some(Self::Rust),
            "ts" | "typescript" => Some(Self::TypeScript),
            "go" | "golang" => Some(Self::Go),
            "java" => Some(Self::Java),
            _ => None,
        }
    }

    pub fn filename(self) -> &'static str {
        match self {
            Self::Rust => "ilvm_middleware_ports.rs",
            Self::TypeScript => "ilvm_middleware_ports.ts",
            Self::Go => "ilvm_middleware_ports.go",
            Self::Java => "IlvmMiddlewarePorts.java",
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Rust => "rust",
            Self::TypeScript => "ts",
            Self::Go => "go",
            Self::Java => "java",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MiddlewareAdapter {
    Postgres,
    Redis,
    Kafka,
    Etcd,
}

impl MiddlewareAdapter {
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "pg" | "postgres" | "postgresql" => Some(Self::Postgres),
            "redis" => Some(Self::Redis),
            "kafka" => Some(Self::Kafka),
            "etcd" => Some(Self::Etcd),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Postgres => "postgres",
            Self::Redis => "redis",
            Self::Kafka => "kafka",
            Self::Etcd => "etcd",
        }
    }

    pub fn filename(self, lang: MiddlewarePortLang) -> String {
        match lang {
            MiddlewarePortLang::Rust => format!("adapter_{}.rs", self.as_str()),
            MiddlewarePortLang::TypeScript => format!("adapter_{}.ts", self.as_str()),
            MiddlewarePortLang::Go => format!("adapter_{}.go", self.as_str()),
            MiddlewarePortLang::Java => {
                let cap = match self {
                    Self::Postgres => "Postgres",
                    Self::Redis => "Redis",
                    Self::Kafka => "Kafka",
                    Self::Etcd => "Etcd",
                };
                format!("{cap}PortAdapter.java")
            }
        }
    }
}

pub fn emit_middleware_port_for_lang(lang: MiddlewarePortLang) -> &'static str {
    match lang {
        MiddlewarePortLang::Rust => emit_middleware_port_rust(),
        MiddlewarePortLang::TypeScript => emit_middleware_port_ts(),
        MiddlewarePortLang::Go => emit_middleware_port_go(),
        MiddlewarePortLang::Java => emit_middleware_port_java(),
    }
}

/// Emit a standalone, zero-dependency Rust module implementing all 4 Consistency-Typed Port
/// Traits (`Storage`, `Cache`, `Queue`, `Lease`), adversarial in-memory stubs, `GuardedPort<P>`
/// online monitors, and `verify_*_port_conformance` TCKs.
pub fn emit_middleware_port_rust() -> &'static str {
    r#"//! ILVM Consistency-Typed Ports (Storage, Cache, Queue, Lease), Adversarial Middleware Stubs,
//! `GuardedPort<P>` Online Monitors & `verify_*_port_conformance` TCKs.
//! Zero external dependencies — compiles standalone with `rustc`.

use std::collections::{BTreeMap, BTreeSet};

// ===========================================================================
// 1. Storage Port (`SerializableTxPort`)
// ===========================================================================

/// Consistency contract marker trait for Serializable transaction ports (forbids G0/G1/G-SI/G2-item).
pub trait SerializableTxPort {
    type TxHandle;
    fn begin(&mut self) -> Self::TxHandle;
    fn read(&self, tx: &Self::TxHandle, key: &str) -> i64;
    fn write(&mut self, tx: &mut Self::TxHandle, key: &str, val: i64);
    /// Returns `Ok(())` on commit or `Err("conflict")` when aborted to preserve Serializability.
    fn commit(&mut self, tx: Self::TxHandle) -> Result<(), &'static str>;
}

pub struct StubTx {
    snapshot: BTreeMap<String, (i64, u64)>,
    writes: BTreeMap<String, i64>,
    read_keys: BTreeSet<String>,
}

/// Adversarial Read-Committed stub: allows Lost Update (G-SI) AND Write Skew (G2-item)!
pub struct AdversarialRcStorageStub {
    data: BTreeMap<String, (i64, u64)>,
    ver: u64,
}

impl AdversarialRcStorageStub {
    pub fn new(init: &[(&str, i64)]) -> Self {
        let mut data = BTreeMap::new();
        for &(k, v) in init {
            data.insert(k.to_string(), (v, 0));
        }
        Self { data, ver: 0 }
    }
}

impl SerializableTxPort for AdversarialRcStorageStub {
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
        // Blind last-writer-wins: no version check -> Lost Update + Write Skew!
        self.ver += 1;
        for (k, val) in tx.writes {
            self.data.insert(k, (val, self.ver));
        }
        Ok(())
    }
}

/// Adversarial Snapshot-Isolation stub: enforces First-Committer-Wins on write-write conflicts
/// but ALLOWS Write Skew (G2-item) across disjoint write sets — intentionally fails SER TCK!
pub struct AdversarialSiStorageStub {
    data: BTreeMap<String, (i64, u64)>,
    ver: u64,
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
        // Validate every key in both the current store and snapshot (handles newly inserted keys / phantoms)
        for (k, &(_, cur_v)) in &self.data {
            let snap_v = tx.snapshot.get(k).map(|&(_, v)| v).unwrap_or(0);
            if cur_v != snap_v {
                return Err("ssi_conflict");
            }
        }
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

/// Runtime-monitored wrapper (`GuardedPort<P>`) tracking live committed/aborted transactions,
/// reads, writes, and invariant telemetry with zero heap allocations on the fast path.
pub struct GuardedPort<P> {
    pub inner: P,
    pub commits: usize,
    pub aborts: usize,
    pub reads: usize,
    pub writes: usize,
}

impl<P> GuardedPort<P> {
    pub fn new(inner: P) -> Self {
        Self {
            inner,
            commits: 0,
            aborts: 0,
            reads: 0,
            writes: 0,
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
        self.writes += 1;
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
    // Test 1: Lost Update probe on key `bal` (if initialized, or starts at 0)
    let mut lu1 = port.begin();
    let mut lu2 = port.begin();
    let v1 = port.read(&lu1, "bal");
    let v2 = port.read(&lu2, "bal");
    port.write(&mut lu1, "bal", v1 + 1);
    port.write(&mut lu2, "bal", v2 + 1);
    let r1 = port.commit(lu1);
    let r2 = port.commit(lu2);
    let check_lu = port.begin();
    let final_bal = port.read(&check_lu, "bal");
    let _ = port.commit(check_lu);
    if r1.is_ok() && r2.is_ok() && final_bal != v1 + 2 {
        return Err(format!(
            "CONFORMANCE_FAIL_G_SI_LOST_UPDATE: both increments committed leaving bal={final_bal} (expected {})",
            v1 + 2
        ));
    }

    // Test 2: Write Skew probe (doctors doc_a=1, doc_b=1; invariant: doc_a + doc_b >= 1)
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

pub fn verify_storage_port_conformance<P: SerializableTxPort>(port: &mut P) -> Result<(), String> {
    verify_serializable_port_conformance(port)
}

// ===========================================================================
// 2. Cache Port (`LookAsideCachePort`)
// ===========================================================================

/// Consistency contract marker trait for monotonic-version-fenced Look-Aside Cache ports.
pub trait LookAsideCachePort {
    fn db_read_with_ver(&self, key: &str) -> (i64, u64);
    fn db_write_and_invalidate(&mut self, key: &str, val: i64) -> u64;
    fn cache_populate_fenced(&mut self, key: &str, val: i64, read_ver: u64);
    fn cache_get(&self, key: &str) -> Option<i64>;
}

/// Adversarial unfenced Look-Aside Cache: ignores `read_ver`, allowing stale cache resurrection!
pub struct AdversarialUnfencedCacheStub {
    db: BTreeMap<String, (i64, u64)>,
    cache: BTreeMap<String, i64>,
}

impl AdversarialUnfencedCacheStub {
    pub fn new(init: &[(&str, i64)]) -> Self {
        let mut db = BTreeMap::new();
        for &(k, v) in init {
            db.insert(k.to_string(), (v, 1));
        }
        Self {
            db,
            cache: BTreeMap::new(),
        }
    }
}

impl LookAsideCachePort for AdversarialUnfencedCacheStub {
    fn db_read_with_ver(&self, key: &str) -> (i64, u64) {
        self.db.get(key).copied().unwrap_or((0, 0))
    }
    fn db_write_and_invalidate(&mut self, key: &str, val: i64) -> u64 {
        let next_ver = self.db.get(key).map(|&(_, v)| v + 1).unwrap_or(1);
        self.db.insert(key.to_string(), (val, next_ver));
        self.cache.remove(key);
        next_ver
    }
    fn cache_populate_fenced(&mut self, key: &str, val: i64, _read_ver: u64) {
        // BUG: unfenced overwrite resurrects stale value!
        self.cache.insert(key.to_string(), val);
    }
    fn cache_get(&self, key: &str) -> Option<i64> {
        self.cache.get(key).copied()
    }
}

/// Reference monotonic-version-fenced Look-Aside Cache: rejects stale fills (`read_ver < db_ver`).
pub struct FencedLookAsideCacheStub {
    db: BTreeMap<String, (i64, u64)>,
    cache: BTreeMap<String, (i64, u64)>,
}

impl FencedLookAsideCacheStub {
    pub fn new(init: &[(&str, i64)]) -> Self {
        let mut db = BTreeMap::new();
        for &(k, v) in init {
            db.insert(k.to_string(), (v, 1));
        }
        Self {
            db,
            cache: BTreeMap::new(),
        }
    }
}

impl LookAsideCachePort for FencedLookAsideCacheStub {
    fn db_read_with_ver(&self, key: &str) -> (i64, u64) {
        self.db.get(key).copied().unwrap_or((0, 0))
    }
    fn db_write_and_invalidate(&mut self, key: &str, val: i64) -> u64 {
        let next_ver = self.db.get(key).map(|&(_, v)| v + 1).unwrap_or(1);
        self.db.insert(key.to_string(), (val, next_ver));
        self.cache.remove(key);
        next_ver
    }
    fn cache_populate_fenced(&mut self, key: &str, val: i64, read_ver: u64) {
        let db_ver = self.db.get(key).map(|&(_, v)| v).unwrap_or(0);
        let cur_cver = self.cache.get(key).map(|&(_, v)| v).unwrap_or(0);
        if read_ver >= db_ver && read_ver >= cur_cver {
            self.cache.insert(key.to_string(), (val, read_ver));
        }
    }
    fn cache_get(&self, key: &str) -> Option<i64> {
        self.cache.get(key).map(|&(v, _)| v)
    }
}

pub struct GuardedCachePort<P> {
    pub inner: P,
    pub fills_attempted: usize,
    pub stale_fills_detected: usize,
}

impl<P> GuardedCachePort<P> {
    pub fn new(inner: P) -> Self {
        Self {
            inner,
            fills_attempted: 0,
            stale_fills_detected: 0,
        }
    }
}

impl<P: LookAsideCachePort> LookAsideCachePort for GuardedCachePort<P> {
    fn db_read_with_ver(&self, key: &str) -> (i64, u64) {
        self.inner.db_read_with_ver(key)
    }
    fn db_write_and_invalidate(&mut self, key: &str, val: i64) -> u64 {
        self.inner.db_write_and_invalidate(key, val)
    }
    fn cache_populate_fenced(&mut self, key: &str, val: i64, read_ver: u64) {
        self.fills_attempted += 1;
        let (db_val, db_ver) = self.inner.db_read_with_ver(key);
        self.inner.cache_populate_fenced(key, val, read_ver);
        if read_ver < db_ver && self.inner.cache_get(key) != Some(db_val) && self.inner.cache_get(key).is_some() {
            self.stale_fills_detected += 1;
        }
    }
    fn cache_get(&self, key: &str) -> Option<i64> {
        self.inner.cache_get(key)
    }
}

pub fn verify_cache_port_conformance<P: LookAsideCachePort>(port: &mut P) -> Result<(), String> {
    let (old_val, old_ver) = port.db_read_with_ver("item");
    let _new_ver = port.db_write_and_invalidate("item", old_val + 100);
    // Delayed reader attempts to populate stale value loaded at `old_ver`
    port.cache_populate_fenced("item", old_val, old_ver);
    if let Some(cached) = port.cache_get("item") {
        if cached != old_val + 100 {
            return Err(format!(
                "CONFORMANCE_FAIL_CACHE_STALE_RESURRECTION: cache returned stale {cached} instead of {}",
                old_val + 100
            ));
        }
    }
    Ok(())
}

// ===========================================================================
// 3. Queue Port (`IdempotentQueuePort`)
// ===========================================================================

/// Consistency contract marker trait for At-Least-Once Idempotent Queue consumers.
pub trait IdempotentQueuePort {
    /// Deliver message `(op_id, delta)`. Returns `true` if applied, `false` if deduplicated.
    fn deliver_once(&mut self, op_id: &str, delta: i64) -> bool;
    fn total_applied(&self) -> i64;
}

/// Adversarial raw At-Least-Once Queue stub: applies redelivered `op_id` twice!
pub struct AdversarialAtLeastOnceQueueStub {
    total: i64,
}

impl AdversarialAtLeastOnceQueueStub {
    pub fn new() -> Self {
        Self { total: 0 }
    }
}

impl Default for AdversarialAtLeastOnceQueueStub {
    fn default() -> Self {
        Self::new()
    }
}

impl IdempotentQueuePort for AdversarialAtLeastOnceQueueStub {
    fn deliver_once(&mut self, _op_id: &str, delta: i64) -> bool {
        self.total += delta;
        true
    }
    fn total_applied(&self) -> i64 {
        self.total
    }
}

/// Reference Idempotent Queue stub: deduplicates redeliveries by `op_id`.
pub struct IdempotentDedupQueueStub {
    seen: BTreeSet<String>,
    total: i64,
}

impl IdempotentDedupQueueStub {
    pub fn new() -> Self {
        Self {
            seen: BTreeSet::new(),
            total: 0,
        }
    }
}

impl Default for IdempotentDedupQueueStub {
    fn default() -> Self {
        Self::new()
    }
}

impl IdempotentQueuePort for IdempotentDedupQueueStub {
    fn deliver_once(&mut self, op_id: &str, delta: i64) -> bool {
        if self.seen.insert(op_id.to_string()) {
            self.total += delta;
            true
        } else {
            false
        }
    }
    fn total_applied(&self) -> i64 {
        self.total
    }
}

pub struct GuardedQueuePort<P> {
    pub inner: P,
    pub deliveries: usize,
    pub dedup_skips: usize,
}

impl<P> GuardedQueuePort<P> {
    pub fn new(inner: P) -> Self {
        Self {
            inner,
            deliveries: 0,
            dedup_skips: 0,
        }
    }
}

impl<P: IdempotentQueuePort> IdempotentQueuePort for GuardedQueuePort<P> {
    fn deliver_once(&mut self, op_id: &str, delta: i64) -> bool {
        self.deliveries += 1;
        let applied = self.inner.deliver_once(op_id, delta);
        if !applied {
            self.dedup_skips += 1;
        }
        applied
    }
    fn total_applied(&self) -> i64 {
        self.inner.total_applied()
    }
}

pub fn verify_queue_port_conformance<P: IdempotentQueuePort>(port: &mut P) -> Result<(), String> {
    let before = port.total_applied();
    let _first = port.deliver_once("op-order-42", 10);
    let _dup = port.deliver_once("op-order-42", 10);
    let after = port.total_applied();
    if after != before + 10 {
        return Err(format!(
            "CONFORMANCE_FAIL_QUEUE_DOUBLE_APPLY: redelivered op-order-42 left total={after} (expected {})",
            before + 10
        ));
    }
    Ok(())
}

// ===========================================================================
// 4. Lease Port (`FencedLeasePort`)
// ===========================================================================

/// Consistency contract marker trait for monotonic fencing-token Lease ports (Kleppmann / etcd).
pub trait FencedLeasePort {
    fn acquire_lease(&mut self, holder: &str) -> u64;
    fn fenced_write(&mut self, token: u64, key: &str, val: i64) -> Result<(), &'static str>;
    fn read_value(&self, key: &str) -> Option<i64>;
}

/// Adversarial unfenced Lease stub: accepts stale zombie writes from superseded token!
pub struct AdversarialUnfencedLeaseStub {
    token: u64,
    store: BTreeMap<String, i64>,
}

impl AdversarialUnfencedLeaseStub {
    pub fn new() -> Self {
        Self {
            token: 0,
            store: BTreeMap::new(),
        }
    }
}

impl Default for AdversarialUnfencedLeaseStub {
    fn default() -> Self {
        Self::new()
    }
}

impl FencedLeasePort for AdversarialUnfencedLeaseStub {
    fn acquire_lease(&mut self, _holder: &str) -> u64 {
        self.token += 1;
        self.token
    }
    fn fenced_write(&mut self, _token: u64, key: &str, val: i64) -> Result<(), &'static str> {
        // BUG: ignores fencing token -> GC-paused zombie overwrites new leader!
        self.store.insert(key.to_string(), val);
        Ok(())
    }
    fn read_value(&self, key: &str) -> Option<i64> {
        self.store.get(key).copied()
    }
}

/// Reference monotonic token-fenced Lease stub: rejects any write with `token < max_seen_token`.
pub struct FencedLeaseStoreStub {
    token: u64,
    highest_write_token: u64,
    store: BTreeMap<String, i64>,
}

impl FencedLeaseStoreStub {
    pub fn new() -> Self {
        Self {
            token: 0,
            highest_write_token: 0,
            store: BTreeMap::new(),
        }
    }
}

impl Default for FencedLeaseStoreStub {
    fn default() -> Self {
        Self::new()
    }
}

impl FencedLeasePort for FencedLeaseStoreStub {
    fn acquire_lease(&mut self, _holder: &str) -> u64 {
        self.token += 1;
        self.token
    }
    fn fenced_write(&mut self, token: u64, key: &str, val: i64) -> Result<(), &'static str> {
        if token < self.highest_write_token || token < self.token {
            return Err("stale_fencing_token");
        }
        self.highest_write_token = token;
        self.store.insert(key.to_string(), val);
        Ok(())
    }
    fn read_value(&self, key: &str) -> Option<i64> {
        self.store.get(key).copied()
    }
}

pub struct GuardedLeasePort<P> {
    pub inner: P,
    pub fenced_writes_ok: usize,
    pub stale_writes_rejected: usize,
}

impl<P> GuardedLeasePort<P> {
    pub fn new(inner: P) -> Self {
        Self {
            inner,
            fenced_writes_ok: 0,
            stale_writes_rejected: 0,
        }
    }
}

impl<P: FencedLeasePort> FencedLeasePort for GuardedLeasePort<P> {
    fn acquire_lease(&mut self, holder: &str) -> u64 {
        self.inner.acquire_lease(holder)
    }
    fn fenced_write(&mut self, token: u64, key: &str, val: i64) -> Result<(), &'static str> {
        match self.inner.fenced_write(token, key, val) {
            Ok(()) => {
                self.fenced_writes_ok += 1;
                Ok(())
            }
            Err(e) => {
                self.stale_writes_rejected += 1;
                Err(e)
            }
        }
    }
    fn read_value(&self, key: &str) -> Option<i64> {
        self.inner.read_value(key)
    }
}

pub fn verify_lease_port_conformance<P: FencedLeasePort>(port: &mut P) -> Result<(), String> {
    let t1 = port.acquire_lease("leader-1");
    let t2 = port.acquire_lease("leader-2");
    if t2 <= t1 {
        return Err(format!(
            "CONFORMANCE_FAIL_LEASE_NON_MONOTONIC: t2={t2} <= t1={t1}"
        ));
    }
    port.fenced_write(t2, "cfg", 200)
        .map_err(|e| format!("new leader write failed: {e}"))?;
    let zombie = port.fenced_write(t1, "cfg", 100);
    if zombie.is_ok() || port.read_value("cfg") != Some(200) {
        return Err(format!(
            "CONFORMANCE_FAIL_LEASE_ZOMBIE_WRITE: stale token {t1} overwrote token {t2} (val={:?})",
            port.read_value("cfg")
        ));
    }
    Ok(())
}

/// Master TCK verifying ALL 4 middleware families (adversarial stubs MUST FAIL, guarded reference
/// implementations MUST PASS).
pub fn verify_all_middleware_ports_conformance() -> Result<(), String> {
    let mut rc_bad = AdversarialRcStorageStub::new(&[("bal", 0), ("doc_a", 1), ("doc_b", 1)]);
    if verify_storage_port_conformance(&mut rc_bad).is_ok() {
        return Err("expected RC stub to fail storage TCK".to_string());
    }
    let mut si_bad = AdversarialSiStorageStub::new(&[("bal", 0), ("doc_a", 1), ("doc_b", 1)]);
    if verify_storage_port_conformance(&mut si_bad).is_ok() {
        return Err("expected SI stub to fail storage TCK".to_string());
    }
    let mut ser_ok = GuardedPort::new(SerializableInMemoryStore::new(&[
        ("bal", 0),
        ("doc_a", 1),
        ("doc_b", 1),
    ]));
    verify_storage_port_conformance(&mut ser_ok)?;

    let mut cache_bad = AdversarialUnfencedCacheStub::new(&[("item", 1)]);
    if verify_cache_port_conformance(&mut cache_bad).is_ok() {
        return Err("expected unfenced cache stub to fail cache TCK".to_string());
    }
    let mut cache_ok = GuardedCachePort::new(FencedLookAsideCacheStub::new(&[("item", 1)]));
    verify_cache_port_conformance(&mut cache_ok)?;

    let mut q_bad = AdversarialAtLeastOnceQueueStub::new();
    if verify_queue_port_conformance(&mut q_bad).is_ok() {
        return Err("expected raw queue stub to fail queue TCK".to_string());
    }
    let mut q_ok = GuardedQueuePort::new(IdempotentDedupQueueStub::new());
    verify_queue_port_conformance(&mut q_ok)?;

    let mut lease_bad = AdversarialUnfencedLeaseStub::new();
    if verify_lease_port_conformance(&mut lease_bad).is_ok() {
        return Err("expected unfenced lease stub to fail lease TCK".to_string());
    }
    let mut lease_ok = GuardedLeasePort::new(FencedLeaseStoreStub::new());
    verify_lease_port_conformance(&mut lease_ok)?;

    Ok(())
}
"#
}

/// Emit a zero-import TypeScript module implementing all 4 Consistency-Typed Port interfaces,
/// adversarial stubs, `Guarded*Port` monitors, and `verify*PortConformance` TCKs.
/// Runnable directly under `node --experimental-strip-types`.
pub fn emit_middleware_port_ts() -> &'static str {
    r#"// ILVM Consistency-Typed Middleware Ports (Storage, Cache, Queue, Lease),
// Adversarial Stubs, GuardedPort Monitors & Conformance TCKs.
// Zero external imports — runs directly under `node --experimental-strip-types`.

export type CommitResult = { ok: true } | { ok: false; reason: string };

// 1. Storage Port (SerializableTxPort)
export interface StubTx {
  snapshot: Map<string, [number, number]>;
  writes: Map<string, number>;
}

export interface SerializableTxPort<H = StubTx> {
  begin(): H;
  read(tx: H, key: string): number;
  write(tx: H, key: string, val: number): void;
  commit(tx: H): CommitResult;
}

export class AdversarialRcStorageStub implements SerializableTxPort<StubTx> {
  private data = new Map<string, [number, number]>();
  private ver = 0;
  constructor(init: ReadonlyArray<[string, number]>) {
    for (const [k, v] of init) this.data.set(k, [v, 0]);
  }
  begin(): StubTx {
    return { snapshot: new Map(this.data), writes: new Map() };
  }
  read(tx: StubTx, key: string): number {
    if (tx.writes.has(key)) return tx.writes.get(key)!;
    return tx.snapshot.get(key)?.[0] ?? 0;
  }
  write(tx: StubTx, key: string, val: number): void {
    tx.writes.set(key, val);
  }
  commit(tx: StubTx): CommitResult {
    this.ver += 1;
    for (const [k, v] of tx.writes) this.data.set(k, [v, this.ver]);
    return { ok: true };
  }
}

export class AdversarialSiStorageStub implements SerializableTxPort<StubTx> {
  private data = new Map<string, [number, number]>();
  private ver = 0;
  constructor(init: ReadonlyArray<[string, number]>) {
    for (const [k, v] of init) this.data.set(k, [v, 0]);
  }
  begin(): StubTx {
    return { snapshot: new Map(this.data), writes: new Map() };
  }
  read(tx: StubTx, key: string): number {
    if (tx.writes.has(key)) return tx.writes.get(key)!;
    return tx.snapshot.get(key)?.[0] ?? 0;
  }
  write(tx: StubTx, key: string, val: number): void {
    tx.writes.set(key, val);
  }
  commit(tx: StubTx): CommitResult {
    for (const k of tx.writes.keys()) {
      const sv = tx.snapshot.get(k)?.[1] ?? 0;
      const cv = this.data.get(k)?.[1] ?? 0;
      if (cv !== sv) return { ok: false, reason: "fcw_conflict" };
    }
    this.ver += 1;
    for (const [k, v] of tx.writes) this.data.set(k, [v, this.ver]);
    return { ok: true };
  }
}

export class SerializableInMemoryStore implements SerializableTxPort<StubTx> {
  private data = new Map<string, [number, number]>();
  private ver = 0;
  constructor(init: ReadonlyArray<[string, number]>) {
    for (const [k, v] of init) this.data.set(k, [v, 0]);
  }
  begin(): StubTx {
    return { snapshot: new Map(this.data), writes: new Map() };
  }
  read(tx: StubTx, key: string): number {
    if (tx.writes.has(key)) return tx.writes.get(key)!;
    return tx.snapshot.get(key)?.[0] ?? 0;
  }
  write(tx: StubTx, key: string, val: number): void {
    tx.writes.set(key, val);
  }
  commit(tx: StubTx): CommitResult {
    for (const [k, [, cv]] of this.data) {
      const sv = tx.snapshot.get(k)?.[1] ?? 0;
      if (cv !== sv) return { ok: false, reason: "ssi_conflict" };
    }
    for (const [k, [, sv]] of tx.snapshot) {
      const cv = this.data.get(k)?.[1] ?? 0;
      if (cv !== sv) return { ok: false, reason: "ssi_conflict" };
    }
    this.ver += 1;
    for (const [k, v] of tx.writes) this.data.set(k, [v, this.ver]);
    return { ok: true };
  }
}

export class GuardedPort<H, P extends SerializableTxPort<H>> implements SerializableTxPort<H> {
  public commits = 0;
  public aborts = 0;
  public writes = 0;
  public readonly inner: P;
  constructor(inner: P) {
    this.inner = inner;
  }
  begin(): H { return this.inner.begin(); }
  read(tx: H, key: string): number { return this.inner.read(tx, key); }
  write(tx: H, key: string, val: number): void {
    this.writes += 1;
    this.inner.write(tx, key, val);
  }
  commit(tx: H): CommitResult {
    const res = this.inner.commit(tx);
    if (res.ok) this.commits += 1; else this.aborts += 1;
    return res;
  }
}

export function verifyStoragePortConformance<H>(port: SerializableTxPort<H>): string | null {
  const lu1 = port.begin();
  const lu2 = port.begin();
  const v1 = port.read(lu1, "bal");
  const v2 = port.read(lu2, "bal");
  port.write(lu1, "bal", v1 + 1);
  port.write(lu2, "bal", v2 + 1);
  const r1 = port.commit(lu1);
  const r2 = port.commit(lu2);
  const chkLu = port.begin();
  const finalBal = port.read(chkLu, "bal");
  port.commit(chkLu);
  if (r1.ok && r2.ok && finalBal !== v1 + 2) {
    return `CONFORMANCE_FAIL_G_SI_LOST_UPDATE: bal=${finalBal}`;
  }
  const t1 = port.begin();
  const t2 = port.begin();
  if (port.read(t1, "doc_a") + port.read(t1, "doc_b") >= 2) port.write(t1, "doc_a", 0);
  if (port.read(t2, "doc_a") + port.read(t2, "doc_b") >= 2) port.write(t2, "doc_b", 0);
  const c1 = port.commit(t1);
  const c2 = port.commit(t2);
  const chk = port.begin();
  const fa = port.read(chk, "doc_a");
  const fb = port.read(chk, "doc_b");
  port.commit(chk);
  if (c1.ok && c2.ok && fa + fb < 1) {
    return `CONFORMANCE_FAIL_G2_ITEM_WRITE_SKEW: doc_a=${fa}, doc_b=${fb}`;
  }
  return null;
}

// 2. Cache Port (LookAsideCachePort)
export interface LookAsideCachePort {
  dbReadWithVer(key: string): [number, number];
  dbWriteAndInvalidate(key: string, val: number): number;
  cachePopulateFenced(key: string, val: number, readVer: number): void;
  cacheGet(key: string): number | undefined;
}

export class AdversarialUnfencedCacheStub implements LookAsideCachePort {
  private db = new Map<string, [number, number]>();
  private cache = new Map<string, number>();
  constructor(init: ReadonlyArray<[string, number]>) {
    for (const [k, v] of init) this.db.set(k, [v, 1]);
  }
  dbReadWithVer(key: string): [number, number] { return this.db.get(key) ?? [0, 0]; }
  dbWriteAndInvalidate(key: string, val: number): number {
    const nv = (this.db.get(key)?.[1] ?? 0) + 1;
    this.db.set(key, [val, nv]);
    this.cache.delete(key);
    return nv;
  }
  cachePopulateFenced(key: string, val: number, _readVer: number): void {
    this.cache.set(key, val);
  }
  cacheGet(key: string): number | undefined { return this.cache.get(key); }
}

export class FencedLookAsideCacheStub implements LookAsideCachePort {
  private db = new Map<string, [number, number]>();
  private cache = new Map<string, [number, number]>();
  constructor(init: ReadonlyArray<[string, number]>) {
    for (const [k, v] of init) this.db.set(k, [v, 1]);
  }
  dbReadWithVer(key: string): [number, number] { return this.db.get(key) ?? [0, 0]; }
  dbWriteAndInvalidate(key: string, val: number): number {
    const nv = (this.db.get(key)?.[1] ?? 0) + 1;
    this.db.set(key, [val, nv]);
    this.cache.delete(key);
    return nv;
  }
  cachePopulateFenced(key: string, val: number, readVer: number): void {
    const dbVer = this.db.get(key)?.[1] ?? 0;
    const cVer = this.cache.get(key)?.[1] ?? 0;
    if (readVer >= dbVer && readVer >= cVer) this.cache.set(key, [val, readVer]);
  }
  cacheGet(key: string): number | undefined { return this.cache.get(key)?.[0]; }
}

export class GuardedCachePort<P extends LookAsideCachePort> implements LookAsideCachePort {
  public fillsAttempted = 0;
  public readonly inner: P;
  constructor(inner: P) { this.inner = inner; }
  dbReadWithVer(key: string): [number, number] { return this.inner.dbReadWithVer(key); }
  dbWriteAndInvalidate(key: string, val: number): number { return this.inner.dbWriteAndInvalidate(key, val); }
  cachePopulateFenced(key: string, val: number, readVer: number): void {
    this.fillsAttempted += 1;
    this.inner.cachePopulateFenced(key, val, readVer);
  }
  cacheGet(key: string): number | undefined { return this.inner.cacheGet(key); }
}

export function verifyCachePortConformance(port: LookAsideCachePort): string | null {
  const [oldVal, oldVer] = port.dbReadWithVer("item");
  port.dbWriteAndInvalidate("item", oldVal + 100);
  port.cachePopulateFenced("item", oldVal, oldVer);
  const c = port.cacheGet("item");
  if (c !== undefined && c !== oldVal + 100) {
    return `CONFORMANCE_FAIL_CACHE_STALE_RESURRECTION: got ${c}`;
  }
  return null;
}

// 3. Queue Port (IdempotentQueuePort)
export interface IdempotentQueuePort {
  deliverOnce(opId: string, delta: number): boolean;
  totalApplied(): number;
}

export class AdversarialAtLeastOnceQueueStub implements IdempotentQueuePort {
  private total = 0;
  deliverOnce(_opId: string, delta: number): boolean { this.total += delta; return true; }
  totalApplied(): number { return this.total; }
}

export class IdempotentDedupQueueStub implements IdempotentQueuePort {
  private seen = new Set<string>();
  private total = 0;
  deliverOnce(opId: string, delta: number): boolean {
    if (this.seen.has(opId)) return false;
    this.seen.add(opId);
    this.total += delta;
    return true;
  }
  totalApplied(): number { return this.total; }
}

export class GuardedQueuePort<P extends IdempotentQueuePort> implements IdempotentQueuePort {
  public deliveries = 0;
  public dedupSkips = 0;
  public readonly inner: P;
  constructor(inner: P) { this.inner = inner; }
  deliverOnce(opId: string, delta: number): boolean {
    this.deliveries += 1;
    const ok = this.inner.deliverOnce(opId, delta);
    if (!ok) this.dedupSkips += 1;
    return ok;
  }
  totalApplied(): number { return this.inner.totalApplied(); }
}

export function verifyQueuePortConformance(port: IdempotentQueuePort): string | null {
  const before = port.totalApplied();
  port.deliverOnce("op-42", 10);
  port.deliverOnce("op-42", 10);
  if (port.totalApplied() !== before + 10) {
    return `CONFORMANCE_FAIL_QUEUE_DOUBLE_APPLY: total=${port.totalApplied()}`;
  }
  return null;
}

// 4. Lease Port (FencedLeasePort)
export interface FencedLeasePort {
  acquireLease(holder: string): number;
  fencedWrite(token: number, key: string, val: number): CommitResult;
  readValue(key: string): number | undefined;
}

export class AdversarialUnfencedLeaseStub implements FencedLeasePort {
  private token = 0;
  private store = new Map<string, number>();
  acquireLease(_holder: string): number { this.token += 1; return this.token; }
  fencedWrite(_token: number, key: string, val: number): CommitResult {
    this.store.set(key, val);
    return { ok: true };
  }
  readValue(key: string): number | undefined { return this.store.get(key); }
}

export class FencedLeaseStoreStub implements FencedLeasePort {
  private token = 0;
  private high = 0;
  private store = new Map<string, number>();
  acquireLease(_holder: string): number { this.token += 1; return this.token; }
  fencedWrite(token: number, key: string, val: number): CommitResult {
    if (token < this.high || token < this.token) return { ok: false, reason: "stale_fencing_token" };
    this.high = token;
    this.store.set(key, val);
    return { ok: true };
  }
  readValue(key: string): number | undefined { return this.store.get(key); }
}

export class GuardedLeasePort<P extends FencedLeasePort> implements FencedLeasePort {
  public okWrites = 0;
  public rejectedWrites = 0;
  public readonly inner: P;
  constructor(inner: P) { this.inner = inner; }
  acquireLease(holder: string): number { return this.inner.acquireLease(holder); }
  fencedWrite(token: number, key: string, val: number): CommitResult {
    const r = this.inner.fencedWrite(token, key, val);
    if (r.ok) this.okWrites += 1; else this.rejectedWrites += 1;
    return r;
  }
  readValue(key: string): number | undefined { return this.inner.readValue(key); }
}

export function verifyLeasePortConformance(port: FencedLeasePort): string | null {
  const t1 = port.acquireLease("l1");
  const t2 = port.acquireLease("l2");
  if (t2 <= t1) return "CONFORMANCE_FAIL_LEASE_NON_MONOTONIC";
  if (!port.fencedWrite(t2, "cfg", 200).ok) return "new leader write failed";
  const z = port.fencedWrite(t1, "cfg", 100);
  if (z.ok || port.readValue("cfg") !== 200) return "CONFORMANCE_FAIL_LEASE_ZOMBIE_WRITE";
  return null;
}

export function verifyAllMiddlewarePortsConformance(): void {
  const init: [string, number][] = [["bal", 0], ["doc_a", 1], ["doc_b", 1]];
  if (verifyStoragePortConformance(new AdversarialRcStorageStub(init)) === null) throw new Error("RC must fail");
  if (verifyStoragePortConformance(new AdversarialSiStorageStub(init)) === null) throw new Error("SI must fail");
  const serErr = verifyStoragePortConformance(new GuardedPort(new SerializableInMemoryStore(init)));
  if (serErr !== null) throw new Error(serErr);

  if (verifyCachePortConformance(new AdversarialUnfencedCacheStub([["item", 1]])) === null) throw new Error("Unfenced cache must fail");
  const cacheErr = verifyCachePortConformance(new GuardedCachePort(new FencedLookAsideCacheStub([["item", 1]])));
  if (cacheErr !== null) throw new Error(cacheErr);

  if (verifyQueuePortConformance(new AdversarialAtLeastOnceQueueStub()) === null) throw new Error("Raw queue must fail");
  const qErr = verifyQueuePortConformance(new GuardedQueuePort(new IdempotentDedupQueueStub()));
  if (qErr !== null) throw new Error(qErr);

  if (verifyLeasePortConformance(new AdversarialUnfencedLeaseStub()) === null) throw new Error("Unfenced lease must fail");
  const lErr = verifyLeasePortConformance(new GuardedLeasePort(new FencedLeaseStoreStub()));
  if (lErr !== null) throw new Error(lErr);
}
"#
}

/// Emit a zero-dependency Go package (`ilvmmw`) implementing all 4 Consistency-Typed Port
/// interfaces, adversarial stubs, `Guarded*Port` monitors, and `Verify*PortConformance` TCKs.
pub fn emit_middleware_port_go() -> &'static str {
    r#"// Package ilvmmw provides ILVM Consistency-Typed Middleware Ports (Storage, Cache, Queue, Lease),
// Adversarial Stubs, GuardedPort Monitors & Conformance TCKs (zero external dependencies).
package ilvmmw

import (
	"errors"
	"fmt"
)

type VersionedVal struct {
	Val int64
	Ver uint64
}

type StubTx struct {
	Snapshot map[string]VersionedVal
	Writes   map[string]int64
}

// 1. Storage Port (SerializableTxPort)
type SerializableTxPort interface {
	Begin() *StubTx
	Read(tx *StubTx, key string) int64
	Write(tx *StubTx, key string, val int64)
	Commit(tx *StubTx) error
}

func cloneSnap(src map[string]VersionedVal) map[string]VersionedVal {
	dst := make(map[string]VersionedVal, len(src))
	for k, v := range src {
		dst[k] = v
	}
	return dst
}

type AdversarialRcStorageStub struct {
	data map[string]VersionedVal
	ver  uint64
}

func NewAdversarialRcStorageStub(init map[string]int64) *AdversarialRcStorageStub {
	d := make(map[string]VersionedVal, len(init))
	for k, v := range init {
		d[k] = VersionedVal{Val: v, Ver: 0}
	}
	return &AdversarialRcStorageStub{data: d}
}
func (s *AdversarialRcStorageStub) Begin() *StubTx {
	return &StubTx{Snapshot: cloneSnap(s.data), Writes: map[string]int64{}}
}
func (s *AdversarialRcStorageStub) Read(tx *StubTx, key string) int64 {
	if v, ok := tx.Writes[key]; ok {
		return v
	}
	return tx.Snapshot[key].Val
}
func (s *AdversarialRcStorageStub) Write(tx *StubTx, key string, val int64) { tx.Writes[key] = val }
func (s *AdversarialRcStorageStub) Commit(tx *StubTx) error {
	s.ver++
	for k, v := range tx.Writes {
		s.data[k] = VersionedVal{Val: v, Ver: s.ver}
	}
	return nil
}

type AdversarialSiStorageStub struct {
	data map[string]VersionedVal
	ver  uint64
}

func NewAdversarialSiStorageStub(init map[string]int64) *AdversarialSiStorageStub {
	d := make(map[string]VersionedVal, len(init))
	for k, v := range init {
		d[k] = VersionedVal{Val: v, Ver: 0}
	}
	return &AdversarialSiStorageStub{data: d}
}
func (s *AdversarialSiStorageStub) Begin() *StubTx {
	return &StubTx{Snapshot: cloneSnap(s.data), Writes: map[string]int64{}}
}
func (s *AdversarialSiStorageStub) Read(tx *StubTx, key string) int64 {
	if v, ok := tx.Writes[key]; ok {
		return v
	}
	return tx.Snapshot[key].Val
}
func (s *AdversarialSiStorageStub) Write(tx *StubTx, key string, val int64) { tx.Writes[key] = val }
func (s *AdversarialSiStorageStub) Commit(tx *StubTx) error {
	for k := range tx.Writes {
		if s.data[k].Ver != tx.Snapshot[k].Ver {
			return errors.New("fcw_conflict")
		}
	}
	s.ver++
	for k, v := range tx.Writes {
		s.data[k] = VersionedVal{Val: v, Ver: s.ver}
	}
	return nil
}

type SerializableInMemoryStore struct {
	data map[string]VersionedVal
	ver  uint64
}

func NewSerializableInMemoryStore(init map[string]int64) *SerializableInMemoryStore {
	d := make(map[string]VersionedVal, len(init))
	for k, v := range init {
		d[k] = VersionedVal{Val: v, Ver: 0}
	}
	return &SerializableInMemoryStore{data: d}
}
func (s *SerializableInMemoryStore) Begin() *StubTx {
	return &StubTx{Snapshot: cloneSnap(s.data), Writes: map[string]int64{}}
}
func (s *SerializableInMemoryStore) Read(tx *StubTx, key string) int64 {
	if v, ok := tx.Writes[key]; ok {
		return v
	}
	return tx.Snapshot[key].Val
}
func (s *SerializableInMemoryStore) Write(tx *StubTx, key string, val int64) { tx.Writes[key] = val }
func (s *SerializableInMemoryStore) Commit(tx *StubTx) error {
	for k, cur := range s.data {
		if cur.Ver != tx.Snapshot[k].Ver {
			return errors.New("ssi_conflict")
		}
	}
	for k, snap := range tx.Snapshot {
		if s.data[k].Ver != snap.Ver {
			return errors.New("ssi_conflict")
		}
	}
	s.ver++
	for k, v := range tx.Writes {
		s.data[k] = VersionedVal{Val: v, Ver: s.ver}
	}
	return nil
}

type GuardedPort struct {
	Inner   SerializableTxPort
	Commits int
	Aborts  int
}

func NewGuardedPort(inner SerializableTxPort) *GuardedPort { return &GuardedPort{Inner: inner} }
func (g *GuardedPort) Begin() *StubTx                      { return g.Inner.Begin() }
func (g *GuardedPort) Read(tx *StubTx, key string) int64   { return g.Inner.Read(tx, key) }
func (g *GuardedPort) Write(tx *StubTx, key string, val int64) {
	g.Inner.Write(tx, key, val)
}
func (g *GuardedPort) Commit(tx *StubTx) error {
	err := g.Inner.Commit(tx)
	if err == nil {
		g.Commits++
	} else {
		g.Aborts++
	}
	return err
}

func VerifyStoragePortConformance(port SerializableTxPort) error {
	lu1, lu2 := port.Begin(), port.Begin()
	v1, v2 := port.Read(lu1, "bal"), port.Read(lu2, "bal")
	port.Write(lu1, "bal", v1+1)
	port.Write(lu2, "bal", v2+1)
	r1, r2 := port.Commit(lu1), port.Commit(lu2)
	chkLu := port.Begin()
	finalBal := port.Read(chkLu, "bal")
	_ = port.Commit(chkLu)
	if r1 == nil && r2 == nil && finalBal != v1+2 {
		return fmt.Errorf("CONFORMANCE_FAIL_G_SI_LOST_UPDATE: bal=%d", finalBal)
	}
	t1, t2 := port.Begin(), port.Begin()
	if port.Read(t1, "doc_a")+port.Read(t1, "doc_b") >= 2 {
		port.Write(t1, "doc_a", 0)
	}
	if port.Read(t2, "doc_a")+port.Read(t2, "doc_b") >= 2 {
		port.Write(t2, "doc_b", 0)
	}
	c1, c2 := port.Commit(t1), port.Commit(t2)
	chk := port.Begin()
	fa, fb := port.Read(chk, "doc_a"), port.Read(chk, "doc_b")
	_ = port.Commit(chk)
	if c1 == nil && c2 == nil && fa+fb < 1 {
		return fmt.Errorf("CONFORMANCE_FAIL_G2_ITEM_WRITE_SKEW: doc_a=%d doc_b=%d", fa, fb)
	}
	return nil
}

// 2. Cache Port (LookAsideCachePort)
type LookAsideCachePort interface {
	DbReadWithVer(key string) (int64, uint64)
	DbWriteAndInvalidate(key string, val int64) uint64
	CachePopulateFenced(key string, val int64, readVer uint64)
	CacheGet(key string) (int64, bool)
}

type AdversarialUnfencedCacheStub struct {
	db    map[string]VersionedVal
	cache map[string]int64
}

func NewAdversarialUnfencedCacheStub(init map[string]int64) *AdversarialUnfencedCacheStub {
	d := make(map[string]VersionedVal, len(init))
	for k, v := range init {
		d[k] = VersionedVal{Val: v, Ver: 1}
	}
	return &AdversarialUnfencedCacheStub{db: d, cache: map[string]int64{}}
}
func (c *AdversarialUnfencedCacheStub) DbReadWithVer(k string) (int64, uint64) {
	v := c.db[k]
	return v.Val, v.Ver
}
func (c *AdversarialUnfencedCacheStub) DbWriteAndInvalidate(k string, val int64) uint64 {
	nv := c.db[k].Ver + 1
	c.db[k] = VersionedVal{Val: val, Ver: nv}
	delete(c.cache, k)
	return nv
}
func (c *AdversarialUnfencedCacheStub) CachePopulateFenced(k string, val int64, _ uint64) {
	c.cache[k] = val
}
func (c *AdversarialUnfencedCacheStub) CacheGet(k string) (int64, bool) {
	v, ok := c.cache[k]
	return v, ok
}

type FencedLookAsideCacheStub struct {
	db    map[string]VersionedVal
	cache map[string]VersionedVal
}

func NewFencedLookAsideCacheStub(init map[string]int64) *FencedLookAsideCacheStub {
	d := make(map[string]VersionedVal, len(init))
	for k, v := range init {
		d[k] = VersionedVal{Val: v, Ver: 1}
	}
	return &FencedLookAsideCacheStub{db: d, cache: map[string]VersionedVal{}}
}
func (c *FencedLookAsideCacheStub) DbReadWithVer(k string) (int64, uint64) {
	v := c.db[k]
	return v.Val, v.Ver
}
func (c *FencedLookAsideCacheStub) DbWriteAndInvalidate(k string, val int64) uint64 {
	nv := c.db[k].Ver + 1
	c.db[k] = VersionedVal{Val: val, Ver: nv}
	delete(c.cache, k)
	return nv
}
func (c *FencedLookAsideCacheStub) CachePopulateFenced(k string, val int64, readVer uint64) {
	if readVer >= c.db[k].Ver && readVer >= c.cache[k].Ver {
		c.cache[k] = VersionedVal{Val: val, Ver: readVer}
	}
}
func (c *FencedLookAsideCacheStub) CacheGet(k string) (int64, bool) {
	v, ok := c.cache[k]
	return v.Val, ok
}

func VerifyCachePortConformance(port LookAsideCachePort) error {
	oldVal, oldVer := port.DbReadWithVer("item")
	port.DbWriteAndInvalidate("item", oldVal+100)
	port.CachePopulateFenced("item", oldVal, oldVer)
	if v, ok := port.CacheGet("item"); ok && v != oldVal+100 {
		return fmt.Errorf("CONFORMANCE_FAIL_CACHE_STALE_RESURRECTION: got %d", v)
	}
	return nil
}

// 3. Queue Port (IdempotentQueuePort)
type IdempotentQueuePort interface {
	DeliverOnce(opId string, delta int64) bool
	TotalApplied() int64
}

type AdversarialAtLeastOnceQueueStub struct{ total int64 }

func (q *AdversarialAtLeastOnceQueueStub) DeliverOnce(_ string, d int64) bool {
	q.total += d
	return true
}
func (q *AdversarialAtLeastOnceQueueStub) TotalApplied() int64 { return q.total }

type IdempotentDedupQueueStub struct {
	seen  map[string]bool
	total int64
}

func NewIdempotentDedupQueueStub() *IdempotentDedupQueueStub {
	return &IdempotentDedupQueueStub{seen: map[string]bool{}}
}
func (q *IdempotentDedupQueueStub) DeliverOnce(opId string, d int64) bool {
	if q.seen[opId] {
		return false
	}
	q.seen[opId] = true
	q.total += d
	return true
}
func (q *IdempotentDedupQueueStub) TotalApplied() int64 { return q.total }

func VerifyQueuePortConformance(port IdempotentQueuePort) error {
	before := port.TotalApplied()
	port.DeliverOnce("op-42", 10)
	port.DeliverOnce("op-42", 10)
	if port.TotalApplied() != before+10 {
		return fmt.Errorf("CONFORMANCE_FAIL_QUEUE_DOUBLE_APPLY: total=%d", port.TotalApplied())
	}
	return nil
}

// 4. Lease Port (FencedLeasePort)
type FencedLeasePort interface {
	AcquireLease(holder string) uint64
	FencedWrite(token uint64, key string, val int64) error
	ReadValue(key string) (int64, bool)
}

type AdversarialUnfencedLeaseStub struct {
	tok   uint64
	store map[string]int64
}

func NewAdversarialUnfencedLeaseStub() *AdversarialUnfencedLeaseStub {
	return &AdversarialUnfencedLeaseStub{store: map[string]int64{}}
}
func (l *AdversarialUnfencedLeaseStub) AcquireLease(_ string) uint64 { l.tok++; return l.tok }
func (l *AdversarialUnfencedLeaseStub) FencedWrite(_ uint64, k string, v int64) error {
	l.store[k] = v
	return nil
}
func (l *AdversarialUnfencedLeaseStub) ReadValue(k string) (int64, bool) {
	v, ok := l.store[k]
	return v, ok
}

type FencedLeaseStoreStub struct {
	tok   uint64
	high  uint64
	store map[string]int64
}

func NewFencedLeaseStoreStub() *FencedLeaseStoreStub {
	return &FencedLeaseStoreStub{store: map[string]int64{}}
}
func (l *FencedLeaseStoreStub) AcquireLease(_ string) uint64 { l.tok++; return l.tok }
func (l *FencedLeaseStoreStub) FencedWrite(tok uint64, k string, v int64) error {
	if tok < l.high || tok < l.tok {
		return errors.New("stale_fencing_token")
	}
	l.high = tok
	l.store[k] = v
	return nil
}
func (l *FencedLeaseStoreStub) ReadValue(k string) (int64, bool) {
	v, ok := l.store[k]
	return v, ok
}

func VerifyLeasePortConformance(port FencedLeasePort) error {
	t1 := port.AcquireLease("l1")
	t2 := port.AcquireLease("l2")
	if t2 <= t1 {
		return errors.New("CONFORMANCE_FAIL_LEASE_NON_MONOTONIC")
	}
	if err := port.FencedWrite(t2, "cfg", 200); err != nil {
		return err
	}
	zErr := port.FencedWrite(t1, "cfg", 100)
	v, ok := port.ReadValue("cfg")
	if zErr == nil || !ok || v != 200 {
		return errors.New("CONFORMANCE_FAIL_LEASE_ZOMBIE_WRITE")
	}
	return nil
}

func VerifyAllMiddlewarePortsConformance() error {
	init := map[string]int64{"bal": 0, "doc_a": 1, "doc_b": 1}
	if VerifyStoragePortConformance(NewAdversarialRcStorageStub(init)) == nil {
		return errors.New("expected RC stub to fail")
	}
	if VerifyStoragePortConformance(NewAdversarialSiStorageStub(init)) == nil {
		return errors.New("expected SI stub to fail")
	}
	if err := VerifyStoragePortConformance(NewGuardedPort(NewSerializableInMemoryStore(init))); err != nil {
		return err
	}
	if VerifyCachePortConformance(NewAdversarialUnfencedCacheStub(map[string]int64{"item": 1})) == nil {
		return errors.New("expected unfenced cache stub to fail")
	}
	if err := VerifyCachePortConformance(NewFencedLookAsideCacheStub(map[string]int64{"item": 1})); err != nil {
		return err
	}
	if VerifyQueuePortConformance(&AdversarialAtLeastOnceQueueStub{}) == nil {
		return errors.New("expected raw queue stub to fail")
	}
	if err := VerifyQueuePortConformance(NewIdempotentDedupQueueStub()); err != nil {
		return err
	}
	if VerifyLeasePortConformance(NewAdversarialUnfencedLeaseStub()) == nil {
		return errors.New("expected unfenced lease stub to fail")
	}
	if err := VerifyLeasePortConformance(NewFencedLeaseStoreStub()); err != nil {
		return err
	}
	return nil
}
"#
}

/// Emit a zero-dependency Java 21 single-file module (`IlvmMiddlewarePorts.java`) implementing all
/// 4 Consistency-Typed Port interfaces, adversarial stubs, `GuardedPort`, and conformance TCKs.
pub fn emit_middleware_port_java() -> &'static str {
    r#"// ILVM Consistency-Typed Middleware Ports (Storage, Cache, Queue, Lease),
// Adversarial Stubs, GuardedPort Monitors & Conformance TCKs (zero external dependencies).
import java.util.*;

public final class IlvmMiddlewarePorts {
    public record VersionedVal(long val, long ver) {}

    public static final class StubTx {
        public final Map<String, VersionedVal> snapshot;
        public final Map<String, Long> writes = new LinkedHashMap<>();
        public StubTx(Map<String, VersionedVal> snapshot) {
            this.snapshot = new LinkedHashMap<>(snapshot);
        }
    }

    // 1. Storage Port
    public interface SerializableTxPort {
        StubTx begin();
        long read(StubTx tx, String key);
        void write(StubTx tx, String key, long val);
        boolean commit(StubTx tx);
    }

    public static final class AdversarialRcStorageStub implements SerializableTxPort {
        private final Map<String, VersionedVal> data = new LinkedHashMap<>();
        private long ver = 0;
        public AdversarialRcStorageStub(Map<String, Long> init) {
            init.forEach((k, v) -> data.put(k, new VersionedVal(v, 0)));
        }
        public StubTx begin() { return new StubTx(data); }
        public long read(StubTx tx, String k) {
            if (tx.writes.containsKey(k)) return tx.writes.get(k);
            return tx.snapshot.getOrDefault(k, new VersionedVal(0, 0)).val();
        }
        public void write(StubTx tx, String k, long v) { tx.writes.put(k, v); }
        public boolean commit(StubTx tx) {
            ver++;
            tx.writes.forEach((k, v) -> data.put(k, new VersionedVal(v, ver)));
            return true;
        }
    }

    public static final class AdversarialSiStorageStub implements SerializableTxPort {
        private final Map<String, VersionedVal> data = new LinkedHashMap<>();
        private long ver = 0;
        public AdversarialSiStorageStub(Map<String, Long> init) {
            init.forEach((k, v) -> data.put(k, new VersionedVal(v, 0)));
        }
        public StubTx begin() { return new StubTx(data); }
        public long read(StubTx tx, String k) {
            if (tx.writes.containsKey(k)) return tx.writes.get(k);
            return tx.snapshot.getOrDefault(k, new VersionedVal(0, 0)).val();
        }
        public void write(StubTx tx, String k, long v) { tx.writes.put(k, v); }
        public boolean commit(StubTx tx) {
            for (String k : tx.writes.keySet()) {
                long sv = tx.snapshot.getOrDefault(k, new VersionedVal(0, 0)).ver();
                long cv = data.getOrDefault(k, new VersionedVal(0, 0)).ver();
                if (cv != sv) return false;
            }
            ver++;
            tx.writes.forEach((k, v) -> data.put(k, new VersionedVal(v, ver)));
            return true;
        }
    }

    public static final class SerializableInMemoryStore implements SerializableTxPort {
        private final Map<String, VersionedVal> data = new LinkedHashMap<>();
        private long ver = 0;
        public SerializableInMemoryStore(Map<String, Long> init) {
            init.forEach((k, v) -> data.put(k, new VersionedVal(v, 0)));
        }
        public StubTx begin() { return new StubTx(data); }
        public long read(StubTx tx, String k) {
            if (tx.writes.containsKey(k)) return tx.writes.get(k);
            return tx.snapshot.getOrDefault(k, new VersionedVal(0, 0)).val();
        }
        public void write(StubTx tx, String k, long v) { tx.writes.put(k, v); }
        public boolean commit(StubTx tx) {
            for (var e : data.entrySet()) {
                long sv = tx.snapshot.getOrDefault(e.getKey(), new VersionedVal(0, 0)).ver();
                if (e.getValue().ver() != sv) return false;
            }
            for (var e : tx.snapshot.entrySet()) {
                long cv = data.getOrDefault(e.getKey(), new VersionedVal(0, 0)).ver();
                if (cv != e.getValue().ver()) return false;
            }
            ver++;
            tx.writes.forEach((k, v) -> data.put(k, new VersionedVal(v, ver)));
            return true;
        }
    }

    public static final class GuardedPort implements SerializableTxPort {
        public final SerializableTxPort inner;
        public int commits = 0;
        public int aborts = 0;
        public GuardedPort(SerializableTxPort inner) { this.inner = inner; }
        public StubTx begin() { return inner.begin(); }
        public long read(StubTx tx, String k) { return inner.read(tx, k); }
        public void write(StubTx tx, String k, long v) { inner.write(tx, k, v); }
        public boolean commit(StubTx tx) {
            boolean ok = inner.commit(tx);
            if (ok) commits++; else aborts++;
            return ok;
        }
    }

    public static String verifyStoragePortConformance(SerializableTxPort port) {
        StubTx lu1 = port.begin(), lu2 = port.begin();
        long v1 = port.read(lu1, "bal"), v2 = port.read(lu2, "bal");
        port.write(lu1, "bal", v1 + 1);
        port.write(lu2, "bal", v2 + 1);
        boolean r1 = port.commit(lu1), r2 = port.commit(lu2);
        StubTx chkLu = port.begin();
        long finalBal = port.read(chkLu, "bal");
        port.commit(chkLu);
        if (r1 && r2 && finalBal != v1 + 2) return "CONFORMANCE_FAIL_G_SI_LOST_UPDATE";
        StubTx t1 = port.begin(), t2 = port.begin();
        if (port.read(t1, "doc_a") + port.read(t1, "doc_b") >= 2) port.write(t1, "doc_a", 0);
        if (port.read(t2, "doc_a") + port.read(t2, "doc_b") >= 2) port.write(t2, "doc_b", 0);
        boolean c1 = port.commit(t1), c2 = port.commit(t2);
        StubTx chk = port.begin();
        long fa = port.read(chk, "doc_a"), fb = port.read(chk, "doc_b");
        port.commit(chk);
        if (c1 && c2 && fa + fb < 1) return "CONFORMANCE_FAIL_G2_ITEM_WRITE_SKEW";
        return null;
    }

    // 2. Cache Port
    public interface LookAsideCachePort {
        VersionedVal dbReadWithVer(String key);
        long dbWriteAndInvalidate(String key, long val);
        void cachePopulateFenced(String key, long val, long readVer);
        Optional<Long> cacheGet(String key);
    }

    public static final class AdversarialUnfencedCacheStub implements LookAsideCachePort {
        private final Map<String, VersionedVal> db = new LinkedHashMap<>();
        private final Map<String, Long> cache = new LinkedHashMap<>();
        public AdversarialUnfencedCacheStub(Map<String, Long> init) {
            init.forEach((k, v) -> db.put(k, new VersionedVal(v, 1)));
        }
        public VersionedVal dbReadWithVer(String k) { return db.getOrDefault(k, new VersionedVal(0, 0)); }
        public long dbWriteAndInvalidate(String k, long val) {
            long nv = db.getOrDefault(k, new VersionedVal(0, 0)).ver() + 1;
            db.put(k, new VersionedVal(val, nv));
            cache.remove(k);
            return nv;
        }
        public void cachePopulateFenced(String k, long val, long rv) { cache.put(k, val); }
        public Optional<Long> cacheGet(String k) { return Optional.ofNullable(cache.get(k)); }
    }

    public static final class FencedLookAsideCacheStub implements LookAsideCachePort {
        private final Map<String, VersionedVal> db = new LinkedHashMap<>();
        private final Map<String, VersionedVal> cache = new LinkedHashMap<>();
        public FencedLookAsideCacheStub(Map<String, Long> init) {
            init.forEach((k, v) -> db.put(k, new VersionedVal(v, 1)));
        }
        public VersionedVal dbReadWithVer(String k) { return db.getOrDefault(k, new VersionedVal(0, 0)); }
        public long dbWriteAndInvalidate(String k, long val) {
            long nv = db.getOrDefault(k, new VersionedVal(0, 0)).ver() + 1;
            db.put(k, new VersionedVal(val, nv));
            cache.remove(k);
            return nv;
        }
        public void cachePopulateFenced(String k, long val, long rv) {
            long dv = db.getOrDefault(k, new VersionedVal(0, 0)).ver();
            long cv = cache.getOrDefault(k, new VersionedVal(0, 0)).ver();
            if (rv >= dv && rv >= cv) cache.put(k, new VersionedVal(val, rv));
        }
        public Optional<Long> cacheGet(String k) {
            VersionedVal v = cache.get(k);
            return v == null ? Optional.empty() : Optional.of(v.val());
        }
    }

    public static String verifyCachePortConformance(LookAsideCachePort port) {
        VersionedVal old = port.dbReadWithVer("item");
        port.dbWriteAndInvalidate("item", old.val() + 100);
        port.cachePopulateFenced("item", old.val(), old.ver());
        Optional<Long> c = port.cacheGet("item");
        if (c.isPresent() && c.get() != old.val() + 100) return "CONFORMANCE_FAIL_CACHE_STALE_RESURRECTION";
        return null;
    }

    // 3. Queue Port
    public interface IdempotentQueuePort {
        boolean deliverOnce(String opId, long delta);
        long totalApplied();
    }

    public static final class AdversarialAtLeastOnceQueueStub implements IdempotentQueuePort {
        private long total = 0;
        public boolean deliverOnce(String opId, long d) { total += d; return true; }
        public long totalApplied() { return total; }
    }

    public static final class IdempotentDedupQueueStub implements IdempotentQueuePort {
        private final Set<String> seen = new HashSet<>();
        private long total = 0;
        public boolean deliverOnce(String opId, long d) {
            if (!seen.add(opId)) return false;
            total += d;
            return true;
        }
        public long totalApplied() { return total; }
    }

    public static String verifyQueuePortConformance(IdempotentQueuePort port) {
        long before = port.totalApplied();
        port.deliverOnce("op-42", 10);
        port.deliverOnce("op-42", 10);
        return port.totalApplied() == before + 10 ? null : "CONFORMANCE_FAIL_QUEUE_DOUBLE_APPLY";
    }

    // 4. Lease Port
    public interface FencedLeasePort {
        long acquireLease(String holder);
        boolean fencedWrite(long token, String key, long val);
        Optional<Long> readValue(String key);
    }

    public static final class AdversarialUnfencedLeaseStub implements FencedLeasePort {
        private long tok = 0;
        private final Map<String, Long> store = new LinkedHashMap<>();
        public long acquireLease(String h) { return ++tok; }
        public boolean fencedWrite(long t, String k, long v) { store.put(k, v); return true; }
        public Optional<Long> readValue(String k) { return Optional.ofNullable(store.get(k)); }
    }

    public static final class FencedLeaseStoreStub implements FencedLeasePort {
        private long tok = 0, high = 0;
        private final Map<String, Long> store = new LinkedHashMap<>();
        public long acquireLease(String h) { return ++tok; }
        public boolean fencedWrite(long t, String k, long v) {
            if (t < high || t < tok) return false;
            high = t;
            store.put(k, v);
            return true;
        }
        public Optional<Long> readValue(String k) { return Optional.ofNullable(store.get(k)); }
    }

    public static String verifyLeasePortConformance(FencedLeasePort port) {
        long t1 = port.acquireLease("l1"), t2 = port.acquireLease("l2");
        if (t2 <= t1) return "CONFORMANCE_FAIL_LEASE_NON_MONOTONIC";
        if (!port.fencedWrite(t2, "cfg", 200)) return "new leader write failed";
        boolean z = port.fencedWrite(t1, "cfg", 100);
        if (z || !Optional.of(200L).equals(port.readValue("cfg"))) return "CONFORMANCE_FAIL_LEASE_ZOMBIE_WRITE";
        return null;
    }

    public static void verifyAllMiddlewarePortsConformance() {
        Map<String, Long> init = Map.of("bal", 0L, "doc_a", 1L, "doc_b", 1L);
        if (verifyStoragePortConformance(new AdversarialRcStorageStub(init)) == null) throw new AssertionError("RC must fail");
        if (verifyStoragePortConformance(new AdversarialSiStorageStub(init)) == null) throw new AssertionError("SI must fail");
        String sErr = verifyStoragePortConformance(new GuardedPort(new SerializableInMemoryStore(init)));
        if (sErr != null) throw new AssertionError(sErr);

        if (verifyCachePortConformance(new AdversarialUnfencedCacheStub(Map.of("item", 1L))) == null) throw new AssertionError("Unfenced cache must fail");
        String cErr = verifyCachePortConformance(new FencedLookAsideCacheStub(Map.of("item", 1L)));
        if (cErr != null) throw new AssertionError(cErr);

        if (verifyQueuePortConformance(new AdversarialAtLeastOnceQueueStub()) == null) throw new AssertionError("Raw queue must fail");
        String qErr = verifyQueuePortConformance(new IdempotentDedupQueueStub());
        if (qErr != null) throw new AssertionError(qErr);

        if (verifyLeasePortConformance(new AdversarialUnfencedLeaseStub()) == null) throw new AssertionError("Unfenced lease must fail");
        String lErr = verifyLeasePortConformance(new FencedLeaseStoreStub());
        if (lErr != null) throw new AssertionError(lErr);
    }

    public static void main(String[] args) {
        verifyAllMiddlewarePortsConformance();
        System.out.println("JAVA_4FAMILY_TCK_OK");
    }
}
"#
}

/// Emit opt-in thin middleware adapter wiring skeletons (`postgres`, `redis`, `kafka`, `etcd`)
/// without introducing any external dependencies into `ilvm-core`.
pub fn emit_middleware_adapter_skeleton(
    adapter: MiddlewareAdapter,
    lang: MiddlewarePortLang,
) -> String {
    match (adapter, lang) {
        (MiddlewareAdapter::Postgres, MiddlewarePortLang::Rust) => r#"//! Thin PostgreSQL SerializableTxPort Adapter Skeleton (`--adapter postgres`).
//! Wire your chosen SQL driver (e.g. `sqlx` / `tokio-postgres`) into `PostgresSqlDriver`:
//!   1. `BEGIN ISOLATION LEVEL SERIALIZABLE;`
//!   2. Execute `SELECT` / `UPDATE` within the transaction handle
//!   3. On `COMMIT` returning SQLSTATE `40001` (`serialization_failure`), return `Err("ssi_conflict")`
//!      so the ILVM retry harness / `GuardedPort<P>` retries safely.
pub trait PostgresSqlDriver {
    fn exec_begin_serializable(&mut self) -> Result<u64, &'static str>;
    fn exec_select_i64(&self, tx_id: u64, key: &str) -> i64;
    fn exec_upsert_i64(&mut self, tx_id: u64, key: &str, val: i64);
    fn exec_commit_checking_40001(&mut self, tx_id: u64) -> Result<(), &'static str>;
}
"#
        .to_string(),
        (MiddlewareAdapter::Redis, MiddlewarePortLang::Rust) => r#"//! Thin Redis LookAsideCachePort Adapter Skeleton (`--adapter redis`).
//! Enforce monotonic version fencing atomically via Redis Lua `EVAL`:
//!   `local cur = tonumber(redis.call('HGET', KEYS[1], 'ver') or '0')`
//!   `if tonumber(ARGV[2]) >= cur then redis.call('HSET', KEYS[1], 'val', ARGV[1], 'ver', ARGV[2]) end`
pub const REDIS_FENCED_POPULATE_LUA: &str =
    "local cur = tonumber(redis.call('HGET', KEYS[1], 'ver') or '0'); if tonumber(ARGV[2]) >= cur then redis.call('HSET', KEYS[1], 'val', ARGV[1], 'ver', ARGV[2]); return 1 else return 0 end";
"#
        .to_string(),
        (MiddlewareAdapter::Kafka, MiddlewarePortLang::Rust) => r#"//! Thin Kafka IdempotentQueuePort Adapter Skeleton (`--adapter kafka`).
//! Enforce at-most-once side effects under Kafka at-least-once consumer redelivery via
//! `INSERT INTO processed_ops(op_id) VALUES ($1) ON CONFLICT DO NOTHING` inside the DB tx.
pub const KAFKA_DEDUP_INBOX_SQL: &str =
    "INSERT INTO ilvm_processed_ops(op_id) VALUES ($1) ON CONFLICT (op_id) DO NOTHING";
"#
        .to_string(),
        (MiddlewareAdapter::Etcd, MiddlewarePortLang::Rust) => r#"//! Thin etcd FencedLeasePort Adapter Skeleton (`--adapter etcd`).
//! Enforce monotonic lease fencing tokens via etcd `Txn`:
//!   `Txn.If(Compare(ModRevision(key), "<=", token)).Then(OpPut(key, val))`
pub const ETCD_FENCING_CONTRACT: &str =
    "etcd Txn: Compare(Lease(lockKey), '=', leaseID) && Compare(CreateRevision, '>=', token)";
"#
        .to_string(),
        (adapter, lang) => {
            let (contract, snippet) = match adapter {
                MiddlewareAdapter::Postgres => (
                    "PostgreSQL SERIALIZABLE (`BEGIN ISOLATION LEVEL SERIALIZABLE`; map SQLSTATE 40001 -> conflict)",
                    "BEGIN ISOLATION LEVEL SERIALIZABLE; -- retry on SQLSTATE 40001",
                ),
                MiddlewareAdapter::Redis => (
                    "Redis Lua monotonic-version fenced Look-Aside Cache populate",
                    "local cur = tonumber(redis.call('HGET', KEYS[1], 'ver') or '0'); if tonumber(ARGV[2]) >= cur then redis.call('HSET', KEYS[1], 'val', ARGV[1], 'ver', ARGV[2]) end",
                ),
                MiddlewareAdapter::Kafka => (
                    "Kafka at-least-once consumer with transactional `op_id` dedup inbox",
                    "INSERT INTO ilvm_processed_ops(op_id) VALUES ($1) ON CONFLICT (op_id) DO NOTHING",
                ),
                MiddlewareAdapter::Etcd => (
                    "etcd Lease + ModRevision monotonic fencing token transaction",
                    "Txn.If(Compare(Lease(key), '=', leaseID)).Then(Put(key, val))",
                ),
            };
            match lang {
                MiddlewarePortLang::TypeScript => format!(
                    "// Thin {contract} adapter skeleton (zero external imports).\nexport const ILVM_{}_CONTRACT = {snippet:?};\n",
                    adapter.as_str().to_ascii_uppercase()
                ),
                MiddlewarePortLang::Go => format!(
                    "// Thin {contract} adapter skeleton (zero external dependencies).\npackage ilvmmw\n\nconst Ilvm{}Contract = {snippet:?}\n",
                    crate::ir::to_pascal_case(adapter.as_str())
                ),
                MiddlewarePortLang::Java => {
                    let cls = format!("{}PortAdapter", crate::ir::to_pascal_case(adapter.as_str()));
                    format!(
                        "// Thin {contract} adapter skeleton (zero external dependencies).\npublic final class {cls} {{\n    public static final String CONTRACT = {snippet:?};\n}}\n"
                    )
                }
                MiddlewarePortLang::Rust => unreachable!(),
            }
        }
    }
}
