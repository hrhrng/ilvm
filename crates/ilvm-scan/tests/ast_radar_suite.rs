use ilvm_scan::model::{FindingKind, Language, ScanOptions, Severity};
use ilvm_scan::scaffold::scaffold_ilvm_from_matrix;
use ilvm_scan::{scan_sources, scan_sources_with_options};

/// Recall Test 1 (Modeled on real `quinn-rs/quinn` PR #2857 pre-fix vs post-fix):
/// `Future::poll` returning early via `drive_transmit(cx)?` without closing connection state.
#[test]
fn test_rust_recall_quinn_2857_early_return_tear_before_and_after_fix() {
    let buggy = r#"
struct ConnectionDriver {
    conn: ConnHandle,
}

impl Future for ConnectionDriver {
    type Output = Result<(), IoError>;
    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        let mut conn = self.conn.lock();
        if let Some(err) = conn.check_err() {
            conn.terminate(err);
            return Poll::Ready(Ok(()));
        }
        let keep_going = conn.drive_transmit(cx)?;
        if keep_going { Poll::Pending } else { Poll::Ready(Ok(())) }
    }
}
"#;
    let fixed = r#"
struct ConnectionDriver {
    conn: ConnHandle,
}

impl Future for ConnectionDriver {
    type Output = Result<(), IoError>;
    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        let mut conn = self.conn.lock();
        if let Some(err) = conn.check_err() {
            conn.terminate(err);
            return Poll::Ready(Ok(()));
        }
        let keep_going = conn.drive_transmit(cx).inspect_err(|_| {
            conn.implicit_close();
        })?;
        if keep_going { Poll::Pending } else { Poll::Ready(Ok(())) }
    }
}
"#;

    let bad_rep = scan_sources([("connection.rs", buggy)]);
    assert!(
        bad_rep.findings.iter().any(|f| {
            f.kind == FindingKind::EarlyReturnStateTear
                && f.type_name == "ConnectionDriver"
                && f.method_name.as_deref() == Some("poll")
        }),
        "must catch unguarded drive_transmit()? tear: {:?}",
        bad_rep.findings
    );

    let ok_rep = scan_sources([("connection.rs", fixed)]);
    assert!(
        !ok_rep
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "post-fix inspect_err MUST clear EarlyReturnStateTear: {:?}",
        ok_rep.findings
    );
}

/// Recall Test 2 (Rust async `.await` cancel-safety + asymmetric Drop + `?` field tear + scaffold):
#[test]
fn test_rust_recall_async_await_cancel_asymmetric_cleanup_and_scaffold() {
    let rust_src = r#"
use std::collections::HashMap;

#[allow(clippy::struct_excessive_bools)]
pub struct WorkerSession {
    pub in_flight: bool,
    pub fenced: bool,
    pub proxy_handle: Option<ProxyHandle>,
    pub pending_ops: HashMap<u64, OpHandle>,
}

impl WorkerSession {
    pub async fn run_step(&mut self, id: u64) -> Result<(), Err> {
        self.in_flight = true;
        self.pending_ops.insert(id, make_op());
        let child = self.spawn_child();
        do_remote_rpc().await?;
        self.register_child(child);
        if let Some(op) = self.pending_ops.remove(&id) {
            op.finish();
        }
        self.in_flight = false;
        Ok(())
    }

    pub fn fence_and_fail(&mut self) -> Result<(), Err> {
        self.fenced = true;
        self.proxy_handle = Some(open_proxy());
        fallible_step()?;
        Ok(())
    }
}

impl Drop for WorkerSession {
    fn drop(&mut self) {
        // BUG: clears proxy_handle, but forgets pending_ops!
        let _ = self.proxy_handle.take();
    }
}
"#;
    let rep = scan_sources([("worker.rs", rust_src)]);
    assert_eq!(rep.rust_files, 1);

    let kinds: Vec<FindingKind> = rep.findings.iter().map(|f| f.kind).collect();
    assert!(
        kinds.contains(&FindingKind::ImplicitFsm),
        "must detect ImplicitFsm: {kinds:?}"
    );
    assert!(
        kinds.contains(&FindingKind::AsyncAwaitCancelUnsafe),
        "must detect AsyncAwaitCancelUnsafe across .await: {kinds:?}"
    );
    assert!(
        kinds.contains(&FindingKind::EarlyReturnStateTear),
        "must detect EarlyReturnStateTear before `?`: {kinds:?}"
    );
    assert!(
        kinds.contains(&FindingKind::AsymmetricCleanup),
        "must detect AsymmetricCleanup in Drop missing `pending_ops`: {kinds:?}"
    );

    // Verify JSON serialization works cleanly
    let json = rep.format_json();
    assert!(json.contains("\"ASYNC_AWAIT_CANCEL_UNSAFE\""));
    assert!(json.contains("\"ASYMMETRIC_CLEANUP\""));

    // Verify `--scaffold` emits a valid starter `.ilvm` spec for WorkerSession
    let matrix = rep
        .matrices
        .iter()
        .find(|m| m.type_name == "WorkerSession")
        .expect("WorkerSession matrix must exist");
    let scaffold = scaffold_ilvm_from_matrix(matrix);
    assert!(scaffold.contains("module worker_session version 1"));
    assert!(scaffold.contains("invariant INV_S1"));
    assert!(scaffold.contains("perform "));
}

/// Recall Test 3 (Modeled on real `modelcontextprotocol/typescript-sdk` PR #2547):
/// TS class with multi-flag/map/timer implicit FSM, asymmetric `close()`, unguarded `throw`,
/// and `await` cancel hazard without `try/finally`.
#[test]
fn test_ts_recall_mcp_2547_asymmetric_cleanup_throw_and_await_cancel() {
    let ts_buggy = r#"
export class StreamableTransport {
    private _started: boolean = false;
    private _initialized: boolean = false;
    private _keepAliveTimer: ReturnType<typeof setInterval> | undefined;
    private _streamMapping: Map<string, StreamEntry> = new Map();
    private _requestToStreamMapping: Map<string, string> = new Map();

    async send(reqId: string, streamId: string): Promise<void> {
        this._started = true;
        this._requestToStreamMapping.set(reqId, streamId);
        if (!this._initialized) {
            throw new Error("not initialized");
        }
        await flushStream(streamId);
        this._requestToStreamMapping.delete(reqId);
    }

    startStream(streamId: string): void {
        this._initialized = true;
        this._streamMapping.set(streamId, makeEntry());
        this._keepAliveTimer = setInterval(() => ping(), 15000);
    }

    async close(): Promise<void> {
        // BUG: clears _streamMapping & timer, forgets _requestToStreamMapping!
        this._streamMapping.clear();
        if (this._keepAliveTimer) {
            clearInterval(this._keepAliveTimer);
        }
        this._started = false;
    }
}
"#;
    let rep = scan_sources([("transport.ts", ts_buggy)]);
    assert_eq!(rep.ts_files, 1);
    assert!(rep.parse_errors.is_empty(), "parse errors: {:?}", rep.parse_errors);

    let kinds: Vec<FindingKind> = rep.findings.iter().map(|f| f.kind).collect();
    assert!(
        kinds.contains(&FindingKind::ImplicitFsm),
        "TS multi-flag class must be caught: {kinds:?}"
    );
    assert!(
        kinds.contains(&FindingKind::AsymmetricCleanup),
        "TS asymmetric close() missing _requestToStreamMapping must be caught: {kinds:?}"
    );
    assert!(
        kinds.contains(&FindingKind::EarlyReturnStateTear),
        "TS unguarded throw after Map.set must be caught: {kinds:?}"
    );
    assert!(
        kinds.contains(&FindingKind::AsyncAwaitCancelUnsafe),
        "TS await cancel hazard without try/finally must be caught: {kinds:?}"
    );
    assert!(
        rep.findings
            .iter()
            .all(|f| f.language == Language::TypeScript && f.severity == Severity::High)
    );
}

/// False-Positive Control Suite: Clean DTOs/Configs and properly guarded Rust/TS classes
/// MUST produce zero findings!
#[test]
fn test_clean_rust_and_ts_produce_zero_false_positives() {
    let clean_rust = r#"
pub struct ServerConfig {
    pub is_tls: bool,
    pub is_debug: bool,
    pub enable_metrics: bool,
}

pub struct CleanSession {
    handle: Option<ConnHandle>,
}

impl CleanSession {
    pub fn open(&mut self, h: ConnHandle) {
        self.handle = Some(h);
    }
    pub fn close(&mut self) {
        let _ = self.handle.take();
    }
}
"#;
    let clean_ts = r#"
export class ServerOptions {
    isTls: boolean = true;
    isDebug: boolean = false;
}

export class CleanClient {
    private _pending: Map<string, Req> = new Map();

    async call(id: string): Promise<void> {
        try {
            this._pending.set(id, makeReq());
            await sendWire(id);
        } finally {
            this._pending.delete(id);
        }
    }

    close(): void {
        this._pending.clear();
    }
}
"#;
    let rep = scan_sources([("clean.rs", clean_rust), ("clean.ts", clean_ts)]);
    assert!(
        rep.findings.is_empty(),
        "clean Rust & TS files MUST yield 0 false positives, got: {:?}",
        rep.findings
    );
}

/// Recall + Precision Test 4: Verify unified `ImplicitFsm` patterns
/// (`atomic_encoded` including container-wrapped bit-packed AtomicU64, `coupled_collections`,
/// `barrier_drain`), gated `OuterStatefulEnum` (only under `--core` & skipping `as_fsm_*` adapters),
/// telemetry/cache field suppression, and all FP controls!
#[test]
fn test_rust_blindspots_atomics_collections_barriers_outer_enums_and_fp_suppression() {
    let blindspots_src = r#"
const COMMIT_PENDING: u8 = 0;
const COMMIT_OK: u8 = 1;
const COMMIT_ERR: u8 = 2;

pub struct CommitWaiter {
    state: AtomicU8,
    thread: std::thread::Thread,
}

pub struct TenantRateLimiter {
    buckets: LockFreeMap<String, Arc<AtomicU64>>,
}
impl TenantRateLimiter {
    pub fn allow(&self, bucket: &AtomicU64, now_ms: u64) -> bool {
        let cur = bucket.load(Ordering::Acquire);
        let (tokens, _) = unpack_bucket(cur);
        let next = pack_bucket(tokens, now_ms);
        bucket.compare_exchange_weak(cur, next, Ordering::AcqRel, Ordering::Acquire).is_ok()
    }
}
const fn pack_bucket(tokens: u64, ms: u64) -> u64 { (tokens << 40) | ms }
const fn unpack_bucket(v: u64) -> (u64, u64) { (v >> 40, v & 0xffff) }

pub struct PoolInner {
    buckets: HashMap<String, VecDeque<Conn>>,
    draining: HashSet<String>,
}

pub struct StreamSlot {
    recv_window: AtomicU32,
    send_window: AtomicU32,
    closed: AtomicBool,
    window_notify: Notify,
}
impl StreamSlot {
    pub fn consume(&self, n: u32) {
        self.send_window.fetch_sub(n, Ordering::AcqRel);
        self.recv_window.fetch_sub(n, Ordering::AcqRel);
    }
}

pub struct EdgeProxyState {
    draining: AtomicBool,
    active_streams: AtomicU64,
    drain_notify: Notify,
}

pub enum MigrationPhase { Expand, Backfill, Contract }
pub fn validate_migration_catalog(p: MigrationPhase) -> bool {
    matches!(p, MigrationPhase::Expand | MigrationPhase::Contract)
}

// Delegated adapter enum MUST be suppressed even under `--core`!
pub enum CheckpointStatus { Ready, Failed }
impl CheckpointStatus {
    pub fn as_fsm_status(self) -> CoreStatus { CoreStatus::Ready }
    pub fn is_terminal(self) -> bool { true }
}

// --- False-positive controls (MUST NOT fire!) ---
pub struct TelemetryRuntime {
    sandboxes: HashMap<String, Entry>,
    last_telemetry: HashMap<String, Telemetry>,
    resolved_helper_bin: Option<PathBuf>,
}
impl TelemetryRuntime {
    pub fn start(&mut self, id: String) {
        self.sandboxes.insert(id.clone(), make_entry());
        self.last_telemetry.insert(id, make_tel());
        self.resolved_helper_bin = Some(PathBuf::new());
    }
    pub fn destroy(&mut self, id: &str) {
        self.sandboxes.remove(id);
    }
}

pub struct GovernedEntry {
    lifecycle: RuntimeInstancePhase,
    proxy_handle: Option<ProxyHandle>,
    pinned_cpus: Option<PinnedCpus>,
}
impl GovernedEntry {
    pub fn destroy(&mut self) {
        let _ = self.proxy_handle.take();
        let _ = self.pinned_cpus.take();
    }
}

pub struct NodeMetricsServerHandle {
    stop: Arc<AtomicBool>,
    join: Option<JoinHandle<()>>,
}
impl NodeMetricsServerHandle {
    pub fn shutdown(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        let _ = self.join.take();
    }
}

#[derive(Serialize, Deserialize)]
pub struct PersistedNode {
    pub preempting: bool,
    pub reattach_capable: bool,
}
"#;

    // Default scan (no `--core`): MUST NOT emit OuterStatefulEnum!
    let default_rep = scan_sources([("blindspots.rs", blindspots_src)]);
    assert!(
        !default_rep
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::OuterStatefulEnum),
        "default scan without --core must NOT emit OuterStatefulEnum: {:?}",
        default_rep.findings
    );

    // 1. All 5 blind-spot types MUST be caught under unified `ImplicitFsm` (at most 1 per type!)
    for (ty, expected_pattern) in [
        ("CommitWaiter", "atomic_encoded"),
        ("TenantRateLimiter", "atomic_encoded"),
        ("PoolInner", "coupled_collections"),
        ("EdgeProxyState", "barrier_drain"),
    ] {
        let hits: Vec<_> = default_rep
            .findings
            .iter()
            .filter(|f| f.kind == FindingKind::ImplicitFsm && f.type_name == ty)
            .collect();
        assert_eq!(
            hits.len(),
            1,
            "expected exactly 1 unified ImplicitFsm for `{ty}`, got: {hits:?}"
        );
        assert!(
            hits[0].patterns.iter().any(|p| p == expected_pattern),
            "`{ty}` must carry pattern `{expected_pattern}`, got: {:?}",
            hits[0].patterns
        );
    }

    // StreamSlot matches BOTH `atomic_encoded` and `barrier_drain`, yet emits ONLY ONE finding!
    let stream_hits: Vec<_> = default_rep
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::ImplicitFsm && f.type_name == "StreamSlot")
        .collect();
    assert_eq!(
        stream_hits.len(),
        1,
        "StreamSlot must deduplicate into 1 unified ImplicitFsm, got: {stream_hits:?}"
    );
    assert!(stream_hits[0].patterns.contains(&"atomic_encoded".to_string()));
    assert!(stream_hits[0].patterns.contains(&"barrier_drain".to_string()));

    // 2. All 4 FP controls (TelemetryRuntime, GovernedEntry, NodeMetricsServerHandle, PersistedNode) MUST be suppressed!
    for suppressed in [
        "TelemetryRuntime",
        "GovernedEntry",
        "NodeMetricsServerHandle",
        "PersistedNode",
    ] {
        assert!(
            !default_rep.findings.iter().any(|f| f.type_name == suppressed),
            "false positive control `{suppressed}` must NOT fire: {:?}",
            default_rep.findings
        );
    }

    // 3. `--core` audit mode MUST catch MigrationPhase and MUST skip delegated CheckpointStatus!
    let core_rep = scan_sources_with_options(
        [("blindspots.rs", blindspots_src)],
        ScanOptions {
            audit_outer_enums: true,
            ..ScanOptions::default()
        },
    );
    assert!(
        core_rep.findings.iter().any(|f| {
            f.kind == FindingKind::OuterStatefulEnum && f.type_name == "MigrationPhase"
        }),
        "--core audit must catch MigrationPhase: {:?}",
        core_rep.findings
    );
    assert!(
        !core_rep
            .findings
            .iter()
            .any(|f| f.type_name == "CheckpointStatus"),
        "delegated adapter enum CheckpointStatus (with as_fsm_status) must NOT fire: {:?}",
        core_rep.findings
    );
}

/// Alpha-Invariance Test (Anti-Wordlist Proof):
/// Renaming ALL user types, fields, and methods to opaque tokens (`T1`, `f1`, `m1`, ...)
/// MUST yield identical detection of IMPLICIT_FSM, ASYMMETRIC_CLEANUP, EARLY_RETURN_STATE_TEAR,
/// ASYNC_AWAIT_CANCEL_UNSAFE, AND identical suppression of write-only telemetry & fluent builders!
#[test]
fn test_alpha_invariance_zero_wordlist_pure_dataflow() {
    let obfuscated_rust = r#"
use std::collections::HashMap;

pub struct T1 {
    f1: bool,
    f2: Option<H>,
    f3: HashMap<u64, H>,
    f4_write_only: HashMap<u64, u32>,
}

impl T1 {
    pub fn m1(&mut self, k: u64) -> Result<(), E> {
        if self.f1 {
            return Err(E);
        }
        self.f1 = true;
        self.f3.insert(k, mk());
        self.f4_write_only.insert(k, 1);
        fallible()?;
        Ok(())
    }

    pub async fn m2(&mut self, k: u64) {
        self.f2 = Some(mk());
        self.f3.insert(k, mk());
        io_op().await;
        self.f3.remove(&k);
        let _ = self.f2.take();
    }

    // Pure whole-field contraction teardown (opaque name `m3`!)
    // Releases `f2` via `.take()` and `f1` via `= false`, forgets tracked `f3`,
    // and must NOT complain about write-only `f4_write_only`!
    pub fn m3(&mut self) {
        let _ = self.f2.take();
        self.f1 = false;
    }
}

// Fluent builder with opaque name `B1` — MUST produce 0 findings!
pub struct B1 {
    a: bool,
    b: Option<H>,
}
impl B1 {
    pub fn p1(mut self, v: bool) -> Self {
        self.a = v;
        self
    }
    pub fn p2(mut self, h: H) -> Self {
        self.b = Some(h);
        self
    }
}
"#;

    let obfuscated_ts = r#"
export class C1 {
    private x1: boolean = false;
    private x2: Map<string, Obj> = new Map();
    private x3: Map<string, Obj> = new Map();
    private x4_write_only: Map<string, number> = new Map();

    async k1(id: string): Promise<void> {
        if (this.x1) {
            return;
        }
        this.x1 = true;
        this.x2.set(id, mk());
        this.x3.set(id, mk());
        this.x4_write_only.set(id, 42);
        await remote();
        this.x3.delete(id);
        this.x1 = false;
    }

    // Opaque teardown method `k2`: whole-clears `x2`, forgets tracked `x3`, ignores write-only `x4_write_only`!
    k2(): void {
        this.x2.clear();
        this.x1 = false;
    }
}

// Opaque fluent builder `B2` — MUST produce 0 findings!
export class B2 {
    private a: boolean = false;
    private b: Obj | undefined = undefined;
    s1(v: boolean): this { this.a = v; return this; }
    s2(o: Obj): this { this.b = o; return this; }
}
"#;

    let rep = scan_sources([("obf.rs", obfuscated_rust), ("obf.ts", obfuscated_ts)]);

    // Builders B1 & B2 suppressed purely by signature/return-this
    assert!(
        !rep.findings.iter().any(|f| f.type_name == "B1" || f.type_name == "B2"),
        "opaque fluent builders B1/B2 must produce 0 findings: {:?}",
        rep.findings
    );

    // Rust T1 caught across all 4 kinds, and f4_write_only never reported as leaked!
    for expected in [
        FindingKind::ImplicitFsm,
        FindingKind::EarlyReturnStateTear,
        FindingKind::AsyncAwaitCancelUnsafe,
        FindingKind::AsymmetricCleanup,
    ] {
        assert!(
            rep.findings
                .iter()
                .any(|f| f.type_name == "T1" && f.kind == expected),
            "opaque Rust T1 must catch {expected:?}: {:?}",
            rep.findings
        );
    }
    let t1_asym = rep
        .findings
        .iter()
        .find(|f| f.type_name == "T1" && f.kind == FindingKind::AsymmetricCleanup)
        .unwrap();
    assert!(t1_asym.fields.contains(&"f3".to_string()));
    assert!(
        !t1_asym.fields.contains(&"f4_write_only".to_string()),
        "write-only field f4_write_only must be excluded purely by data-flow: {:?}",
        t1_asym.fields
    );

    // TS C1 caught across ImplicitFsm, AsyncAwaitCancelUnsafe, AsymmetricCleanup (missing x3, ignoring x4_write_only)
    for expected in [
        FindingKind::ImplicitFsm,
        FindingKind::AsyncAwaitCancelUnsafe,
        FindingKind::AsymmetricCleanup,
    ] {
        assert!(
            rep.findings
                .iter()
                .any(|f| f.type_name == "C1" && f.kind == expected),
            "opaque TS C1 must catch {expected:?}: {:?}",
            rep.findings
        );
    }
    let c1_asym = rep
        .findings
        .iter()
        .find(|f| f.type_name == "C1" && f.kind == FindingKind::AsymmetricCleanup)
        .unwrap();
    assert!(c1_asym.fields.contains(&"x3".to_string()));
    assert!(!c1_asym.fields.contains(&"x4_write_only".to_string()));
}

/// Python 3 AST + Path-Sensitive CFG + `asyncio.CancelledError` (`BaseException`) + Alpha-Invariance Test:
/// Proves Python catches `IMPLICIT_FSM`, `ASYMMETRIC_CLEANUP`, `EARLY_RETURN_STATE_TEAR`,
/// `ASYNC_AWAIT_CANCEL_UNSAFE` (including `except Exception:` which misses `CancelledError`!),
/// suppresses `finally:` safe code & opaque fluent builders, and is 100% alpha-invariant!
#[test]
fn test_python_cancelled_error_cfg_asymmetric_cleanup_and_alpha_invariance() {
    let py_src = r#"
import asyncio

class P1:
    def __init__(self):
        self.a1 = False
        self.a2 = {}
        self.a3 = {}
        self.a4_write_only = {}
        self.a5 = None

    async def f1(self, k):
        if self.a1:
            return
        self.a1 = True
        self.a2[k] = mk()
        self.a3[k] = mk()
        self.a4_write_only[k] = 1
        try:
            # BUG: Python 3.8+ asyncio.CancelledError is a BaseException, NOT caught by except Exception!
            await io_call()
        except Exception:
            self.a3.pop(k, None)
            self.a1 = False
            raise
        self.a3.pop(k, None)
        self.a1 = False

    def f2(self, k):
        self.a2[k] = mk()
        raise RuntimeError("boom")

    # Opaque sink-teardown `f3`: clears a2 & a1, forgets tracked a3, ignores write-only a4_write_only!
    def f3(self):
        self.a2.clear()
        self.a1 = False

class SafePyClient:
    def __init__(self):
        self.busy = False
        self.pending = {}

    async def run(self, k):
        try:
            self.busy = True
            self.pending[k] = mk()
            await io_call()
        finally:
            self.pending.pop(k, None)
            self.busy = False

    def close(self):
        self.pending.clear()
        self.busy = False

class OpaquePyBuilder:
    def __init__(self):
        self.x = False
        self.y = None
    def s1(self, v):
        self.x = v
        return self
    def s2(self, o):
        self.y = o
        return self
"#;

    let rep = scan_sources([("worker.py", py_src)]);
    assert_eq!(rep.py_files, 1);
    assert!(rep.parse_errors.is_empty(), "parse errors: {:?}", rep.parse_errors);

    // P1 MUST catch all 4 kinds even with opaque identifiers!
    for expected in [
        FindingKind::ImplicitFsm,
        FindingKind::AsyncAwaitCancelUnsafe,
        FindingKind::EarlyReturnStateTear,
        FindingKind::AsymmetricCleanup,
    ] {
        assert!(
            rep.findings
                .iter()
                .any(|f| f.type_name == "P1" && f.kind == expected && f.language == Language::Python),
            "Python P1 must catch {expected:?}: {:?}",
            rep.findings
        );
    }

    let p1_asym = rep
        .findings
        .iter()
        .find(|f| f.type_name == "P1" && f.kind == FindingKind::AsymmetricCleanup)
        .unwrap();
    assert!(p1_asym.fields.contains(&"a3".to_string()));
    assert!(!p1_asym.fields.contains(&"a4_write_only".to_string()));

    // SafePyClient must NOT trigger AsyncAwaitCancelUnsafe or AsymmetricCleanup
    assert!(
        !rep.findings.iter().any(|f| {
            f.type_name == "SafePyClient"
                && matches!(
                    f.kind,
                    FindingKind::AsyncAwaitCancelUnsafe
                        | FindingKind::AsymmetricCleanup
                        | FindingKind::EarlyReturnStateTear
                )
        }),
        "SafePyClient with finally: and full close() must have 0 CFG/cleanup FPs: {:?}",
        rep.findings
    );

    // OpaquePyBuilder must produce 0 findings!
    assert!(
        !rep.findings.iter().any(|f| f.type_name == "OpaquePyBuilder"),
        "OpaquePyBuilder must produce 0 findings: {:?}",
        rep.findings
    );
}

/// v0.2.4 comprehensive regression & alpha-invariance suite covering all 9 pure data-flow upgrades:
/// 1. Rust MISSING_TEARDOWN_CLEANUP (opaque names + cleared when Drop is added)
/// 2. Rust Drop ownership semantics (owned plain-data fields need no `.clear()` in Drop)
/// 3. Rust by-value `mut self` & non-escaping constructor-scoped `&mut self` + `caller_scope`
/// 4. Rust lazy-init Option cache with error-branch reset (0 tear FP)
/// 5. TS closure / async-generator local-variable FSM (`closure_flags`) + sync loop 0 FP
/// 6. TS & Python same-file subclass inheritance field merging
/// 7. Python `except Exception:` `CancelledError` bypass detector + 1-hop `except BaseException:` rollback FP fix
#[test]
fn test_v024_upgrades_and_alpha_invariance() {
    // 1–4. Rust upgrades (opaque identifiers prove zero-wordlist alpha-invariance!)
    let rust_src = r#"
use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::Mutex;

// (1a) Missing teardown cleanup: opaque names `T0`, `f0`, `fn1`, `fn2`
pub struct T0 {
    f0: Mutex<HashMap<u64, i32>>,
}
impl T0 {
    pub fn m_add(&self, k: u64) {
        let fd = fn1(k);
        self.f0.lock().unwrap().insert(k, fd);
    }
    pub fn m_rem(&self, k: u64) {
        if let Some(v) = self.f0.lock().unwrap().remove(&k) {
            fn2(v);
        }
    }
}

// (1b) Same pattern WITH `impl Drop` -> must NOT trigger MissingTeardownCleanup
pub struct T0Fixed {
    f0: Mutex<HashMap<u64, i32>>,
}
impl T0Fixed {
    pub fn m_add(&self, k: u64) {
        self.f0.lock().unwrap().insert(k, fn1(k));
    }
    pub fn m_rem(&self, k: u64) {
        if let Some(v) = self.f0.lock().unwrap().remove(&k) {
            fn2(v);
        }
    }
}
impl Drop for T0Fixed {
    fn drop(&mut self) {
        for (_, v) in self.f0.lock().unwrap().drain() {
            fn2(v);
        }
    }
}

// (2) Rust Drop ownership semantics: plain owned Option<PathBuf> & HashMap<String, String>
//     need NOT be manually cleared in Drop; only handles / Arc / effectful maps matter.
pub struct OwnedDropClean {
    active: bool,
    helper_bin: Option<PathBuf>,
    telemetry: HashMap<String, String>,
    child: Option<Child>,
}
impl OwnedDropClean {
    pub fn run(&mut self) {
        if !self.active {
            self.active = true;
            self.helper_bin = Some(PathBuf::from("/bin/true"));
            self.telemetry.insert("k".into(), "v".into());
            self.child = Some(spawn_child());
        }
    }
}
impl Drop for OwnedDropClean {
    fn drop(&mut self) {
        if let Some(mut c) = self.child.take() {
            let _ = c.kill();
        }
    }
}

// (3a) By-value `mut self` consumes self on `?` -> 0 EARLY_RETURN_STATE_TEAR
pub struct ByValueConsume {
    sni: Option<Sni>,
}
impl ByValueConsume {
    pub fn with_ver(mut self, s: Option<Sni>) -> Result<Self, Err> {
        self.sni = s;
        check_ver()?;
        Ok(self)
    }
}

// (3b) Non-escaping constructor-scoped `&mut self` helper -> 0 EARLY_RETURN_STATE_TEAR
pub struct CtorOnlyCfg {
    flag: bool,
    policy: Option<Policy>,
}
impl CtorOnlyCfg {
    pub fn from_env() -> Result<Self, Err> {
        let mut cfg = Self { flag: false, policy: None };
        cfg.apply_env()?;
        Ok(cfg)
    }
    fn apply_env(&mut self) -> Result<(), Err> {
        self.flag = true;
        self.policy = Some(load_policy()?);
        validate_other()?;
        Ok(())
    }
}

// (4) Lazy-init Option cache with explicit Err reset -> 0 EARLY_RETURN_STATE_TEAR
pub struct LazyConn {
    reader: Option<BufReader>,
}
impl LazyConn {
    pub fn get_info(&mut self) -> Result<Info, Err> {
        let reader = if let Some(r) = self.reader.as_mut() {
            r
        } else {
            let s = connect()?;
            self.reader.insert(s)
        };
        let resp = read_http(reader);
        match resp {
            Ok(r) => {
                check_http(&r)?;
                Ok(decode(&r))
            }
            Err(e) => {
                self.reader = None;
                Err(e)
            }
        }
    }
}
"#;
    let rrep = scan_sources([("v024.rs", rust_src)]);
    assert!(rrep.parse_errors.is_empty(), "{:?}", rrep.parse_errors);
    assert!(
        rrep.findings
            .iter()
            .any(|f| f.type_name == "T0" && f.kind == FindingKind::MissingTeardownCleanup),
        "must detect MissingTeardownCleanup on opaque T0: {:?}",
        rrep.findings
    );
    assert!(
        !rrep
            .findings
            .iter()
            .any(|f| f.type_name == "T0Fixed" && f.kind == FindingKind::MissingTeardownCleanup),
        "T0Fixed with Drop must NOT trigger MissingTeardownCleanup: {:?}",
        rrep.findings
    );
    assert!(
        !rrep
            .findings
            .iter()
            .any(|f| f.type_name == "OwnedDropClean" && f.kind == FindingKind::AsymmetricCleanup),
        "OwnedDropClean plain owned fields in Drop must NOT trigger AsymmetricCleanup: {:?}",
        rrep.findings
    );
    for clean_ty in ["ByValueConsume", "CtorOnlyCfg", "LazyConn"] {
        assert!(
            !rrep.findings.iter().any(|f| {
                f.type_name == clean_ty && f.kind == FindingKind::EarlyReturnStateTear
            }),
            "{clean_ty} must have 0 EarlyReturnStateTear FPs: {:?}",
            rrep.findings
        );
    }

    // 5–6. TypeScript closure/async-generator FSM + same-file inheritance + sync loop 0 FP
    let ts_src = r#"
class BaseTransport {
    protected open = false;
    protected draining = false;
}
class SubTransport extends BaseTransport {
    finish(): void {
        if (this.open && !this.draining) {
            this.draining = true;
            this.open = false;
        }
    }
}
class CallbackStream {
    doWrite(stream: any, cb: () => void): void {
        let f0 = false;
        let f1 = false;
        const finish = () => {
            if (f1) return;
            f1 = true;
            cb();
        };
        stream.on('error', () => {
            if (!f0) {
                f0 = true;
                finish();
            }
        });
    }
    syncHelper(items: number[]): boolean {
        let found = false;
        let stopped = false;
        for (const x of items) {
            if (!stopped && x > 0) {
                found = true;
                stopped = true;
            }
        }
        return found;
    }
}
class AsyncGenStream {
    async *[Symbol.asyncIterator]() {
        let g0 = false;
        let g1 = false;
        try {
            for await (const chunk of source()) {
                if (chunk === "END") {
                    g1 = true;
                    break;
                }
                yield chunk;
            }
            g0 = true;
        } finally {
            if (!g0 && !g1) {
                abortAll();
            }
        }
    }
}
class CleanSyncOnly {
    compute(items: number[]): number {
        let a = false;
        let b = false;
        for (const x of items) {
            if (!a && x > 1) a = true;
            if (!b && x > 2) b = true;
        }
        return (a && b) ? 1 : 0;
    }
}
"#;
    let trep = scan_sources([("v024.ts", ts_src)]);
    assert!(trep.parse_errors.is_empty(), "{:?}", trep.parse_errors);
    assert!(
        trep.findings
            .iter()
            .any(|f| f.type_name == "SubTransport" && f.kind == FindingKind::ImplicitFsm),
        "TS SubTransport must inherit parent fields for ImplicitFsm: {:?}",
        trep.findings
    );
    assert!(
        trep.findings.iter().any(|f| {
            f.type_name == "CallbackStream"
                && f.kind == FindingKind::ImplicitFsm
                && f.patterns.contains(&"closure_flags".to_string())
        }),
        "TS CallbackStream must detect closure_flags FSM: {:?}",
        trep.findings
    );
    assert!(
        trep.findings.iter().any(|f| {
            f.type_name == "AsyncGenStream"
                && f.kind == FindingKind::ImplicitFsm
                && f.patterns.contains(&"closure_flags".to_string())
        }),
        "TS AsyncGenStream [Symbol.asyncIterator] must detect closure_flags FSM: {:?}",
        trep.findings
    );
    assert!(
        !trep
            .findings
            .iter()
            .any(|f| f.type_name == "CleanSyncOnly"),
        "CleanSyncOnly without closures or await/yield must produce 0 FPs: {:?}",
        trep.findings
    );

    // 7. Python: `except Exception:` CancelledError bypass + 1-hop `except BaseException:` rollback + subclass inheritance
    let py_src = r#"
class BaseResp:
    def __init__(self):
        self._written = False
        self._eof = False

class SubResp(BaseResp):
    async def write_eof(self):
        if not self._written:
            self._written = True
        if not self._eof:
            self._eof = True

class CancelBypassGroup:
    async def connect(self):
        stack = make_stack()
        try:
            await stack.enter_async_context(open_transport())
            await do_handshake()
        except Exception:
            await stack.aclose()
            raise

class SafeBaseExcConnector:
    def __init__(self):
        self._acquired: set = set()

    def _release(self, x):
        self._acquired.discard(x)

    async def connect(self, x):
        self._acquired.add(x)
        try:
            proto = await create_conn()
        except BaseException:
            self._release(x)
            raise
        self._acquired.remove(x)
        return proto
"#;
    let prep = scan_sources([("v024.py", py_src)]);
    assert!(prep.parse_errors.is_empty(), "{:?}", prep.parse_errors);
    assert!(
        prep.findings
            .iter()
            .any(|f| f.type_name == "SubResp" && f.kind == FindingKind::ImplicitFsm),
        "Python SubResp must inherit parent fields for ImplicitFsm: {:?}",
        prep.findings
    );
    assert!(
        prep.findings.iter().any(|f| {
            f.type_name == "CancelBypassGroup"
                && f.kind == FindingKind::AsyncAwaitCancelUnsafe
        }),
        "Python CancelBypassGroup must trigger AsyncAwaitCancelUnsafe on except Exception: aclose(): {:?}",
        prep.findings
    );
    assert!(
        !prep.findings.iter().any(|f| {
            f.type_name == "SafeBaseExcConnector"
                && matches!(
                    f.kind,
                    FindingKind::EarlyReturnStateTear | FindingKind::AsyncAwaitCancelUnsafe
                )
        }),
        "SafeBaseExcConnector with 1-hop _release() inside except BaseException: must have 0 CFG FPs: {:?}",
        prep.findings
    );
}

#[test]
fn test_workspace_multifile_ast_index_rust_ts_python_and_alpha_invariance() {
    // 1. Rust: split-file struct + impl + Drop across same module family AND cross-module disambiguation
    let rs_state = r#"
use std::collections::HashMap;
pub struct ConnState {
    pub active: bool,
    pub draining: bool,
    pub streams: HashMap<u64, i32>,
    pub timers: HashMap<u64, i32>,
}
"#;
    let rs_ops = r#"
impl ConnState {
    pub fn open(&mut self, id: u64, fd: i32) -> Result<(), String> {
        if self.draining {
            return Err("draining".into());
        }
        self.active = true;
        self.streams.insert(id, fd);
        self.timers.insert(id, fd);
        send_frame()?;
        Ok(())
    }

    pub fn close_stream(&mut self, id: u64) {
        if let Some(fd) = self.streams.remove(&id) {
            close_raw_fd(fd);
        }
        self.timers.remove(&id);
        self.draining = true;
        self.active = false;
    }
}
"#;
    let rs_drop = r#"
impl Drop for ConnState {
    fn drop(&mut self) {
        self.timers.clear();
    }
}
"#;
    // Separate module with identically named `State` structs to prove zero cross-module bleed
    let rs_mod_a_state = r#"
pub struct State {
    pub a: bool,
    pub b: bool,
}
"#;
    let rs_mod_a_ops = r#"
impl State {
    pub fn step(&mut self) {
        if !self.a { self.a = true; }
        if !self.b { self.b = true; }
    }
}
"#;
    let rs_mod_b_state = r#"
#[derive(serde::Deserialize)]
pub struct State {
    pub a: bool,
    pub b: bool,
}
"#;
    let rs_rep = scan_sources([
        ("src/conn/state.rs", rs_state),
        ("src/conn/ops.rs", rs_ops),
        ("src/conn/drop.rs", rs_drop),
        ("src/mod_a/state.rs", rs_mod_a_state),
        ("src/mod_a/ops.rs", rs_mod_a_ops),
        ("src/mod_b/state.rs", rs_mod_b_state),
    ]);
    assert!(rs_rep.parse_errors.is_empty(), "{:?}", rs_rep.parse_errors);
    assert!(
        rs_rep.workspace_links.cross_file_impls >= 3,
        "expected >=3 cross-file impl links, got {:?}",
        rs_rep.workspace_links
    );
    assert!(
        rs_rep.findings.iter().any(|f| {
            f.file == "src/conn/state.rs"
                && f.type_name == "ConnState"
                && f.kind == FindingKind::ImplicitFsm
        }),
        "split-file ConnState must emit ImplicitFsm on state.rs: {:?}",
        rs_rep.findings
    );
    assert!(
        rs_rep.findings.iter().any(|f| {
            f.file == "src/conn/ops.rs"
                && f.type_name == "ConnState"
                && f.method_name.as_deref() == Some("open")
                && f.kind == FindingKind::EarlyReturnStateTear
        }),
        "split-file ConnState::open must emit EarlyReturnStateTear on ops.rs: {:?}",
        rs_rep.findings
    );
    assert!(
        rs_rep.findings.iter().any(|f| {
            f.type_name == "ConnState"
                && f.kind == FindingKind::AsymmetricCleanup
                && f.fields.contains(&"streams".to_string())
        }),
        "split-file Drop forgetting effectful `streams` while clearing `timers` must emit AsymmetricCleanup: {:?}",
        rs_rep.findings
    );
    assert!(
        !rs_rep
            .findings
            .iter()
            .any(|f| f.file == "src/mod_b/state.rs"),
        "ambiguous struct `State` in mod_b must NOT be contaminated by mod_a/ops.rs: {:?}",
        rs_rep.findings
    );

    // 2. Rust: cross-file `Arc<Mutex<Inner>>` wrapper-inner resolution + alpha invariance
    let rs_inner = r#"
use std::collections::HashMap;
pub struct InnerHub {
    pub busy: bool,
    pub pending: HashMap<u64, i32>,
    pub leaked: HashMap<u64, i32>,
}
"#;
    let rs_outer = r#"
use std::sync::{Arc, Mutex};
pub struct OuterClient {
    inner: Arc<Mutex<InnerHub>>,
}
impl OuterClient {
    pub async fn run(&self, id: u64, fd: i32) -> Result<(), String> {
        {
            let mut g = self.inner.lock().unwrap();
            if g.busy {
                return Err("busy".into());
            }
            g.busy = true;
            g.pending.insert(id, fd);
            g.leaked.insert(id, fd);
        }
        send_rpc().await?;
        {
            let mut g = self.inner.lock().unwrap();
            g.busy = false;
            if g.leaked.contains_key(&id) {
                g.leaked.remove(&id);
            }
        }
        Ok(())
    }

    pub fn shutdown(&self) {
        let mut g = self.inner.lock().unwrap();
        g.pending.clear();
        g.busy = false;
    }
}
"#;
    let wrap_rep = scan_sources([("src/hub/inner.rs", rs_inner), ("src/hub/client.rs", rs_outer)]);
    assert!(wrap_rep.parse_errors.is_empty(), "{:?}", wrap_rep.parse_errors);
    assert_eq!(wrap_rep.workspace_links.wrapper_inner_links, 1);
    assert!(
        wrap_rep.findings.iter().any(|f| {
            f.type_name == "OuterClient"
                && f.kind == FindingKind::EarlyReturnStateTear
                && f.fields.iter().any(|x| x == "inner.busy")
        }),
        "Arc<Mutex<Inner>> mutation before `?` must emit EarlyReturnStateTear: {:?}",
        wrap_rep.findings
    );
    assert!(
        wrap_rep.findings.iter().any(|f| {
            f.type_name == "OuterClient"
                && f.kind == FindingKind::AsyncAwaitCancelUnsafe
                && f.fields.iter().any(|x| x == "inner.busy")
        }),
        "Arc<Mutex<Inner>> mutation before `.await` + clear after `.await` must emit AsyncAwaitCancelUnsafe: {:?}",
        wrap_rep.findings
    );
    assert!(
        wrap_rep.findings.iter().any(|f| {
            f.type_name == "InnerHub"
                && f.kind == FindingKind::AsymmetricCleanup
                && f.fields.contains(&"leaked".to_string())
        }),
        "OuterClient::shutdown clearing inner.pending but forgetting inner.leaked must flag InnerHub: {:?}",
        wrap_rep.findings
    );

    // Alpha-invariance check on wrapper-inner resolution
    let rs_inner_alpha = rs_inner
        .replace("InnerHub", "Z0")
        .replace("busy", "q0")
        .replace("pending", "q1")
        .replace("leaked", "q2");
    let rs_outer_alpha = rs_outer
        .replace("InnerHub", "Z0")
        .replace("OuterClient", "Z1")
        .replace("inner", "w0")
        .replace("busy", "q0")
        .replace("pending", "q1")
        .replace("leaked", "q2")
        .replace("shutdown", "m1");
    let wrap_alpha = scan_sources([
        ("src/hub/z0.rs", rs_inner_alpha.as_str()),
        ("src/hub/z1.rs", rs_outer_alpha.as_str()),
    ]);
    let orig_kinds: Vec<FindingKind> = wrap_rep.findings.iter().map(|f| f.kind).collect();
    let alpha_kinds: Vec<FindingKind> = wrap_alpha.findings.iter().map(|f| f.kind).collect();
    assert_eq!(orig_kinds, alpha_kinds, "wrapper-inner index must be alpha-invariant");

    // 3. TypeScript: cross-file `extends` via ES import + `super.close()` teardown propagation
    let ts_base = r#"
export class BaseTransport {
    protected _open: boolean = false;
    protected _pending: Map<string, number> = new Map();

    close(): void {
        this._open = false;
        this._pending.clear();
    }
}
"#;
    let ts_sub_clean = r#"
import { BaseTransport } from './base.js';

export class CleanSubTransport extends BaseTransport {
    private _extra: Map<string, number> = new Map();

    start(id: string): void {
        if (this._open) return;
        this._open = true;
        this._pending.set(id, 1);
        this._extra.set(id, 2);
    }

    close(): void {
        super.close();
        this._extra.clear();
    }
}
"#;
    let ts_sub_leaky = r#"
import { BaseTransport } from './base.js';

export class LeakySubTransport extends BaseTransport {
    private _leaked: Map<string, number> = new Map();

    start(id: string): void {
        this._open = true;
        this._pending.set(id, 1);
        this._leaked.set(id, 2);
        if (!id) {
            throw new Error("bad id");
        }
    }

    finish(id: string): void {
        if (this._leaked.has(id)) {
            this._leaked.delete(id);
        }
    }

    close(): void {
        super.close();
    }
}
"#;
    let ts_rep = scan_sources([
        ("src/base.ts", ts_base),
        ("src/clean_sub.ts", ts_sub_clean),
        ("src/leaky_sub.ts", ts_sub_leaky),
    ]);
    assert!(ts_rep.parse_errors.is_empty(), "{:?}", ts_rep.parse_errors);
    assert_eq!(ts_rep.workspace_links.cross_file_superclasses, 2);
    assert!(
        ts_rep.workspace_links.cross_file_super_calls >= 2,
        "expected >=2 cross-file super.close() links: {:?}",
        ts_rep.workspace_links
    );
    assert!(
        !ts_rep.findings.iter().any(|f| {
            f.type_name == "CleanSubTransport" && f.kind == FindingKind::AsymmetricCleanup
        }),
        "CleanSubTransport delegating to super.close() + clearing _extra must NOT trigger AsymmetricCleanup: {:?}",
        ts_rep.findings
    );
    assert!(
        ts_rep.findings.iter().any(|f| {
            f.type_name == "LeakySubTransport"
                && f.kind == FindingKind::AsymmetricCleanup
                && f.fields == vec!["_leaked".to_string()]
        }),
        "LeakySubTransport calling super.close() must flag ONLY `_leaked` (not `_pending`): {:?}",
        ts_rep.findings
    );
    assert!(
        ts_rep.findings.iter().any(|f| {
            f.type_name == "LeakySubTransport"
                && f.kind == FindingKind::EarlyReturnStateTear
                && f.fields.contains(&"_open".to_string())
        }),
        "LeakySubTransport mutating inherited `_open` before unguarded throw must emit EarlyReturnStateTear: {:?}",
        ts_rep.findings
    );

    // 4. Python: cross-file `from .base import BaseProto` + `super().reset()` rollback & teardown
    let py_base = r#"
class BaseProto:
    def __init__(self):
        self._active = False
        self._pending: dict = {}

    def _reset(self):
        self._active = False
        self._pending.clear()
"#;
    let py_sub_clean = r#"
from .base import BaseProto

class CleanSubProto(BaseProto):
    def __init__(self):
        super().__init__()
        self._extra: dict = {}

    async def start(self, k):
        self._active = True
        self._pending[k] = 1
        self._extra[k] = 2
        try:
            await connect_remote()
        except BaseException:
            super()._reset()
            self._extra.clear()
            raise

    def finish(self, k):
        if k in self._orphan:
            self._orphan.pop(k, None)

    def close(self):
        super()._reset()
        self._extra.clear()
"#;
    let py_sub_leaky = r#"
from .base import BaseProto

class LeakySubProto(BaseProto):
    def __init__(self):
        super().__init__()
        self._orphan: dict = {}

    def start(self, k):
        if not self._active:
            self._active = True
        self._pending[k] = 1
        self._orphan[k] = 2
        if not k:
            raise ValueError("empty")

    def finish(self, k):
        if k in self._orphan:
            self._orphan.pop(k, None)

    def close(self):
        super()._reset()
"#;
    let py_rep = scan_sources([
        ("pkg/base.py", py_base),
        ("pkg/clean_sub.py", py_sub_clean),
        ("pkg/leaky_sub.py", py_sub_leaky),
    ]);
    assert!(py_rep.parse_errors.is_empty(), "{:?}", py_rep.parse_errors);
    assert_eq!(py_rep.workspace_links.cross_file_superclasses, 2);
    assert!(
        py_rep.workspace_links.cross_file_super_calls >= 2,
        "expected >=2 cross-file Python super()._reset() links: {:?}",
        py_rep.workspace_links
    );
    assert!(
        !py_rep.findings.iter().any(|f| {
            f.type_name == "CleanSubProto"
                && matches!(
                    f.kind,
                    FindingKind::AsymmetricCleanup | FindingKind::EarlyReturnStateTear
                )
        }),
        "CleanSubProto with cross-file super()._reset() in close & except BaseException must have 0 cleanup/tear FPs: {:?}",
        py_rep.findings
    );
    assert!(
        py_rep.findings.iter().any(|f| {
            f.type_name == "LeakySubProto"
                && f.kind == FindingKind::AsymmetricCleanup
                && f.fields == vec!["_orphan".to_string()]
        }),
        "LeakySubProto calling super()._reset() must flag ONLY `_orphan`: {:?}",
        py_rep.findings
    );
    assert!(
        py_rep.findings.iter().any(|f| {
            f.type_name == "LeakySubProto"
                && f.kind == FindingKind::EarlyReturnStateTear
                && f.fields.contains(&"_active".to_string())
        }),
        "LeakySubProto mutating inherited `_active` before unguarded raise must emit EarlyReturnStateTear: {:?}",
        py_rep.findings
    );
}

#[test]
fn test_v025_mabox_and_oma_upgrades_and_alpha_invariance() {
    // 1. Rust Sibling Match Arm Cleanup Asymmetry (pre-fix -> caught, post-fix -> cleared, alpha-renamed -> caught)
    let rs_sibling_bug = r#"
        fn dispatch_frame(frame: Frame, streams: &Map<u32, Slot>) {
            match frame.kind {
                FRAME_DATA => {
                    if let Some(slot) = streams.pin().get(&frame.id).cloned() {
                        if slot.take_credit(frame.len) {
                            let _ = slot.inbound_tx.send(InboundEvent::Data(frame.payload));
                        } else {
                            let _ = streams.pin().remove(&frame.id);
                            let _ = slot.inbound_tx.send(InboundEvent::Rst);
                        }
                    }
                }
                FRAME_RST => {
                    if let Some(slot) = streams.pin().remove(&frame.id).cloned() {
                        slot.mark_closed();
                        let _ = slot.inbound_tx.send(InboundEvent::Rst);
                    }
                }
                _ => {}
            }
        }
    "#;
    let rs_sibling_fixed = r#"
        fn dispatch_frame(frame: Frame, streams: &Map<u32, Slot>) {
            match frame.kind {
                FRAME_DATA => {
                    if let Some(slot) = streams.pin().get(&frame.id).cloned() {
                        if slot.take_credit(frame.len) {
                            let _ = slot.inbound_tx.send(InboundEvent::Data(frame.payload));
                        } else {
                            let _ = streams.pin().remove(&frame.id);
                            slot.mark_closed();
                            let _ = slot.inbound_tx.send(InboundEvent::Rst);
                        }
                    }
                }
                FRAME_RST => {
                    if let Some(slot) = streams.pin().remove(&frame.id).cloned() {
                        slot.mark_closed();
                        let _ = slot.inbound_tx.send(InboundEvent::Rst);
                    }
                }
                _ => {}
            }
        }
    "#;
    let rs_sibling_alpha = r#"
        fn fn_a(pkt: Pkt, q9: &Map<u32, Boxed>) {
            match pkt.tag {
                K1 => {
                    if let Some(x7) = q9.pin().get(&pkt.k).cloned() {
                        if x7.step(pkt.n) {
                            let _ = x7.ch3.send(Ev::V1(pkt.body));
                        } else {
                            let _ = q9.pin().remove(&pkt.k);
                            let _ = x7.ch3.send(Ev::V2);
                        }
                    }
                }
                K2 => {
                    if let Some(y4) = q9.pin().remove(&pkt.k).cloned() {
                        y4.op4();
                        let _ = y4.ch3.send(Ev::V2);
                    }
                }
                _ => {}
            }
        }
    "#;

    let rep_sb = scan_sources([("src/tunnel.rs", rs_sibling_bug)]);
    assert!(
        rep_sb.findings.iter().any(|f| {
            f.kind == FindingKind::AsymmetricCleanup
                && f.patterns.contains(&"sibling_arm_asymmetry".to_string())
                && f.fields == vec!["mark_closed".to_string()]
        }),
        "must detect missing slot.mark_closed() in sibling arm: {:?}",
        rep_sb.findings
    );
    let rep_sf = scan_sources([("src/tunnel.rs", rs_sibling_fixed)]);
    assert!(
        !rep_sf
            .findings
            .iter()
            .any(|f| f.patterns.contains(&"sibling_arm_asymmetry".to_string())),
        "fixed sibling arm must clear sibling_arm_asymmetry: {:?}",
        rep_sf.findings
    );
    let rep_sa = scan_sources([("src/alpha.rs", rs_sibling_alpha)]);
    assert!(
        rep_sa.findings.iter().any(|f| {
            f.kind == FindingKind::AsymmetricCleanup
                && f.patterns.contains(&"sibling_arm_asymmetry".to_string())
                && f.fields == vec!["op4".to_string()]
        }),
        "alpha-renamed sibling arm must still detect missing op4(): {:?}",
        rep_sa.findings
    );

    // 2. Rust Phase-2 Unraced Await Holding Workspace-Verified `impl Drop` Guard (+ alpha invariance)
    let rs_phase2_bug = r#"
        struct Z9 { counter: AtomicU64 }
        impl Drop for Z9 {
            fn drop(&mut self) { self.counter.fetch_sub(1, Ordering::AcqRel); }
        }
        async fn fn_splice(slot: Arc<Slot>, tx: Sender<Frame>, g0: Z9) {
            let res = tokio::select! {
                () = wait_sig(&slot) => { return; }
                r = dial_peer() => r,
            };
            let backend = match res {
                Ok(b) => b,
                Err(_) => {
                    let _ = tx.send(Frame::Err).await;
                    return;
                }
            };
            if tx.send(Frame::Ok).await.is_err() {
                return;
            }
            match backend {
                Backend::Tcp(mut s) => {
                    let _ = copy_bidi(&mut local, &mut s).await;
                }
            }
        }
    "#;
    let rs_phase2_fixed = r#"
        struct Z9 { counter: AtomicU64 }
        impl Drop for Z9 {
            fn drop(&mut self) { self.counter.fetch_sub(1, Ordering::AcqRel); }
        }
        async fn fn_splice(slot: Arc<Slot>, tx: Sender<Frame>, g0: Z9) {
            let res = tokio::select! {
                () = wait_sig(&slot) => { return; }
                r = dial_peer() => r,
            };
            let backend = match res {
                Ok(b) => b,
                Err(_) => {
                    let _ = tx.send(Frame::Err).await;
                    return;
                }
            };
            if tx.send(Frame::Ok).await.is_err() {
                return;
            }
            tokio::select! {
                () = wait_sig(&slot) => {}
                () = async {
                    match backend {
                        Backend::Tcp(mut s) => {
                            let _ = copy_bidi(&mut local, &mut s).await;
                        }
                    }
                } => {}
            }
        }
    "#;

    let rep_p2b = scan_sources([("src/splice.rs", rs_phase2_bug)]);
    assert!(
        rep_p2b.findings.iter().any(|f| {
            f.kind == FindingKind::AsyncAwaitCancelUnsafe
                && f.patterns.contains(&"phase2_unraced_await".to_string())
                && f.fields == vec!["g0".to_string()]
        }),
        "must detect Phase-2 unraced await holding workspace-verified impl Drop param `g0`: {:?}",
        rep_p2b.findings
    );
    let rep_p2f = scan_sources([("src/splice.rs", rs_phase2_fixed)]);
    assert!(
        !rep_p2f
            .findings
            .iter()
            .any(|f| f.patterns.contains(&"phase2_unraced_await".to_string())),
        "Phase-2 raced inside select! must clear phase2_unraced_await: {:?}",
        rep_p2f.findings
    );

    // 3. Rust event-queue VecDeque::pop_front -> Poll::Ready(ev) must NOT trigger MissingTeardownCleanup
    let rs_event_queue = r#"
        struct EventLoop {
            pending_events: VecDeque<SwarmEvent>,
        }
        impl EventLoop {
            fn enqueue(&mut self, ev: SwarmEvent) {
                self.pending_events.push_back(ev);
            }
            fn poll(&mut self) -> Poll<SwarmEvent> {
                if let Some(ev) = self.pending_events.pop_front() {
                    return Poll::Ready(ev);
                }
                Poll::Pending
            }
        }
    "#;
    let rep_eq = scan_sources([("src/events.rs", rs_event_queue)]);
    assert!(
        !rep_eq
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::MissingTeardownCleanup),
        "VecDeque::pop_front returning Poll::Ready(ev) must not emit MissingTeardownCleanup: {:?}",
        rep_eq.findings
    );

    // 4. TypeScript OMA precision fixes (TryStatement CFG, monotonic bool latch, .catch() chain,
    //    single-flight .finally() self-clear, private #helper 1-hop teardown)
    let ts_oma_clean = r#"
        export class CleanRouter {
            private readonly cache = new Map<string, string>();
            private destroyed = false;
            private enqueueChain: Promise<void> = Promise.resolve();
            private inflight: Promise<void> | undefined;
            private #items = new Map<string, string>();
            private #timer: ReturnType<typeof setInterval> | null = null;

            async resolve(id: string): Promise<string> {
                let row: string | null = null;
                try {
                    row = await lookup(id);
                } catch {
                    this.cache.set(id, "default");
                    return "default";
                }
                if (!row) {
                    throw new Error("missing");
                }
                this.cache.set(id, row);
                return row;
            }

            async commitTail(v: string): Promise<void> {
                try {
                    const checked = await verify(v);
                    this.#items.set("k", checked);
                } catch (err) {
                    throw err;
                }
            }

            async destroy(): Promise<void> {
                this.destroyed = true;
                try {
                    await killRemote();
                } catch (err) {
                    if (isStrict()) throw err;
                }
            }

            async dispatch(p: Promise<string>): Promise<void> {
                this.enqueueChain = p.catch(() => undefined);
                const r = await p;
                if (r === "conflict") throw new Error("conflict");
            }

            renew(): Promise<void> {
                return (this.inflight ??= (async () => {
                    await refresh();
                })().finally(() => {
                    this.inflight = undefined;
                }));
            }

            #popItem(k: string): void {
                this.#items.delete(k);
            }

            close(k: string): void {
                this.#popItem(k);
                if (this.#timer) {
                    clearInterval(this.#timer);
                    this.#timer = null;
                }
            }
        }
    "#;
    let rep_oma = scan_sources([("src/clean_router.ts", ts_oma_clean)]);
    assert!(
        !rep_oma.findings.iter().any(|f| {
            matches!(
                f.kind,
                FindingKind::EarlyReturnStateTear | FindingKind::AsymmetricCleanup
            )
        }),
        "TS OMA clean patterns (diverging catch, try-tail commit, monotonic latch, swallowed chain, single-flight .finally, private #helper) must produce 0 EarlyReturnStateTear/AsymmetricCleanup FPs: {:?}",
        rep_oma.findings
    );

    // Negative check: real tear BEFORE throwable await inside `try { this.x = 1; await rpc(); } catch (e) { throw e; }` MUST still fire!
    let ts_real_try_tear = r#"
        export class RealTryTear {
            private active = false;
            async run(): Promise<void> {
                try {
                    this.active = true;
                    await rpc();
                } catch (err) {
                    throw err;
                }
            }
            reset(): void {
                this.active = false;
            }
        }
    "#;
    let rep_real = scan_sources([("src/real_try_tear.ts", ts_real_try_tear)]);
    assert!(
        rep_real.findings.iter().any(|f| {
            f.kind == FindingKind::EarlyReturnStateTear && f.fields == vec!["active".to_string()]
        }),
        "real mutation BEFORE throwable await inside try/catch-rethrow must still fire EarlyReturnStateTear: {:?}",
        rep_real.findings
    );

    // 5. JS/TS `await p.catch(...)` non-rejecting semantics + `await this.#monitor` join +
    //    write-once `??=` memoized Promise + bool initial-`true` polarity (`private closed = true;`)
    let ts_js_semantics = r#"
        export class JsSemanticsClean {
            #known = new Set<string>();
            #monitor: Promise<void> | null = null;
            private composed: Promise<string> | null = null;
            private closed = true;
            private active = new Map<string, string>();

            begin(): void {
                this.closed = false;
            }

            async drain(): Promise<void> {
                this.closed = true;
                if (this.active.size > 0) {
                    throw new Error("unproven");
                }
            }

            composeOnce(): Promise<string> {
                return (this.composed ??= Promise.resolve("ok"));
            }

            startMonitor(): Promise<void> {
                if (this.#monitor !== null) return this.#monitor;
                this.#monitor = (async () => {
                    await tick();
                })();
                return this.#monitor;
            }

            async acquire(id: string): Promise<void> {
                this.#known.add(id);
                let ok = false;
                try {
                    ok = await startContainer(id);
                } catch (err) {
                    await removeContainer(id).catch(() => undefined);
                    this.#known.delete(id);
                    throw err;
                }
                if (!ok) {
                    await removeContainer(id).catch(() => undefined);
                    this.#known.delete(id);
                    throw new Error("failed");
                }
            }

            async close(): Promise<void> {
                this.active.clear();
                this.#known.clear();
                await this.#monitor;
            }
        }
    "#;
    let rep_js = scan_sources([("src/js_semantics.ts", ts_js_semantics)]);
    assert!(
        !rep_js.findings.iter().any(|f| {
            matches!(
                f.kind,
                FindingKind::EarlyReturnStateTear
                    | FindingKind::AsymmetricCleanup
                    | FindingKind::AsyncAwaitCancelUnsafe
            )
        }),
        "JS/TS non-rejecting await .catch(), await this.#monitor join, ??= memoized Promise, and initial-true bool polarity must produce 0 CFG/cleanup FPs: {:?}",
        rep_js.findings
    );
}

#[test]
fn test_python_trio_and_anyio_cancellation_handlers() {
    let py_src = r#"
import anyio
import trio
from anyio import get_cancelled_exc_class

class TrioSafeStream:
    def __init__(self, stream):
        self._stream = stream
        self._busy = False

    async def start(self):
        self._busy = True
        try:
            await self._stream.handshake()
        except trio.Cancelled:
            self._busy = False
            await self._stream.aclose()
            raise
        self._busy = False

class AnyioSafePortal:
    def __init__(self, event):
        self._event = event
        self._pending = False

    async def call(self):
        self._pending = True
        try:
            await self._event.wait()
        except get_cancelled_exc_class():
            self._pending = False
            raise
        self._pending = False

class AnyioQualifiedSafePortal:
    def __init__(self, event):
        self._event = event
        self._pending = False

    async def call(self):
        self._pending = True
        try:
            await self._event.wait()
        except anyio.get_cancelled_exc_class():
            self._pending = False
            raise
        self._pending = False

class StillUnsafeTlsStream:
    def __init__(self, stream):
        self._stream = stream

    async def start_tls(self):
        try:
            return await self._stream.wrap()
        except Exception:
            await self._stream.aclose()
            raise
"#;

    let rep = scan_sources([("src/cancel_idioms.py", py_src)]);
    assert!(rep.parse_errors.is_empty(), "{:?}", rep.parse_errors);
    for safe_cls in ["TrioSafeStream", "AnyioSafePortal", "AnyioQualifiedSafePortal"] {
        assert!(
            !rep.findings.iter().any(|f| {
                f.type_name == safe_cls && f.kind == FindingKind::AsyncAwaitCancelUnsafe
            }),
            "{safe_cls} handles framework cancellation and must NOT trigger AsyncAwaitCancelUnsafe: {:?}",
            rep.findings
        );
    }
    assert!(
        rep.findings.iter().any(|f| {
            f.type_name == "StillUnsafeTlsStream" && f.kind == FindingKind::AsyncAwaitCancelUnsafe
        }),
        "StillUnsafeTlsStream with `except Exception:` MUST still trigger AsyncAwaitCancelUnsafe: {:?}",
        rep.findings
    );
}
