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
        self.pending_ops.remove(&id);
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
