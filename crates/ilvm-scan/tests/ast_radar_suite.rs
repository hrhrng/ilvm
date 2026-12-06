use ilvm_scan::model::{FindingKind, Language, Severity};
use ilvm_scan::scaffold::scaffold_ilvm_from_matrix;
use ilvm_scan::scan_sources;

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
        kinds.contains(&FindingKind::ImplicitMultiFlagStateMachine),
        "must detect ImplicitMultiFlagStateMachine: {kinds:?}"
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
        kinds.contains(&FindingKind::ImplicitMultiFlagStateMachine),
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
