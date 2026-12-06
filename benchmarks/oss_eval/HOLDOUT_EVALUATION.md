# Unseen Hold-Out Blind Evaluation & Overfitting Audit (`ilvm v0.2.3`)

To test whether `ilvm`'s **zero-wordlist, alpha-invariant pure data-flow + path-sensitive CFG** engine overfits to the 13 Dev repositories used in `v0.2.2`, we locked a **strictly unseen Hold-Out Blind Test Set** spanning **7 brand-new repositories across 3 languages (Rust, TypeScript, Python)**:

- **Rust**: `rustls/rustls`, `tower-rs/tower`
- **TypeScript**: `socketio/socket.io`, `openai/openai-node`
- **Python 3** *(brand-new native Rust analyzer via `rustpython-parser`)*: `modelcontextprotocol/python-sdk`, `encode/httpx`, `aio-libs/aiohttp`

## Anti-Overfitting Protocol

1. **Freeze binary before looking at Hold-Out**: `ilvm v0.2.3` (pure Sink-Teardown refinement + native Python 3 AST+CFG engine, zero identifier wordlists) was compiled (`target/release/ilvm`) and frozen before cloning any Hold-Out repository.
2. **Lock PR targets from git diffs only**: All 14 Hold-Out merged PRs in [`holdout_manifest.json`](holdout_manifest.json) had their `base_sha`, `fix_sha`, `file_path`, and `target_type` locked strictly from GitHub PR diffs prior to running `ilvm`.
3. **One-shot blind execution**: Zero rule changes, threshold tweaks, or PR filtering after seeing Hold-Out output.
4. **Runtime reproduction gate**: Every live 0-day bug claimed from the Hold-Out sweep had to be **empirically reproduced by executing a live PoC against unmodified upstream source code** (see [`ZERO_DAY_CANDIDATES.md`](ZERO_DAY_CANDIDATES.md)).

---

## 1. Dev Set (`v0.2.2` → `v0.2.3`) vs. Unseen Hold-Out Blind Set (`v0.2.3`)

### A. Historical Merged PR Recall

| Evaluation Split | Repos | PRs | `L1` Lexer | `ilvm v0.2.2` | `ilvm v0.2.3` (Frozen) | Lift over L1 |
|---|---:|---:|---:|---:|---:|---:|
| **Dev Set** ([`manifest.json`](manifest.json)) | 13 | 25 (15 Rs, 10 TS) | 3/25 (12.0%) | 20/25 (80.0%) | **19/25 (76.0%)** | **6.3×** |
| **Unseen Hold-Out Blind** ([`holdout_manifest.json`](holdout_manifest.json)) | 6 | 14 (4 Rs, 4 TS, 6 Py) | 1/14 (7.1%) | N/A *(no Py)* | **7/14 (50.0%)** | **7.0×** |
| └─ **Python Hold-Out (Zero-Shot Blind)** | 2 | 6 | 0/6 (0.0%) | N/A | **5/6 (83.3%)** | **∞** |
| └─ **Rust Hold-Out** | 2 | 4 | 1/4 (25.0%) | — | **1/4 (25.0%)** | 1.0× |
| └─ **TypeScript Hold-Out** | 2 | 4 | 0/4 (0.0%) | — | **1/4 (25.0%)** | — |

#### Honest Breakdown of the 7 Hold-Out Misses (Real Scope Boundaries, Not Wordlist Overfitting)

1. **TypeScript closure / async-generator local-variable FSMs (2 misses)**:
   - `socketio/socket.io#5540` (`Polling`): bug lived in method-local flags `let isErrored = false; let isDone = false;`, not `this.*` fields.
   - `openai/openai-node#2613` (`Stream`): bug lived in async-generator local flags `let consumed = true; let done = false; let receivedCompletionSentinel = false;`, not `this.*` fields.
2. **Python single-file class inheritance (1 miss)**:
   - `aio-libs/aiohttp#14524` (`Response(StreamResponse)`): state fields live on parent `StreamResponse`, while `Response` overrides `write_eof()`. Single-file analysis does not yet merge superclass fields into subclass bodies.
3. **Explicit-state / non-FSM PRs (4 misses)**:
   - `rustls/rustls#3440` (`Retrieved`): 1-field wrapper checking `common.lifetime != Duration::ZERO` (pure arithmetic check, not an implicit FSM).
   - `tower-rs/tower#874` (`Balance`) & `#668` (`ReadyCache`): clean single-`Option`/explicit-state structs without multi-flag boolean spaghetti (the exact architectural discipline that also yields **0 false positives across all 113 files of `tower-rs/tower`**).
   - `openai/openai-node#2745` (`OpenAI`): standalone `WeakRef` abort-listener helper in `src/internal/utils/abort.ts`.

---

### B. Full-Repo Unseen Hold-Out Sweep (7 Repos, 3 Languages, 1,341 Prod Files)

| Unseen Hold-Out Repo | Lang | Files | Parse Err | Time | Throughput | `IMPLICIT_FSM` | `ASYMMETRIC_CLEANUP` | `EARLY_RETURN_STATE_TEAR` | `ASYNC_AWAIT_CANCEL_UNSAFE` | Total |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `tower-rs/tower` | Rust | 113 | 0 | 28.2 ms | 4,000 files/s | 0 | 0 | 0 | 0 | **0** |
| `rustls/rustls` | Rust (+1 py) | 135 | 0 | 783.0 ms | 172 files/s | 4 | 0 | 2 | 0 | **6** |
| `socketio/socket.io` | TypeScript | 107 | 0 | 17.7 ms | 6,054 files/s | 10 | 3 | 0 | 0 | **13** |
| `openai/openai-node` | TypeScript (+1 py) | 537 | 0 | 61.4 ms | 8,749 files/s | 20 | 13 | 8 | 1 | **42** |
| `encode/httpx` | Python | 23 | 0 | 13.8 ms | 1,673 files/s | 2 | 0 | 2 | 0 | **4** |
| `modelcontextprotocol/python-sdk` | Python (+5 ts) | 365 | 0 | 80.0 ms | 4,563 files/s | 15 | 5 | 4 | 0 | **24** |
| `aio-libs/aiohttp` | Python | 66 | 0 | 41.5 ms | 1,589 files/s | 32 | 11 | 18 | 1 | **62** |
| **Hold-Out Total** | **3 langs** | **1,346** | **0** | **1.03 s** | **1,312 files/s** | **83** | **32** | **34** | **2** | **151** |

### C. Sink-Teardown Impact on Dev 8 Repos (`v0.2.2` → `v0.2.3`)

Adding pure Sink-Teardown (`is_sink_return` + `bulk_clears` or `>=2` field releases, plus excluding constructor clears) cut Dev `ASYMMETRIC_CLEANUP` alerts in half with zero wordlists:

- **Dev 8 Repos `ASYMMETRIC_CLEANUP`**: **26 → 13 (-50.0%)**
  - `libp2p/rust-libp2p`: `9 → 2 (-78%)`
  - `modelcontextprotocol/typescript-sdk`: `5 → 2 (-60%)`
  - `hyperium/hyper`: `1 → 0`
  - `tokio-rs/tokio`: `1 → 0`
- **Dev 8 Repos Total Alerts**: **169 → 146 (-13.6%)**, preserving 100% of reproduced Dev 0-day bugs while dropping only 1 historical Dev PR (`libp2p-6710` `PeerScore`).

---

## 2. Stratified Unseen Hold-Out Precision Audit (`IMPLICIT_FSM`)

Sampling up to 4 evenly spaced `IMPLICIT_FSM` findings per unseen repo (`n = 22`; `tower-rs/tower` had 0 findings = 0 FP):

| Repo | Sampled Struct / Class | Verdict | Evidence |
|---|---|---|---|
| `aio-libs/aiohttp` | `WebSocketDataQueue` (`_eof`, `_exception`, `_stalled_reader`, `_waiter`) | **TP** | Classic 4-field async queue/EOF/waiter FSM |
| `aio-libs/aiohttp` | `ClientWebSocketResponse` (9 active flags/handles = ~512 states) | **TP** | Coupled `_closed`, `_closing`, heartbeat & ping timers |
| `aio-libs/aiohttp` | `StreamWriter` (6 active fields = ~64 states) | **TP** | Directly hit by 3 real recent PRs (`#14492`, `#14519`, `#14552`) |
| `aio-libs/aiohttp` | `RequestHandler` (13 active fields = ~8192 states) | **TP** | HTTP/1.1 connection + keepalive + task lifecycle controller |
| `encode/httpx` | `LineDecoder` (`buffer`, `trailing_cr`) | **TP** | Stateful CRLF framing FSM |
| `encode/httpx` | `Response` (`_request`, `is_closed`, `is_stream_consumed`) | **TP** | HTTP streaming body consumption/close FSM |
| `modelcontextprotocol/python-sdk` | `IdentityAssertionOAuthProvider` (`_initialized`, `_tokens`) | **TP** | OAuth discovery & token lifecycle FSM |
| `modelcontextprotocol/python-sdk` | `ClientSession` (9 active fields + 5 coupled dicts) | **TP** | Core MCP client session multiplexer + task group |
| `modelcontextprotocol/python-sdk` | `Connection` (`initialized: anyio.Event`, `client_capabilities`) | **TP** | `barrier_drain` init handshake |
| `modelcontextprotocol/python-sdk` | `SseServerTransport` (`_read_stream_writers`, `_session_owners`) | **TP** | Coupled dual-dict session registry |
| `openai/openai-node` | `WorkloadIdentityAuth` (`cachedToken`, `refreshPromise`) | **TP** | Single-flight async token refresh FSM |
| `openai/openai-node` | `ChatCompletionStream` (5 active fields) | **TP** | Streaming delta accumulator & finish state |
| `openai/openai-node` | `ResultCollection` (`#enabled`, `#ended`, `#iterator`, `#uncollectedEvents`) | **TP** | Async iterable collection lifecycle FSM |
| `openai/openai-node` | `ResponsesWebSocketLane` (`#failure`, `#queue`, `#reading`) | **TP** | WebSocket lane concurrency/failure FSM |
| `rustls/rustls` | `bogo/src/opts.rs::Options` (9 CLI flags) | **FP** | Test-shim CLI options struct under `bogo/` |
| `rustls/rustls` | `ConnectionOutputs` (`early_exporter`, `exporter`) | **FP** | Passive key-export output container, not lifecycle controller |
| `rustls/rustls` | `SendPath` (`has_sent_close_notify`, `may_send_application_data`) | **TP** | Genuine TLS send-half lifecycle FSM |
| `rustls/rustls` | `LimitedCache` (`map: HashMap`, `oldest: VecDeque`) | **TP** | Dual-container eviction invariant |
| `socketio/socket.io` | `Socket` (`readyState`, `transport`) | **TP** | Engine.IO client socket transport FSM |
| `socketio/socket.io` | `ResponseWrapper` (`ended`, `statusWritten`) | **TP** | HTTP write lifecycle FSM |
| `socketio/socket.io` | `Adapter` (`rooms`, `sids`) | **TP** | Bidirectional `room <-> sid` coupled map invariant |
| `socketio/socket.io` | `ClusterEngine` (`_remoteTransports`, `_requests`) | **TP** | Cluster transport & RPC request lifecycle |

- **Unseen Hold-Out `IMPLICIT_FSM` Stratified Precision**: **20 / 22 (90.9%)**
  - **Python**: **10 / 10 (100.0%)**
  - **TypeScript**: **8 / 8 (100.0%)**
  - **Rust**: **2 / 4 (50.0%)**, plus **0 / 113 files** false positives on explicit-enum `tower-rs/tower`.
- **Remaining Hold-Out CFG/Cleanup FP Sources** (honestly documented for future `v0.2.4` without touching `v0.2.3`):
  1. Python `raise` inside `except BaseException:` after rollback (e.g., `ClientSession.__aenter__`, `BaseConnector.connect`) still fires `EARLY_RETURN_STATE_TEAR` because the analyzer flags `raise` inside `except` rather than checking if rollback occurred inside that handler.
  2. Rust by-value `mut self` methods (e.g., `ExpectClientHello::with_version(mut self, ...)`) consume `self` on `Err`, so mutating `self.sni` before `?` cannot leave a live torn object behind.
  3. Cross-class indirect cleanup callbacks (e.g., `BaseRunner.cleanup()` calling `site.stop()` which calls back into `self._runner._unreg_site(self)`, or `StreamableHTTPServerTransport.terminate()` waking `sse-starlette`'s task group `finally:` block).

---

## 3. Live Hold-Out Zero-Day Bugs (Strict Zero-Mock E2E Reproduced)

Out of the blind Hold-Out sweep, **3 live bugs across `modelcontextprotocol/python-sdk` (Python) and `socketio/socket.io` (TypeScript)** passed our strict **zero-mock / public-API / upstream-design-intent E2E reproduction gate** against unmodified upstream code (plus 1 coupled Dev-Set bug in `modelcontextprotocol/typescript-sdk`, 4 total). Earlier weaker/contrived PoCs (`FailingStack`, post-exit `ClientSessionGroup.__aexit__`, `redis/node-redis` internal `RedisClusterSlots`) were explicitly audited and downgraded, and 1 Hold-Out candidate (`StreamableHTTPServerTransport._sse_stream_writers`) was refuted by live ASGI testing. Full E2E scripts and transcripts are recorded in [`ZERO_DAY_CANDIDATES.md`](ZERO_DAY_CANDIDATES.md) and [`pocs/`](pocs/).
