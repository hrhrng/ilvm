# Live Zero-Day Bugs Discovered by `ilvm` (Runtime-Reproduced Evidence Pack)

> **Empirical Reproduction Standard**: Static code inspection alone is insufficient to claim a bug. Every bug in **Section A** below has been **empirically reproduced at runtime** by executing a minimal PoC against the **unmodified upstream source code** (scripts checked in under [`pocs/`](pocs/)). Any finding that has not yet been runtime-reproduced is explicitly isolated in **Section B**, and any static candidate disproved by runtime testing is documented in **Section C**.
>
> **Disclosure Posture**: None of these have been auto-filed upstream yet; each verified bug includes exact file/line references, runtime PoC reproduction transcript, root cause, and minimal fix ready for human review.

---

## Section A — 7 Empirically Reproduced Live 0-Day Bugs

### Hold-Out Bug H1 — `modelcontextprotocol/python-sdk`: `ClientSessionGroup._establish_session()` leaks transport & TaskGroup on `asyncio.CancelledError` and tears `_session_exit_stacks` on failure

- **Corpus / Language**: Unseen Hold-Out / **Python 3**
- **Finding**: `[HIGH][EARLY_RETURN_STATE_TEAR]` (`ilvm v0.2.3`)
- **Location**: `src/mcp/client/session_group.py:312-373`
- **Root Cause**:
  1. `_establish_session()` enters `stdio_client`/`sse_client`/`streamable_http_client` and `mcp.ClientSession` (spawning an `anyio.TaskGroup`) on `session_stack`, then awaits `session.initialize()`. Its rollback handler is `except Exception:` (L368). Because Python 3.8+ `asyncio.CancelledError` inherits from `BaseException` (not `Exception`), cancelling `connect_to_server()` completely bypasses `await session_stack.aclose()`, leaking the live subprocess/HTTP transport and `ClientSession` task group.
  2. Line 362 mutates `self._session_exit_stacks[session] = session_stack` *before* `await self._exit_stack.enter_async_context(session_stack)` (L365). If L365 raises, `except Exception:` closes `session_stack` but never deletes `session` from `self._session_exit_stacks`, leaving a zombie entry permanently in the registry.
- **Runtime Reproduction** (`python3.14` against unmodified `modelcontextprotocol/python-sdk`, [`pocs/repro_mcp_py_session_group.py`](pocs/repro_mcp_py_session_group.py)):
  ```text
  [REPRO 1 - CancelledError leak] transport_entered=True, transport_closed=False
  [REPRO 2 - _establish_session state tear] _session_exit_stacks len=1 (expected 0)
  ```
- **Minimal Fix**: Change `except Exception:` to `except BaseException:` (shielding `session_stack.aclose()` under `anyio.CancelScope(shield=True)`), and register `self._session_exit_stacks[session] = session_stack` *after* `await self._exit_stack.enter_async_context(session_stack)` (or `pop(session, None)` in the `except BaseException:` block).

---

### Hold-Out Bug H2 — `modelcontextprotocol/python-sdk`: `ClientSessionGroup.__aexit__()` never clears any of its 6 internal registries

- **Corpus / Language**: Unseen Hold-Out / **Python 3**
- **Finding**: `[HIGH][ASYMMETRIC_CLEANUP]` (`ilvm v0.2.3`)
- **Location**: `src/mcp/client/session_group.py:158-174`
- **Root Cause**:
  `__aexit__()` closes `self._exit_stack` and iterates `self._session_exit_stacks.values()` to call `aclose()`, **but never clears** `self._sessions`, `self._session_exit_stacks`, `self._tools`, `self._tool_to_session`, `self._prompts`, or `self._resources`.
- **Runtime Reproduction** (`python3.14` against unmodified `modelcontextprotocol/python-sdk`, [`pocs/repro_mcp_py_session_group.py`](pocs/repro_mcp_py_session_group.py)):
  ```text
  [REPRO 3 - __aexit__ asymmetric cleanup] after exit: sessions=1, tools=['demo'], stacks=1, call_tool('demo') -> MCPError: Connection closed
  ```
- **Minimal Fix**: Clear all 6 registries (`_sessions`, `_session_exit_stacks`, `_tools`, `_tool_to_session`, `_prompts`, `_resources`) in a `finally:` block inside `__aexit__()`.

---

### Hold-Out Bug H3 — `socketio/socket.io`: `ClusterAdapterWithHeartbeat.close()` leaks `customRequests`, `nodesMap`, and live ref'd `NodeJS.Timeout` handles

- **Corpus / Language**: Unseen Hold-Out / **TypeScript**
- **Finding**: `[HIGH][ASYMMETRIC_CLEANUP]` (`ilvm v0.2.3`)
- **Location**: `packages/socket.io-adapter/lib/cluster-adapter.ts:791-799`
- **Root Cause**:
  `serverSideEmit(..., ack)` arms a ref'd `setTimeout` (`req.timeout`, L865) stored in `this.customRequests`. `override close()` clears `heartbeatTimer` and `cleanupTimer`, **but never iterates/cancels `req.timeout` in `this.customRequests`, nor clears `this.customRequests` or `this.nodesMap`**.
- **Runtime Reproduction** (`node v24.18.0` against unmodified compiled `packages/socket.io-adapter`, [`pocs/repro_socketio_adapters.cjs`](pocs/repro_socketio_adapters.cjs)):
  ```text
  [ClusterAdapter] Before close: nodesMap.size = 1
  [ClusterAdapter] Pending customRequests.size before close = 1
  [ClusterAdapter] AFTER close():
    nodesMap.size        = 1 (EXPECTED 0, LEAKED!)
    customRequests.size  = 1 (EXPECTED 0, LEAKED!)
    active ref'd Timeouts on event loop = 1 (EXPECTED 0, KEEPS PROCESS ALIVE!)
  ```
- **Impact**: Pending cluster RPC timers stay ref'd on the Node.js event loop after `adapter.close()`, blocking clean server shutdown and firing stale ack callbacks post-close.
- **Minimal Fix**: In `close()`, clear `req.timeout` for every entry in `this.customRequests`, then call `this.customRequests.clear()` and `this.nodesMap.clear()`.

---

### Hold-Out Bug H4 — `socketio/socket.io`: `SessionAwareAdapter` arms an un-clearable `setInterval` in `constructor`, permanently retaining closed adapters in heap

- **Corpus / Language**: Unseen Hold-Out / **TypeScript**
- **Finding**: `[HIGH][ASYMMETRIC_CLEANUP]` (`ilvm v0.2.3`)
- **Location**: `packages/socket.io-adapter/lib/in-memory-adapter.ts:409-438`
- **Root Cause**:
  `SessionAwareAdapter`'s constructor spawns `const timer = setInterval(() => { ... this.sessions ... this.packets ... }, 60 * 1000); timer.unref();` without storing `timer` on `this` or overriding `close()` to call `clearInterval`. While `timer.unref()` prevents the timer from keeping an exiting process alive, **the interval closure stays active in the event loop forever while the server runs, pinning `this`, `this.sessions`, `this.packets`, and `this.nsp` from garbage collection** whenever dynamic namespaces (`io.of(/^\/room-.*$/)`) are created and torn down.
- **Runtime Reproduction** (`node v24.18.0 --expose-gc` against unmodified compiled `packages/socket.io-adapter`, [`pocs/repro_socketio_adapters.cjs`](pocs/repro_socketio_adapters.cjs)):
  ```text
  [SessionAwareAdapter] After creating & calling close() on 5 adapters + full GC:
    un-cleared setInterval handles = 5 (EXPECTED 0, LEAKED!)
    GC-retained adapters still alive = 5 / 5 (EXPECTED 0, PINNED BY INTERVAL CLOSURE!)
  ```
- **Minimal Fix**: Store `private readonly cleanupTimer: NodeJS.Timeout;` on `SessionAwareAdapter` and implement `override close() { clearInterval(this.cleanupTimer); }`.

---

### Dev Bug D1 — `modelcontextprotocol/typescript-sdk`: `WebStandardStreamableHTTPServerTransport.close()` omits `_requestToStreamMapping.clear()`

- **Corpus / Language**: Dev Set / **TypeScript**
- **Finding**: `[HIGH][ASYMMETRIC_CLEANUP]` (`ilvm v0.2.2` & `v0.2.3`)
- **Location**: `packages/server/src/server/streamableHttp.ts:1121-1136`
- **Root Cause**:
  `close()` clears `this._streamMapping` and `this._requestResponseMap`, but never calls `this._requestToStreamMapping.clear()`.
- **Runtime Reproduction** (`node v24.18.0` against unmodified built `@modelcontextprotocol/server`, [`pocs/repro_mcp_ts_streamable_http.mjs`](pocs/repro_mcp_ts_streamable_http.mjs)):
  ```text
  [MCP-TS Bug #1] initResp status: 200
  [MCP-TS Bug #1] BEFORE close(): _streamMapping.size = 1 , _requestToStreamMapping.size = 1
  [MCP-TS Bug #1] AFTER close():  _streamMapping.size = 0 , _requestResponseMap.size = 0 , _requestToStreamMapping.size = 1 (EXPECTED 0, LEAKED!)
  ```
- **Minimal Fix**: Add `this._requestToStreamMapping.clear();` in `close()`.

---

### Dev Bug D2 — `modelcontextprotocol/typescript-sdk`: `WebStandardStreamableHTTPServerTransport.send()` leaks `_requestResponseMap` & `_requestToStreamMapping` on JSON-mode throw

- **Corpus / Language**: Dev Set / **TypeScript**
- **Finding**: `[HIGH][EARLY_RETURN_STATE_TEAR]` (`ilvm v0.2.2` & `v0.2.3`)
- **Location**: `packages/server/src/server/streamableHttp.ts:1242-1281`
- **Root Cause**:
  `send()` writes `this._requestResponseMap.set(requestId, message)` before checking whether the stream still exists. In SSE mode (L1267–L1280), both maps are cleaned before returning; in JSON-response mode (`enableJsonResponse: true`, L1251–L1255), it throws `new Error("No connection established for request ID: ...")` without deleting `relatedIds` from `_requestResponseMap` or `_requestToStreamMapping`.
- **Runtime Reproduction** (`node v24.18.0` against unmodified built `@modelcontextprotocol/server`, [`pocs/repro_mcp_ts_streamable_http.mjs`](pocs/repro_mcp_ts_streamable_http.mjs)):
  ```text
  [MCP-TS Bug #2] JSON-mode send() threw: No connection established for request ID: 99
  [MCP-TS Bug #2] AFTER throw: _requestResponseMap.size = 1 (EXPECTED 0, LEAKED!), _requestToStreamMapping.size = 1 (EXPECTED 0, LEAKED!)
  ```
- **Minimal Fix**: Delete `relatedIds` from `_requestResponseMap` and `_requestToStreamMapping` before throwing at L1254.

---

### Dev Bug D3 — `redis/node-redis`: `RedisClusterSlots.destroy()` / `close()` leak `cursorBindings` & `scanCursors`

- **Corpus / Language**: Dev Set / **TypeScript**
- **Finding**: `[HIGH][ASYMMETRIC_CLEANUP]` (`ilvm v0.2.2` & `v0.2.3`)
- **Location**: `packages/client/lib/cluster/cluster-slots.ts:1373-1439`
- **Root Cause**:
  Both `destroy()` and `close()` -> `#destroy()` clear `slots`, `masters`, `replicas`, `nodeByAddress`, and `#reconnectionTracker`, **but never call `this.cursorBindings.clear()` or `this.scanCursors.clear()`**.
- **Runtime Reproduction** (`node v24.18.0` against unmodified compiled `@redis/client`, [`pocs/repro_redis_cluster_slots.cjs`](pocs/repro_redis_cluster_slots.cjs)):
  ```text
  [node-redis Bug #4] BEFORE destroy()/close():
    lookupCursor(tok1)     = true
    lookupScanCursor(tok2) = true
  [node-redis Bug #4] AFTER destroy():
    lookupCursor(tok1)     = 10.0.0.1:6379 (EXPECTED undefined, LEAKED!)
    lookupScanCursor(tok2) = 10.0.0.1:6379 (EXPECTED undefined, LEAKED!)
  [node-redis Bug #4] AFTER await close():
    lookupCursor(tok1)     = 10.0.0.1:6379 (EXPECTED undefined, LEAKED!)
    lookupScanCursor(tok2) = 10.0.0.1:6379 (EXPECTED undefined, LEAKED!)
  ```
- **Minimal Fix**: Add `this.cursorBindings.clear(); this.scanCursors.clear();` in `destroy()` and `#destroy()`.

---

## Section B — Static Candidates Pending Runtime Reproduction

The following 2 Dev-Set static findings remain plausible based on line-by-line code review, **but have NOT yet been runtime-reproduced** (due to heavy Rust workspace / N-API native core builds) and are therefore **not** counted among the 7 confirmed bugs above until a passing PoC exists:

1. **`libp2p/rust-libp2p`** (`protocols/relay/src/priv_client/handler.rs:181-235`): `Handler::make_new_reservation` & `establish_new_circuit` push to `pending_streams` and `queued_events` before `inflight_reserve_requests.try_push(...)` without `pop_back()` on `Err`.
2. **`temporalio/sdk-typescript`** (`packages/worker/src/runtime.ts:308-379`): `Runtime.shutdown()` destroys `this.native` and unhooks OS signals without setting `this.state = 'SHUTTING_DOWN'` or clearing `this.shutdownSignalCallbacks`.

---

## Section C — Static Candidate Refuted by Live Reproduction

- **`modelcontextprotocol/python-sdk`** (`src/mcp/server/streamable_http.py:848-878`, `StreamableHTTPServerTransport.terminate()`):
  - `ilvm` flagged `ASYMMETRIC_CLEANUP` because `terminate()` clears `self._request_streams` without explicitly clearing `self._sse_stream_writers`.
  - **Live ASGI PoC Result**: Under both normal `terminate()` on an active SSE request and client `ConnectionResetError` / `BrokenResourceError` during `_handle_post_request`, `sse-starlette`'s task group reliably entered `_run_sse_writer`'s `finally:` block and popped the entry (`_sse_stream_writers == []`). **Explicitly dropped from 0-day claims.**
