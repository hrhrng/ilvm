# Live Zero-Day Bugs Discovered by `ilvm` (Strict E2E Production-Path Evidence Pack)

> **Strict Verification Gate**: Static inspection alone—and even unit tests with mocks, private-field mutations, or contrived subclasses—can misalign with upstream design intent or real production call paths. Every bug in **Section A** below passes **all three gates**:
> 1. **Zero mocks / zero private-field mutations** in triggering the bug (100% public API production call path);
> 2. **Aligned with explicit upstream design intent** (verified directly against upstream comments, sibling fixes, and documented features);
> 3. **Empirically reproduced at runtime** against unmodified upstream source code (runnable scripts under [`pocs/`](pocs/)).
>
> Findings that failed any gate during self-audit (contrived failure injection, design-intent conflict, use-after-close, or uncompiled heavy deps) are explicitly downgraded or dropped in **Sections B & C**.
>
> **Disclosure Posture**: None of these have been auto-filed upstream yet; each verified bug includes exact file/line references, E2E PoC transcript, upstream design-intent citations, and minimal fix.
>
> ### Live Upstream Triage Ledger (Checked against live `main` + open PRs)
>
> | Bug | Upstream Repo & Location | Live `main` Status | Duplicate / Independent Upstream PR Check | Action Status |
> |---|---|---|---|---|
> | **Bug #1** | `modelcontextprotocol/python-sdk` `src/mcp/client/session_group.py:368-372` | **Unfixed** (`except Exception:`) | **0 duplicate PRs** | **Ready to submit** (4-line `except BaseException:` + `CancelScope(shield=True)` + pytest) |
> | **Bug #3** | `socketio/socket.io` `packages/socket.io-adapter/lib/cluster-adapter.ts:791-799` | **Unfixed** (leaks `customRequests` ref'd timers & `nodesMap`) | **0 duplicate PRs** | **Ready to submit** (6-line `clearTimeout` + `.clear()` + adapter test) |
> | **Bug #2** | `socketio/socket.io` `packages/socket.io-adapter/lib/in-memory-adapter.ts:409-438` | Unfixed on `main` | Independently opened by upstream contributor: **`socketio/socket.io#5653`** | Skip (duplicate — validates `ilvm` finding) |
> | **Bug #4** | `modelcontextprotocol/typescript-sdk` `packages/server/src/server/streamableHttp.ts:1121-1136` | Unfixed on `main` | Independently opened by upstream contributor: **`modelcontextprotocol/typescript-sdk#2600`** | Skip (duplicate — validates `ilvm` finding) |

---

## Section A — 4 Strict E2E-Reproduced Production Bugs

### Bug #1 (Unseen Hold-Out, Python 3) — `modelcontextprotocol/python-sdk`: `ClientSessionGroup._establish_session()` leaks real OS child processes & crashes event-loop shutdown on `CancelledError`

- **Finding**: `[HIGH][EARLY_RETURN_STATE_TEAR]` (`ilvm v0.2.3`)
- **Location**: `src/mcp/client/session_group.py:312-373`
- **Upstream Design Intent Proof**:
  - `src/mcp/client/stdio.py:208-212`: `# Shutdown must finish even under caller cancellation, or the server process would leak; every wait inside is bounded.` (`with anyio.CancelScope(shield=True): await shutdown()`)
  - `src/mcp/client/session.py:487-496`: sibling `ClientSession.__aenter__` explicitly uses `except BaseException:` + `task_group.cancel_scope.shield = True` to prevent abandoning an entered `anyio.TaskGroup` on cancellation (`move_on_after` / timeout).
  - `src/mcp/client/session_group.py:368-372`: `# If anything during this setup fails, ensure the session-specific stack is closed.` — mistakenly wrote `except Exception:`, missing Python 3.8+ `asyncio.CancelledError` (`BaseException`).
- **Zero-Mock E2E Reproduction** (`python3.14` against unmodified `modelcontextprotocol/python-sdk`, [`pocs/repro_mcp_py_session_group.py`](pocs/repro_mcp_py_session_group.py)):
  ```text
  [E2E MCP-Python Bug #1] After asyncio.wait_for timeout + ClientSessionGroup exit: child PID 95109 still alive = True (expected False)
  unhandled exception during asyncio.run() shutdown
  RuntimeError: Attempted to exit cancel scope in a different task than it was entered in
  ```
- **Minimal Fix**: Catch `except BaseException:` at L368 and wrap `await session_stack.aclose()` in `with anyio.CancelScope(shield=True):`.

---

### Bug #2 (Unseen Hold-Out, TypeScript) — `socketio/socket.io`: `SessionAwareAdapter` leaks un-clearable `setInterval`, directly breaking `cleanupEmptyChildNamespaces: true` GC

- **Finding**: `[HIGH][ASYMMETRIC_CLEANUP]` (`ilvm v0.2.3`)
- **Location**: `packages/socket.io-adapter/lib/in-memory-adapter.ts:409-438`
- **Upstream Design Intent Proof**:
  - `packages/socket.io/lib/parent-namespace.ts:79-91`: Socket.IO ships `cleanupEmptyChildNamespaces: true`, explicitly calling `namespace.adapter.close()`, `this.server._nsps.delete(...)`, and `this.children.delete(...)` so empty dynamic namespaces can be garbage collected. `Server.close()` (`packages/socket.io/lib/index.ts:844`) likewise awaits `nsp.adapter.close()`.
  - When `connectionStateRecovery` is enabled (`SessionAwareAdapter`), `constructor()` spawns `const timer = setInterval(..., 60_000); timer.unref();` without storing the timer or overriding `close()`. `timer.unref()` only allows process exit; while the server stays running, the live interval closure pins `this` (`SessionAwareAdapter`, `sessions`, `packets`, and `nsp`) in heap forever.
- **Live WebSocket E2E Reproduction** (`node v24.18.0 --expose-gc` against unmodified `socket.io@4.8.4` + `socket.io-client@4.8.4`, [`pocs/repro_socketio_adapters.cjs`](pocs/repro_socketio_adapters.cjs)):
  ```text
  [E2E Socket.IO Bug #2 - SessionAwareAdapter + cleanupEmptyChildNamespaces]: {
    remainingDynamicNsps: 0,
    leakedIntervals: 3,
    gcRetainedAdapters: '3/3'
  }
  ```
- **Minimal Fix**: Store `private readonly cleanupTimer: NodeJS.Timeout;` on `SessionAwareAdapter` and implement `override close() { clearInterval(this.cleanupTimer); }`.

---

### Bug #3 (Unseen Hold-Out, TypeScript) — `socketio/socket.io`: `ClusterAdapterWithHeartbeat.close()` leaks `customRequests`, `nodesMap`, and ref'd `NodeJS.Timeout` handles after `io.close()`

- **Finding**: `[HIGH][ASYMMETRIC_CLEANUP]` (`ilvm v0.2.3`)
- **Location**: `packages/socket.io-adapter/lib/cluster-adapter.ts:791-799`
- **Upstream Design Intent Proof**:
  - `ClusterAdapterWithHeartbeat.close()` explicitly clears `this.heartbeatTimer` and `this.cleanupTimer` so `await io.close()` leaves no live timers on the event loop, but omits `this.customRequests` (whose entries hold ref'd `setTimeout` handles from `serverSideEmit(..., ack)` at L865) and `this.nodesMap`.
- **Live Server E2E Reproduction** (`node v24.18.0` against unmodified `socket.io@4.8.4` + `socket.io-adapter`, [`pocs/repro_socketio_adapters.cjs`](pocs/repro_socketio_adapters.cjs)):
  ```text
  [E2E Socket.IO Bug #3 - ClusterAdapterWithHeartbeat after io.close()]: {
    nodesMapSize: 1,
    customRequestsSize: 1,
    activeRefdTimeouts: 1
  }
  ```
- **Minimal Fix**: In `close()`, clear `req.timeout` for each entry in `this.customRequests`, then call `this.customRequests.clear()` and `this.nodesMap.clear()`.

---

### Bug #4 (Dev Set, TypeScript) — `modelcontextprotocol/typescript-sdk`: `WebStandardStreamableHTTPServerTransport.close()` omits `_requestToStreamMapping.clear()`, causing post-close `send()` to write ghost events to `eventStore` or leak `_requestResponseMap`

- **Finding**: `[HIGH][ASYMMETRIC_CLEANUP]` + `[HIGH][EARLY_RETURN_STATE_TEAR]` (`ilvm v0.2.2` & `v0.2.3`)
- **Location**: `packages/server/src/server/streamableHttp.ts:1121-1136, 1242-1255`
- **Root Cause**:
  `close()` clears `_streamMapping` and `_requestResponseMap` but forgets `this._requestToStreamMapping.clear()`. When an in-flight async tool handler finishes after `transport.close()` and invokes public `transport.send(response)`:
  - In **SSE + `EventStore` mode**, L1208 still resolves `streamId`, so `send()` silently succeeds and calls external `eventStore.storeEvent(...)` after transport closure.
  - In **JSON-response mode**, L1243 re-inserts the response into `_requestResponseMap` before L1254 throws `No connection established for request ID: ...`, leaving both maps populated on the closed transport.
- **Zero-Private-Mutation Public-API E2E Reproduction** (`node v24.18.0` against unmodified `@modelcontextprotocol/server`, [`pocs/repro_mcp_ts_streamable_http.mjs`](pocs/repro_mcp_ts_streamable_http.mjs)):
  ```text
  [E2E MCP-TS SSE+EventStore] public send() after close(): { sendThrew: null, storedEventsAfterCloseCount: 1 }
  [E2E MCP-TS JSON mode] public send() after close(): {
    threw: 'No connection established for request ID: 2',
    requestResponseMapSize: 1,
    requestToStreamMappingSize: 1
  }
  ```
- **Minimal Fix**: Add `this._requestToStreamMapping.clear();` in `close()`, and delete `relatedIds` from both maps before throwing at L1254.

---

## Section B — Downgraded / Pending E2E Verification

These findings are **not** counted among the 4 confirmed E2E bugs above:

1. **`redis/node-redis`** (`packages/client/lib/cluster/cluster-slots.ts:1373-1439`): **Downgraded (design-intent conflict)**. Real production caller `packages/client/lib/cluster/index.ts:908-914` intentionally inspects `lookupScanCursor` after node retirement to raise `ScanIteratorInterruptedError`; no user-visible failure was proved via public `createCluster()`.
2. **`modelcontextprotocol/python-sdk`** (`ClientSessionGroup.__aexit__` leaving registries populated; `_establish_session` `enter_async_context` failure): **Downgraded**. `ClientSessionGroup` is a single-use context manager (calling `call_tool` post-exit is caller use-after-close), and stdlib `AsyncExitStack.enter_async_context(session_stack)` does not raise in normal production paths.
3. **`libp2p/rust-libp2p`** (`protocols/relay/src/priv_client/handler.rs:181-235`) & **`temporalio/sdk-typescript`** (`packages/worker/src/runtime.ts:308-379`): **Pending E2E reproduction** (heavy native/workspace build not executed in this pass).

---

## Section C — Refuted by Live Reproduction

- **`modelcontextprotocol/python-sdk`** (`src/mcp/server/streamable_http.py:848-878`, `StreamableHTTPServerTransport.terminate()`): Live ASGI PoC proved `sse-starlette`'s task group still invokes `_run_sse_writer`'s `finally:` block and removes `_sse_stream_writers` entries on both `terminate()` and client disconnect. Explicitly dropped.
