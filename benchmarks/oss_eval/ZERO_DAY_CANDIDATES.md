# Confirmed Live Zero-Day Bug Candidates Discovered by `ilvm v0.2.2`

All 5 bugs below were discovered automatically on the latest upstream `main` branches of 4 major open-source repositories during a **0.65-second** zero-wordlist `ilvm fsm-scan --ast` sweep (2,482 production files across 8 repositories), then manually verified line-by-line against the repository source code.

> **Disclosure Posture**: None of these have been auto-filed upstream yet; each entry contains exact file/line references, root cause, failure scenario, and minimal verified patch ready for human review before opening upstream issues/PRs.

---

## Bug #1 — `modelcontextprotocol/typescript-sdk`: `WebStandardStreamableHTTPServerTransport.close()` leaks `_requestToStreamMapping`

- **Finding**: `[HIGH][ASYMMETRIC_CLEANUP]` (`C22`)
- **Location**: `packages/server/src/server/streamableHttp.ts:1121-1136`
- **Root Cause**:
  `WebStandardStreamableHTTPServerTransport` maintains three coupled maps for in-flight JSON-RPC requests and SSE streams: `_streamMapping`, `_requestResponseMap`, and `_requestToStreamMapping`.
  In `async close()`:
  ```ts
  async close(): Promise<void> {
      if (this._closed) {
          return;
      }
      this._closed = true;

      for (const { cleanup } of this._streamMapping.values()) {
          cleanup();
      }
      this._streamMapping.clear();

      // Clear any pending responses
      this._requestResponseMap.clear();
      this.onclose?.();
  }
  ```
  `this._streamMapping.clear()` and `this._requestResponseMap.clear()` are called, **but `this._requestToStreamMapping.clear()` is completely omitted** (and `cleanup()` only deletes from `_streamMapping`, never from `_requestToStreamMapping`).
- **Impact**: Every in-flight `requestId -> streamId` mapping remains retained on closed transports indefinitely (memory leak on long-lived servers holding transport references, and stale mappings remain observable via `closeSSEStream()`).
- **Minimal Fix**: Add `this._requestToStreamMapping.clear();` in `close()`.

---

## Bug #2 — `modelcontextprotocol/typescript-sdk`: `WebStandardStreamableHTTPServerTransport.send()` leaks `_requestResponseMap` & `_requestToStreamMapping` on JSON-mode throw

- **Finding**: `[HIGH][EARLY_RETURN_STATE_TEAR]` (`C27`)
- **Location**: `packages/server/src/server/streamableHttp.ts:1242-1281`
- **Root Cause**:
  At line 1243, `send()` unconditionally records `this._requestResponseMap.set(requestId, message)`.
  When `allResponsesReady && !stream`:
  - In the SSE branch without `eventStore` (L1267–L1270), the code explicitly deletes all `relatedIds` from both `_requestResponseMap` and `_requestToStreamMapping` before returning.
  - In the SSE branch with `eventStore` (L1277–L1280), the code likewise deletes all `relatedIds` from both maps before returning.
  - **In the JSON-response branch (`if (this._enableJsonResponse)`, L1251–L1255)**, it throws `new Error(...)` **without deleting `relatedIds` from `_requestResponseMap` or `_requestToStreamMapping`**!
- **Impact**: If a client disconnects before the server responds in JSON-response mode (`enableJsonResponse: true`), `send()` permanently leaks both the response payload in `_requestResponseMap` and the request ID in `_requestToStreamMapping`.
- **Minimal Fix**: Delete `relatedIds` from `_requestResponseMap` and `_requestToStreamMapping` before throwing at line 1254.

---

## Bug #3 — `libp2p/rust-libp2p`: Relay client `make_new_reservation` & `establish_new_circuit` tear `pending_streams`/`queued_events` when at capacity

- **Finding**: `[HIGH][EARLY_RETURN_STATE_TEAR]` (`C17`)
- **Location**: `protocols/relay/src/priv_client/handler.rs:181-235`
- **Root Cause**:
  Both `Handler::make_new_reservation` (L181–L206) and `Handler::establish_new_circuit` (L208–L235) mutate `self.pending_streams` and `self.queued_events` **before** checking whether `FuturesMap::try_push(...)` succeeds:
  ```rust
  self.pending_streams.push_back(sender);
  self.queued_events.push_back(ConnectionHandlerEvent::OutboundSubstreamRequest {
      protocol: SubstreamProtocol::new(ReadyUpgrade::new(HOP_PROTOCOL_NAME), ()),
  });
  let result = self.inflight_reserve_requests.try_push(async move { ... }, to_listener);

  if result.is_err() {
      tracing::warn!("Dropping in-flight reservation request because we are at capacity");
  }
  ```
  When `try_push` returns `Err` (capacity reached), the future (and its `oneshot::Receiver`) is dropped immediately, **but neither `self.pending_streams.pop_back()` nor `self.queued_events.pop_back()` is called**.
- **Impact**: Under capacity pressure, the handler still emits a real `OutboundSubstreamRequest` to the Swarm, opening an unwanted HOP substream on the wire, and `on_connection_event(FullyNegotiatedOutbound)` pops the orphaned dead `sender` (`let _ = next.send(Ok(ev.protocol));`), wasting substream capacity and immediately tearing down the newly opened stream.
  *(Note: `protocols/kad/src/handler.rs:558-595` `queue_new_stream` [`C16`] exhibits the same ordering before `outbound_substreams.try_push(...)`, guarded only by `debug_assert!`, which is stripped in `--release` builds!)*
- **Minimal Fix**: Call `try_push(...)` first (or check capacity / `pop_back()` both deques on `Err`) so `pending_streams` and `queued_events` remain strictly invariant with `inflight_*_requests`.

---

## Bug #4 — `redis/node-redis`: `RedisClusterSlots.close()` / `destroy()` leak `cursorBindings` and `scanCursors` across teardown & reconnect

- **Finding**: `[HIGH][ASYMMETRIC_CLEANUP]` (`C35`)
- **Location**: `packages/client/lib/cluster/cluster-slots.ts:305-307, 1373-1439`
- **Root Cause**:
  `RedisClusterSlots` populates two topology-scoped maps (`this.cursorBindings` and `this.scanCursors`, L1609–L1665) holding per-node cursor addresses and visited-node sets, with TTL eviction occurring *only* lazily on subsequent cursor insertions.
  Both `destroy()` (L1373–L1392) and `close()` -> `#destroy()` (L1417–L1439) clear `this.slots`, `this.masters`, `this.replicas`, `this.nodeByAddress`, and `this.#reconnectionTracker`, **but never call `this.cursorBindings.clear()` or `this.scanCursors.clear()`**.
- **Impact**: Closing/destroying a cluster client leaks all active scan cursor state until GC of the whole `RedisClusterSlots` object; if the cluster client is re-opened via `connect()`, stale cursor bindings referencing retired topology addresses survive across disconnect/reconnect.
- **Minimal Fix**: Call `this.cursorBindings.clear(); this.scanCursors.clear();` in `destroy()` and `#destroy()` (or inside `#retireNodes()`).

---

## Bug #5 — `temporalio/sdk-typescript`: `Runtime.shutdown()` leaves `this.state === 'RUNNING'` and leaks `shutdownSignalCallbacks`

- **Finding**: `[HIGH][IMPLICIT_FSM]` (`F21`) + `[HIGH][ASYMMETRIC_CLEANUP]` (`v0.2.1`)
- **Location**: `packages/worker/src/runtime.ts:308-379`
- **Root Cause**:
  `Runtime` tracks `this.state` (`'RUNNING' | 'SHUTTING_DOWN'`) and `this.shutdownSignalCallbacks: Set<() => void>`.
  - OS-signal-driven `startShutdownSequence()` (L372–L379) sets `this.state = 'SHUTTING_DOWN'`, unhooks OS signals, and drains `this.shutdownSignalCallbacks`.
  - Programmatic `public async shutdown()` (L308–L325) unhooks OS signals and destroys `this.native`, **but never sets `this.state = 'SHUTTING_DOWN'` and never clears `this.shutdownSignalCallbacks`**.
- **Impact**: After programmatic `Runtime.instance().shutdown()`, (a) every registered worker callback closure remains strongly referenced in `shutdownSignalCallbacks`, and (b) any late `registerShutdownSignalCallback(cb)` check (`if (this.state === 'RUNNING')`, L334) silently retains `cb` in the dead `Set` instead of scheduling `queueMicrotask(cb)` as documented.
- **Minimal Fix**: Set `this.state = 'SHUTTING_DOWN';` and clear `this.shutdownSignalCallbacks.clear();` inside `Runtime.shutdown()`.
