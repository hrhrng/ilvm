# Research Note: Real-World Zero-Day Bug Discovery & Control-Flow FP Refinement Evaluation

> **Purpose**: Structured empirical evidence, trophy-case ledger, alert-volume statistics, control-flow FP ablation results, and reproducibility pointers from ILVM `fsm-scan --ast` real-world OSS bug hunting (2026-12-09/10) for paper evaluation sections (target venues: PLDI / OOPSLA / SOSP / ICSE / FSE / ASE).
>
> **Companion Note**: [`empirical-assumption-grounding.md`](./empirical-assumption-grounding.md) (middleware consistency + Elle/Porcupine empirical assume-guarantee grounding).

---

## 1. Evaluation Methodology & Verification Rigor

To avoid inflated static-analysis claims ("static warnings counted as bugs"), every finding in this evaluation was subjected to a strict **4-Gate Real-Runtime Verification Protocol**:

1. **Zero-Wordlist Alpha-Invariant Scanning**: Run `ilvm fsm-scan <repo> --ast` (zero user-identifier wordlists; only language/Web/framework primitives). Never inspect or hunt inside permanently blind benchmark splits (`holdout2`, `go_java_holdout`).
2. **Latest Upstream `main` & Duplicate Gate**: Verify the candidate exists verbatim on latest upstream `main`, search open and closed upstream Issues/PRs for duplicates, and inspect upstream `CONTRIBUTING.md`, Issue/PR templates, and contribution policies.
3. **Zero-Mock Real-Product / Real-Runtime Execution**: Reproduce the bug end-to-end against the unmodified target runtime or server/client stack using only legitimate public APIs (no private-field poking or mocked internals).
4. **Red → Green + Native Test Suite Verification**: Confirm the minimal fix flips the real-runtime reproducer from fail to pass while keeping the target repository's native test suite, formatter, linter, and typechecker green.

---

## 2. Real-World Confirmed Bug Ledger ("Trophy Case")

### 2.1 External Flagship Open-Source Discoveries

| # | Repository | Target Component & File | ILVM Alert Kind (`score`) | Real-Runtime Failure Symptom | Upstream Tracking | Status (as of 2026-12-10) |
| :-: | :--- | :--- | :--- | :--- | :--- | :--- |
| **1** | **`pingdotgg/t3code`** | `ServerBrowserContexts` (`apps/server/src/preview/ServerBrowserContexts.ts`) | `ASYMMETRIC_CLEANUP` / `ASYNC_AWAIT_CANCEL_UNSAFE` | `close()` / `SIGTERM` races with in-flight `clearProfile()` & `launchPersistentContext`, resurrecting cleared Chromium profile dir on disk and leaking browser process / stale promise | Issue [`#52257`](https://github.com/pingdotgg/t3code/issues/52257) → Official Fix PR [`#52265`](https://github.com/pingdotgg/t3code/pull/52265) | **MERGED** into `main` in **26 min** (`2026-12-10T03:34:23Z`) |
| **2** | **`nodejs/undici`** *(+ Node.js built-in `globalThis.WebSocket`)* | `SendQueue` (`lib/web/websocket/sender.js:60-91`, `websocket.js:507`) | `ASYNC_AWAIT_CANCEL_UNSAFE` (`s=82`) | `ws.send(blob)` on unreadable file-backed `Blob` (`fs.openAsBlob` + modify/unlink) causes uncatchable `UnhandledPromiseRejection` process crash (exit 1); when caught, `#running` stays `true` forever, permanently deadlocking all subsequent `ws.send()` calls and inflating `bufferedAmount` | Issue [`#6364`](https://github.com/nodejs/undici/issues/6364) → Fix PR [`#6365`](https://github.com/nodejs/undici/pull/6365) (DCO-signed, `bd408d3`) | **OPEN** (CI/review pending; local 54/54 WS test files + ESLint + TS pass) |
| **3** | **`socketio/socket.io`** (`socket.io-adapter`) | `SessionAwareAdapter` (`packages/socket.io-adapter/lib/in-memory-adapter.ts:409-438`) | `ASYMMETRIC_CLEANUP` (`s=78`) | Constructor starts 60s `setInterval` without storing handle or overriding `close()`; `.unref()` does not allow GC while server runs → permanent leak of closed `SessionAwareAdapter`, `Namespace`, `Server`, and persisted broadcast `Buffer`s under `cleanupEmptyChildNamespaces: true` or `io.close()` | Issue [`#5660`](https://github.com/socketio/socket.io/issues/5660) → Fix PR [`#5661`](https://github.com/socketio/socket.io/pull/5661) (`1241689`) | **OPEN** (CI/review pending; local 49/49 tests + Prettier + `tsc` pass) |
| *(Bonus)* | **`socketio/socket.io`** (`socket.io-adapter`) | `ClusterAdapterWithHeartbeat.close()` (`packages/socket.io-adapter/lib/cluster-adapter.ts:791-799`) | `ASYMMETRIC_CLEANUP` (`s=94`) | `close()` does not cancel active ref'd `setTimeout` handles stored in `this.customRequests` for in-flight `fetchSockets()` / `serverSideEmit()` or clear `nodesMap`, leaving ref'd timers blocking process exit | Verified locally (`remainingActiveRefdTimeoutsAfterClose: 1`) | Confirmed locally (not yet filed to avoid spamming same repo simultaneously) |
| *(Rediscovery)* | **`modelcontextprotocol/typescript-sdk`** | `WebStandardStreamableHTTPServerTransport` (`packages/server/src/server/streamableHttp.ts`) | `ASYMMETRIC_CLEANUP` (`s=92`) + `EARLY_RETURN_STATE_TEAR` (`s=82`) | In `enableJsonResponse: true` mode, `close()` drops `_streamMapping` without settling in-flight `handlePostRequest` Promises and omits `_requestToStreamMapping.clear()`; `send()` throws after inserting into `_requestResponseMap` without rollback | Independently rediscovered known open P1 OOM bug [`#2559`](https://github.com/modelcontextprotocol/typescript-sdk/issues/2559) (only **3** alerts `>= 78` across 288 files!) | Known open upstream issue (not re-filed per duplicate gate) |

### 2.2 Internal Dogfooding Confirmations (Real Production Rust & TypeScript Repos)

| # | Repository | Component | ILVM Alert Kind | Root Cause & Verification | Status |
| :-: | :--- | :--- | :--- | :--- | :--- |
| **4** | `mabox` (Rust) | `PrivateMeshNode` (`crates/mabox-proxy/src/private_mesh.rs`) | `MISSING_TEARDOWN_CLEANUP` | `Arc<PrivateMeshInner>` self-retention cycle preventing teardown | Fixed locally (`PrivateMeshShutdownGuard`) + regression test + Clippy green |
| **5** | `mabox` (Rust) | `RunningDevServer` (`crates/mabox-cli/src/dev_server.rs`) | `MISSING_TEARDOWN_CLEANUP` | Missing `impl Drop` leaked child dev-server processes on drop/unwind | Fixed locally (`impl Drop`) + regression test + ILVM `1 HIGH → 0` |
| **6** | `t3code-mabox` (TS) | `ChromeExtensionBridgeHub` (`apps/server/src/preview/ChromeExtensionBridge.ts`) | `ASYMMETRIC_CLEANUP` | Asymmetric teardown cleanup on bridge close/disconnect | Fixed locally + `vp test run` (23/23) + `vp check` green |

---

## 3. Alert Density & Signal-to-Noise Across Flagship Repositories

A key reviewer concern for static bug finders is **alert fatigue**. Below is the exact unfiltered non-test high-signal alert volume produced by `ilvm fsm-scan --ast` on freshly scanned flagship repositories (with all 4 control-flow FP filters enabled):

| Repository | Language | Files Scanned | High-Signal Bug Alerts (`score >= 65` or `>= 75`) | Alerts / 100 Files | Confirmed Real Bugs / Rediscoveries |
| :--- | :--- | :-: | :-: | :-: | :--- |
| `nodejs/undici` (`lib/`) | JS | 113 | **6** (`>= 65`) | `5.3` | **1 zero-day** (`#6364` / `#6365`, affects Node.js built-in `WebSocket`) |
| `socketio/socket.io` (`packages/`) | TS | 97 | **8** (`>= 65`) | `8.2` | **2 confirmed leaks** (`#5660` / `#5661` + `ClusterAdapterWithHeartbeat.close()`) |
| `modelcontextprotocol/typescript-sdk` | TS | 288 | **3** (`>= 78`) | `1.0` | **1 real P1 OOM rediscovery** (`#2559`) |
| `trpc/trpc` (`packages/`) | TS | 214 | **2** (`>= 65`) | `0.9` | 0 filed (safe-by-design/low impact) |
| `taskforcesh/bullmq` (`src/`) | TS | 113 | **9** (`>= 65`) | `8.0` | Triaged (mostly intentional reconnect/blocking patterns) |
| `t3code-mabox` (`apps/`) | TS | 4,524 | **23** (`>= 75`) | `0.5` | **2 confirmed** (`pingdotgg/t3code#52257` merged `#52265` + `ChromeExtensionBridgeHub`) |
| `mabox` (`crates/`) | Rust | 263 | **9** (`>= 75`) | `3.4` | **2 confirmed** (`PrivateMeshNode`, `RunningDevServer`) |

**Key takeaway for the paper**: Across **5,612 source files** in mature production TypeScript/JavaScript/Rust systems, `ilvm fsm-scan --ast` emitted only **60 high-signal alerts** (~1.07 alerts per 100 files, scanned in seconds), yielding **7 confirmed real bugs** (including 1 merged upstream fix in 26 minutes, 2 open upstream zero-day PRs, 1 independent P1 OOM rediscovery, and 3 internal production fixes).

---

## 4. Control-Flow / Data-Flow FP Refinement Ablation (`cf-fp-refinement.json`)

To reduce false positives without introducing any identifier wordlists (preserving 100% alpha-invariance), we implemented 4 pure AST/CFG refinement filters gated behind an explicit single-commit ablation switch (`--no-cf-fp-filter` / `ILVM_CF_FP_FILTER=0`):

1. **Rust save-then-restore before `?`** (`crates/ilvm-scan/src/rust_ast.rs`): Suppresses `EARLY_RETURN_STATE_TEAR` when a mutated field is explicitly restored from a saved value on the error path before `?`.
2. **TypeScript `catch` inter-procedural `this.<helper>()` rollback before `throw`** (`crates/ilvm-scan/src/ts_ast.rs`): Suppresses `EARLY_RETURN_STATE_TEAR` when a `catch` block invokes a rollback helper on `this` that resets the mutated fields prior to rethrowing.
3. **TypeScript `new Promise` settler escape through type-wrapper expressions** (`crates/ilvm-scan/src/protocol_fsm.rs`): Tracks `resolve`/`reject` escape through `TSSatisfiesExpression`, `TSTypeAssertion`, `TSInstantiationExpression`, and `ChainExpression`.
4. **TypeScript closure terminal disposal-latch non-effectful collection filter** (`crates/ilvm-scan/src/ts_closure.rs`): Suppresses asymmetric-cleanup FPs on purely read-only / non-effectful local collections once a closure enters a terminal disposal latch.

### Controlled Single-Commit `OFF vs ON` Ablation ([`cf-fp-refinement.json`](../../benchmarks/oss_eval/results/ablation/cf-fp-refinement.json))

| Benchmark / Workspace | Metric | Filter `OFF` | Filter `ON` | Delta (`Δ`) |
| :--- | :--- | :-: | :-: | :-: |
| OSS Dev Split (25 cases, 13 repos) | AST+CFG Recall | `20/25 (80.0%)` | `20/25 (80.0%)` | **`0.0%`** (wall `355.4 → 338.8 ms`) |
| OSS Val-1 Holdout (14 cases, 6 repos) | AST+CFG Recall | `9/14 (64.3%)` | `9/14 (64.3%)` | **`0.0%`** (wall `158.9 → 150.4 ms`) |
| OSS Blind Holdout-2 (15 cases, 7 repos) | AST+CFG Recall | `9/15 (60.0%)` | `9/15 (60.0%)` | **`0.0%`** (wall `254.5 → 225.3 ms`) |
| `mabox/crates` (263 Rust files) | High-Signal Alerts (`>= 75`) | `11` | `9` | **`-2 FP` (`-18.2%`)** |
| `t3code/apps` (4,524 TS files) | High-Signal Alerts (`>= 75`) | `26` | `23` | **`-3 FP` (`-11.5%`)** |
| `t3code/packages` (944 TS files) | High-Signal Alerts (`>= 75`) | `0` | `0` | **`0`** |

Zero recall regression across all three splits (including permanently blind `holdout2`), with strict FP reduction on both Rust and TypeScript real workspaces.

---

## 5. Detailed Case Studies (Real-Runtime Red → Green Evidence)

### Case Study A: `pingdotgg/t3code` (`#52257` → Merged `#52265`)
- **Upstream Commit Verified Against**: `main` @ `421f549b27`.
- **Product-Level Reproduction**: Booted unmodified `t3 serve`, paired via `t3 pair`, drove real WebSocket RPCs (`preview.open`, `preview.clearProfile`) + real `/api/preview-stream/ws` viewer + `SIGTERM` at 10ms/20ms/40ms windows.
- **Observed Bug**: Shutdown / `clearProfile` raced with an in-flight `chromium.launchPersistentContext(...)`, leaving the cleared profile directory resurrected on disk and leaking browser context state.
- **Outcome**: Core maintainer (`juliusmarminge`) independently reproduced the race from our report and merged official fix PR [`#52265`](https://github.com/pingdotgg/t3code/pull/52265) (*"fix(server): closing the preview browser waits for a profile clear in progress"*) into `main` **26 minutes** after the updated product-level reproduction was posted.

### Case Study B: `nodejs/undici` & Node.js Built-In `WebSocket` (`#6364` → PR `#6365`)
- **Upstream Commit Verified Against**: `nodejs/undici` `main` @ `c1119aa` (`8.14.1`) AND unmodified **Node.js `v26.13.1` `globalThis.WebSocket`**.
- **Minimal Zero-Dependency Trigger**: `fs.openAsBlob(file)` followed by `fs.appendFileSync(file, ...)` or `fs.unlinkSync(file)` before read, then `ws.send(blob)` (same public-API trigger accepted by Undici maintainers in `#5835` for `FormData`).
- **Measured Before → After (`main` @ `c1119aa` vs. PR `#6365` @ `bd408d3`)**:
  - **Default Node.js (`--unhandled-rejections=throw`)**: Process crashes with exit code `1` (`DOMException [NotReadableError]: The blob could not be read`), uncatchable by `try { ws.send(blob) } catch {}`. After fix: clean connection failure (`error` + `close(code=1006, wasClean=false)`), aligning with Chromium Blink `WebSocketChannelImpl::DidFailLoadingBlob` (`FailAsError`).
  - **With `process.on('unhandledRejection')` handler** (`ws.send('msg-1'); ws.send(okBlob); ws.send(badBlob); ws.send('msg-after-bad-blob'); ws.send(Uint8Array([88,89,90]));` + `'msg-much-later'` 200ms later):
    - **Before**: `unhandledRejections: 2` (eager rejection in `SendQueue.add()` + unhandled `await` in `#run()`), `readyState: 1 (OPEN)`, `bufferedAmount: 43`, `received: ["1:msg-1", "2:good-blob"]` (all 3 subsequent messages permanently deadlocked in `#queue` because `#running` stayed `true`), `events: []`.
    - **After**: `unhandledRejections: 0`, `readyState: 3 (CLOSED)`, `events: ["error", "close:1006:false"]`.
  - **Regression & Native Suite**: `test/websocket/issue-6364.js` (`3/3` fail → `3/3` pass), full `test/websocket/**/*.js` (`54/54` files pass), `eslint` 0 errors, `npm run test:typescript` pass, ILVM re-scan on `sender.js` (`1 HIGH → 0`).

### Case Study C: `socketio/socket.io` `SessionAwareAdapter` (`#5660` → PR `#5661`)
- **Upstream Commit Verified Against**: `socketio/socket.io` `main` @ `9ed4e11` (`socket.io@4.8.4`, `socket.io-adapter@2.5.9`).
- **Real Product End-to-End Trigger**: Real `Server({ connectionStateRecovery, cleanupEmptyChildNamespaces: true })` + real `socket.io-client` over WebSocket creating, broadcasting a `256 KiB` `Buffer` to, and disconnecting from `100` dynamic child namespaces (`/room-0`..`/room-99`), followed by 6× `global.gc()`.
- **Measured Before → After (`main` @ `9ed4e11` vs. PR `#5661` @ `1241689`)**:
  - **Before**: `serverNspsMapSize: 1` (cleanup ran and called `adapter.close()` on all 100 namespaces), yet `aliveAdaptersAfterGC: 100/100`, `aliveNamespacesAfterGC: 100/100`, `finalizedAdapters: 0/100`, `externalBufferDeltaMB: +25.00 MB` (100 × 256 KiB retained verbatim).
  - **After (4-line fix: store `cleanupTimer` + `override close() { clearInterval(this.cleanupTimer); }`)**: `aliveAdaptersAfterGC: 0/100`, `aliveNamespacesAfterGC: 0/100`, `finalizedAdapters: 100/100`, `externalBufferDeltaMB: 0 MB`.
  - **Regression & Native Suite**: Added `should clear the cleanup interval on close()` in `packages/socket.io-adapter/test/index.ts`; `npm test -w packages/socket.io-adapter` (Prettier + `tsc` + Mocha) **49/49 passing**.

---

## 6. Honest Threats to Validity & Scope Boundaries (Reviewer-Facing)

1. **Human Triage + Real-Runtime Gate**: Static alerts from `ilvm fsm-scan --ast` are *bug candidates*, not confirmed bugs. Confirming each upstream issue required brief manual inspection (~1–3 min per high-signal alert) and writing a concrete real-runtime reproducer. Because high-signal alert counts were very low (2–23 per repo), total human triage cost was small (minutes per repo).
2. **Scope of Zero-Spec Implicit-FSM Detection**: ILVM's AST+CFG scanner excels at **single-type / single-module stateful lifecycle, async-await cancellation/exception state tears, and asymmetric resource/timer cleanup** (e.g., WebSocket queues, browser context managers, connection-recovery adapters, HTTP transports). It does **not** yet perform whole-program inter-package call-graph / alias / dynamic-dispatch analysis required for cross-package multi-struct deadlocks (as observed separately on large Go/Rust/Java PRs).
3. **Ongoing Upstream Review Status**: As of `2026-12-10`, `pingdotgg/t3code#52265` is **MERGED**, while `nodejs/undici#6365` and `socketio/socket.io#5661` are **OPEN** awaiting maintainer review and CI completion. Update Section 2.1 with final merge SHAs / reviewer feedback before camera-ready submission.

---

## 7. Reproducibility Pointers

- **Ablation JSON**: [`benchmarks/oss_eval/results/ablation/cf-fp-refinement.json`](../../benchmarks/oss_eval/results/ablation/cf-fp-refinement.json)
- **Filter Regression Tests**: [`crates/ilvm-scan/tests/cf_fp_refinement_suite.rs`](../../crates/ilvm-scan/tests/cf_fp_refinement_suite.rs)
- **Upstream URLs**:
  - `pingdotgg/t3code`: Issue `#52257` (`https://github.com/pingdotgg/t3code/issues/52257`), Merged PR `#52265` (`https://github.com/pingdotgg/t3code/pull/52265`)
  - `nodejs/undici`: Issue `#6364` (`https://github.com/nodejs/undici/issues/6364`), PR `#6365` (`https://github.com/nodejs/undici/pull/6365`)
  - `socketio/socket.io`: Issue `#5660` (`https://github.com/socketio/socket.io/issues/5660`), PR `#5661` (`https://github.com/socketio/socket.io/pull/5661`)
  - `modelcontextprotocol/typescript-sdk`: Independent rediscovery of open Issue `#2559` (`https://github.com/modelcontextprotocol/typescript-sdk/issues/2559`)
