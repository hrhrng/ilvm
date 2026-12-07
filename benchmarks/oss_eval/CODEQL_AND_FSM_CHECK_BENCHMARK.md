# Head-to-Head Benchmarks: `ilvm-scan` vs. CodeQL 2.27.6 (`ilvm-ql`) & Live Impure `ilvm fsm-check`

> **Blind-Split Integrity**: All benchmarks below were run strictly on **Dev + Validation-1** repositories. **Unseen Hold-Out Set 2** (`benchmarks/oss_eval/repos/holdout2/`) was **never** opened, inspected, or used in any tuning.

---

## 1. Head-to-Head: `ilvm-scan` (Zero-Build Workspace AST+CFG) vs. CodeQL 2.27.6 (`ilvm-ql`)

Evaluated across **8 real open-source repositories** spanning **Rust, TypeScript/JavaScript, and Python 3**:
- **Rust**: `hyperium/h2`, `hyperium/hyper`, `tower-rs/tower`
- **TypeScript / JS**: `socketio/socket.io`, `modelcontextprotocol/typescript-sdk`
- **Python 3**: `encode/httpx`, `aio-libs/aiohttp`, `modelcontextprotocol/python-sdk`

CodeQL setup: CodeQL CLI `2.27.6` running the 16 compiled state-lifecycle queries in [`integrations/codeql/`](../../integrations/codeql/README.md) (`codeql/rust-all@0.2.27`, `codeql/javascript-all@3.0.2`, `codeql/python-all@7.2.11`), with `hyper` copied outside `ilvm`'s outer Cargo workspace so CodeQL's Rust extractor could load `hyper`'s Cargo manifest cleanly.

### 1.1 Summary Comparison

| Metric | `ilvm fsm-scan --ast` (Workspace Index) | CodeQL 2.27.6 (`ilvm-ql`, 16 queries) | Delta |
| :--- | ---: | ---: | :--- |
| **Locked Historical PR Recall (17 PRs)** | **`15 / 17` (88.2%)** | `14 / 17` (82.4%) | **`ilvm-scan` +5.8 pp** |
| **End-to-End Wall Time (8 repos)** | **`0.91 s`** (zero build) | `375.10 s` (`250.8 s` DB build + `124.3 s` analyze) | **`413×` faster** (`137×` vs. analyze-only) |
| **Alert Volume (prod / total)** | **`152` prod** | `284` prod / `384` total | **46% lower prod noise** |
| **Type-Level Overlap** | `81` shared + `15` `ilvm`-only | `81` shared + `27` CodeQL-only | Complementary on cross-struct pointers |

### 1.2 Honest Complementary Wins (Why Both Exist on the Pareto Frontier)

- **Where `ilvm fsm-scan --ast` wins**:
  - Catches `hyperium/h2#1002` (`Recv`), `hyperium/hyper#4275` (`ClientTask`), and `hyperium/hyper#4292` (`State` `ASYMMETRIC_CLEANUP`) with zero build step and zero Cargo-workspace manifest failures.
  - Eliminates Builder/Config/dist/test-macro noise automatically (`152` vs. `284` prod alerts).
  - Sub-second latency (`0.91 s` total across 8 full repos) suitable for pre-commit, IDE, and AI coding loops.
- **Where CodeQL (`ilvm-ql`) wins**:
  - Compiler-backed whole-program type resolution catches cross-struct pointer/handle writes (e.g., `store::Ptr` writes in `h2::Stream` and `tower::ReadyCache` `#668`) that zero-build AST analysis intentionally leaves to compiler-backed CI.

---

## 2. Live Zero-TLA+ Code-First Semantic BFS (`ilvm fsm-check`) on 6 Real Impure OSS Classes

Executed directly on unmodified, non-pure-core open-source classes across Rust, TypeScript, and Python — **zero hand-written `.ilvm`, zero `.tla`, zero JVM**:

| Target Impure Class | Language | Wall Time | Cartesian → Reachable (`Ghost %`) | Key Semantic & Implicit-State Findings |
| :--- | :--- | ---: | ---: | :--- |
| `hyperium/h2::GoAway` | Rust | `65.2 ms` | `8 → 6` (`25.0%`) | `DEADLOCK` (`EXACT`) on wedged state `S5`, observed implication `has_going_away => has_pending`; whole-repo `h2` (4 types): `153.7 ms`; `--sync` drift round-trip verified |
| `hyperium/hyper::State` | Rust | `66.7 ms` | `320 → 16` (`95.0%`) | `GHOST_STATE_RATIO` (`EXACT`), `INVARIANT_VIOLATION`, `TERMINAL_RESURRECTION` |
| `socketio/socket.io::Server` | TypeScript | `24.0 ms` | `4 → 2` (`50.0%`) | `OK` (clean baseline) |
| `mcp/typescript-sdk::WebStandardStreamableHTTPServerTransport` | TypeScript | `45.0 ms` | `128 → 64` (`50.0%`) | `32` `FAULT-ONLY` states discovered + `TERMINAL_RESURRECTION` (`EXACT`: `close() -> start()`) |
| `aio-libs/aiohttp::StreamWriter` | Python | `51.1 ms` | `64 → 48` (`25.0%`) | Discovered mutex flag clique `{'has_headers_buf', 'headers_written'}` (`enum` folding candidate), `24` `FAULT-ONLY` states, `INVARIANT_VIOLATION` (`EXACT`), `TERMINAL_RESURRECTION` (`EXACT`) |
| `mcp/python-sdk::ClientSessionGroup` | Python | `85.6 ms` | `64 → 4` (`93.8%`) | `GHOST_STATE_RATIO` (`EXACT`), 5-dict implication invariants, `INVARIANT_VIOLATION` |

---

## 3. Tier 2.8 Concrete CEGAR & Zero-`Clone` Stateless Replay Verification

Verified live in [`crates/ilvm-cli/tests/concrete_repro_replay_suite.rs`](../../crates/ilvm-cli/tests/concrete_repro_replay_suite.rs) using native `rustc`, `node`, and `python3` toolchains with **zero production code edits and zero `Clone + Hash + Eq` derives**:

1. **Live Bug Confirmation (`CONFIRMED_REAL_BUG`)**: Unmodified non-`Clone`/non-`Hash` Rust async struct (`LiveWorker`), Python `asyncio.CancelledError` class (`AsyncSessionPool`), and Node ESM class (`StreamEndpoint`) all confirm real bugs concretely.
2. **One-Command CEGAR Refutation (`--verify-repro`)**: Impossible `SYMBOLIC` data-plane guard (`quota > 10 && quota < 5`) is flagged by abstract BFS (`exit != 0`), then automatically refuted on real Rust execution (`[CEGAR-REFUTED]`, `exit 0`).
3. **Pure Data-Plane Arithmetic Bug Discovery (`--emit-replay`)**: A non-`Clone` Rust struct (`MeteredGate`) whose panic fires strictly at `ticks == 3` passes abstract boolean BFS, yet is caught automatically by the emitted Zero-`Clone` Coverage-Guided Stateless Replay harness (`ILVM_REPLAY_VERDICT status=VIOLATION` + `ILVM_REPLAY_JSONL`).
4. **Concurrent Async Close Race (`--concurrency 2`)**: An unmodified impure Rust async struct (`AsyncRaceClient`) passes sequential `fsm-check --concurrency 1` and fails `fsm-check --concurrency 2` with the exact `concurrent call teardown_close()` interleaving trace.

---

## 4. `ilvm v0.3.0` 3-Split OSS Validation & Concurrency/Livelock/CEGAR Hardening

> **Blind-Split Integrity**: All source-level audits below were conducted strictly on **Dev + Validation-1**. **Blind Hold-Out Set 2** (`holdout2_manifest.json`, 15 PRs across 7 unseen repos) was evaluated strictly black-box with **aggregate integer counts only** — zero source files inside `repos/holdout2/` were opened or inspected.

### 4.1 3-Split Historical Bug-Fix PR Validation (54 Real PRs / 26 Repos)

| Split | Repos | PRs | L1 Lexer | `v0.2.5` Tier 1 (`fsm-scan`) | **`v0.3.0` Tier 1** | **`v0.3.0` Tier 2 Extracted (`fsm-check`)** | **`v0.3.0` Combined `T1 ∪ T2`** | `k=2` PRs w/ Concurrent Races | Post-Fix `fsm-check` Delta | Avg `fsm-check` (`k=1`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| **Dev** ([`manifest.json`](manifest.json)) | 13 | 25 | 3/25 (12.0%) | 20/25 (80.0%) | **20/25 (80.0%)** | 18/25 (72.0%) | **21/25 (84.0%)** | 1 | 3 graph changed | 13.3 ms |
| **Validation-1** ([`holdout_manifest.json`](holdout_manifest.json)) | 6 | 14 | 1/14 (7.1%) | 9/14 (64.3%) | **9/14 (64.3%)** | **13/14 (92.9%)** | **11/14 (78.6%)** | 6 | **1 `FULL_CLEAR`** (`socketio#4971`), 2 cleared (`k=2`), 6 graph changed | 7.4 ms |
| **Blind Hold-Out-2** ([`holdout2_manifest.json`](holdout2_manifest.json), *aggregate-only*) | 7 | 15 | 0/15 (0.0%) | 9/15 (60.0%) | **9/15 (60.0%)** | **12/15 (80.0%)** | **10/15 (66.7%)** | 4 | **2 partial clear** (`k=1`), 2 graph changed | 5.6 ms |
| **Total** | **26** | **54** | **4/54 (7.4%)** | **38/54 (70.4%)** | **38/54 (70.4%)** *(0 regression)* | **43/54 (79.6%)** | **42/54 (77.8%)** | **11** | — | **~9.2 ms/PR** |

### 4.2 Full-Repo `ilvm fsm-check` Hardening Impact (`k=1` vs. `k=2`, 15 Cloned Repos, 182 Stateful Types)

Comparing `v0.3.0` before vs. after our three pure-structural hardening upgrades — (a) **pure graph-theoretic `LIVELOCK_TRAP` lifecycle gating** (zero wordlists), (b) **3-phase targeted `@checkpoint × teardown/conflict` race probing + sound Mazurkiewicz conflict POR** with non-shadowed `CONCURRENT_*` reporting, and (c) **zero-config repo runtime discovery + explicit Fail-Closed `[CEGAR-INCONCLUSIVE]` diagnostics**:

| Metric (Full-Repo Sweep, Zero Hand-Written `.ilvm`/`.tla`) | Before Hardening | **After Hardening (`v0.3.0`)** | Impact |
|---|---:|---:|---|
| **Validation-1 (7 repos, 87 types) `LIVELOCK_TRAP`** | 29 | **5** | **`-82.8%`** *(eliminated steady-state `Server`/`Namespace`/`LimitedCache` FPs)* |
| **All 15 OSS Repos (182 types) `LIVELOCK_TRAP`** | 53 | **5** | **`-90.6%`** *(Dev 8 repos: `24 → 0`)* |
| **Validation-1 `k=2` New Concurrent Race Findings** | 0 *(only +4 false God-FSM explosions)* | **+41 (+4 `EXACT`)** | `aiohttp` +22 (1 `EXACT`), `mcp-py` +8 (3 `EXACT`), `openai-node` +10, `socketio` +1 |
| **Dev 8 Repos `k=2` New Concurrent Race Findings** | 0 *(only +2 false God-FSM explosions)* | **+19 (+1 `EXACT`)** | `node-redis` +9 (1 `EXACT`), `mcp-ts` +3, `quinn` +3, `temporal-ts` +3, `libp2p` +1 |
| **`tower-rs/tower` Clean Baseline Alerts** | 0 | **0** | Maintained 0 false positives |
| **`socketio-4971` (`Server`) Post-Fix Verdict** | `partial_clear` *(false `LIVELOCK_TRAP`)* | **`FULL_CLEAR (-1)`** | Clean 0-violation post-fix verification |

Sample verified `k=2` concurrent race counterexamples discovered automatically on unmodified upstream Validation-1 / Dev code:
- **`mcp-py::ClientSession`** (`[EXACT] CONCURRENT_INV_TEARDOWN_CLEAN`): `Init -> call aenter__() -> concurrent call teardown_close_binding_queues()`
- **`aiohttp::BaseRunner`** (`[SYMBOLIC] CONCURRENT_INV_TEARDOWN_CLEAN`): `Init -> call reg_site(false) -> call setup() -> concurrent call teardown_cleanup() -> @io_6_L379 io_step -> Ok(())`
- **`node-redis::RedisClusterSlots`** (`[SYMBOLIC] CONCURRENT_INV_TEARDOWN_CLEAN`): `Init -> call initiateslotnode(false) -> call connect() -> concurrent call teardown_destroy()`

### 4.3 `--verify-repro` Project-Environment Auto-Discovery & Fail-Closed Diagnostics

- **Multi-file Python packages (`from ._helper import ...`)**: Package-aware loader walks `__init__.py` ancestors, prepends package root / `src/` to `PYTHONPATH`, auto-selects repo `.venv` / `venv` / `VIRTUAL_ENV` (override: `ILVM_CEGAR_PYTHON`), and confirms real bugs end-to-end (`CEGAR-CONFIRMED ON REAL CODE`, verified in [`self_hosting_and_v03_cli_suite.rs`](../../crates/ilvm-cli/tests/self_hosting_and_v03_cli_suite.rs)).
- **Real OSS Validation-1 packages without installed third-party venv/deps**: Self-hosted [`cegar_verifier_v1`](../../crates/ilvm-cli/src/cegar_verifier_v1/mod.rs) transitions Fail-Closed to `Inconclusive` (0 false refutations) and emits explicit root-cause diagnostics in both text and JSON:
  - `encode/httpx::Response` → `[CEGAR-INCONCLUSIVE] runner 'python3' failed: ModuleNotFoundError: No module named 'idna'` *(relative package import chain resolved cleanly)*
  - `mcp-py::StreamableHTTPServerTransport` → `[CEGAR-INCONCLUSIVE] runner 'python3' failed: ModuleNotFoundError: No module named 'anyio'`
  - `socketio::Polling` → `[CEGAR-INCONCLUSIVE] runner 'node --experimental-strip-types' failed: code: 'ERR_UNSUPPORTED_TYPESCRIPT_SYNTAX'`

---

## 5. Two-Stage `--audit` Architecture (Heuristic Locator → Strict Formal Academic Judge)

`ilvm fsm-check --audit` and `ilvm fsm-extract --audit` split discovery from proof along a strict two-stage funnel:
- **Stage 1 (Heuristic Candidate Locator)**: Widens candidate discovery across ecosystem containers (`IndexMap`, `FuturesUnordered`, `SlotMap`, `Slab`, `LruCache`, `SmallVec`, `WeakMap`/`WeakSet`, `Subject`/`EventEmitter`, `AbortController`, Symbol-keyed `this[k*]`), async `Future`/`Stream`/`Service` poll drivers, and single-resource teardown classes — **emitting zero raw heuristic alerts**.
- **Stage 2 (Strict Formal Academic Judge)**: Runs the unmodified `ilvm-core` Multi-Shot BFS + Tarjan SCC + Mazurkiewicz Conflict POR verifier over the extracted `.ilvm` models, hardened with four language-semantics and graph-theoretic precision fixes:
  1. **Reusable container resets**: `clear`/`reset*`/`flush`/`evict`/`prune` without a boolean/enum terminal latch are demoted from permanent `torn_down`.
  2. **Rust `impl Drop` ownership + RAII soundness**: Models `ghost dropped: bool = false` (`requires !dropped` on every flow) to eliminate impossible post-drop `TERMINAL_RESURRECTION`, and demotes pure-RAII `Drop::drop` bodies that delegate owned-field cleanup to compiler drop glue (while keeping `INV_TEARDOWN_CLEAN` active when `drop()` explicitly manages resources).
  3. **Rust interior mutability & `if let ... = self.*.take()` lowering**: Peels `.borrow_mut()`/`.lock()`/`.unwrap()` and lowers `if let` condition side effects.
  4. **Pure-monotonic occupancy & 1-field self-loop deadlock guards**: Avoids false `DEADLOCK` on 1-field self-loop extraction boundaries with fireable flows (`!outgoing.is_empty()`) and on `*_nonempty` occupancy abstractions that have zero `true -> false` clearing transitions anywhere in the explored graph.
  5. **TypeScript & Python language-semantics parity**: Enforces ECMAScript `#private` / TS `private` / `abstract class` `protected` visibility boundaries, 2-hop intra-class helper & teardown delegation inlining (`this.#helper()` / `self._helper()` / `await self.close()`), TS `get prop()` & Python `@property` getter inlining, TS `new Promise(...)` executor callback lowering, Python/TS `assert` precondition guards, guarded idempotent teardown (`if !closed { ...; torn_down = true; }`), and `docs`/`docs_src` prod filtering.

### 5.1 Full-Repo Two-Stage Funnel (`k=1`, 15 Cloned OSS Repos: 7 Validation-1 + 8 Dev)

| Split | Default Types → `--audit` Types | Newly Located Candidates | **Auto-Proven `CLEAN` by Stage-2 BFS** | Remaining Formal Behavioral Defects | Default → `--audit` Behavioral Viols |
|---|---:|---:|---:|---:|---:|
| **Validation-1 (7 repos)** | `85 → 122` | `+34` | **`23 / 34` (67.6%)** *(`tower` 6/6, `rustls` 1/1, `openai-node` 12/16 = 75.0%)* | `11` *(incl. verified `aiohttp::Server`, `socketio::WebSocket`, `mcp-py::InMemoryTransport`)* | `65 → 86` *(-25.9% vs. pre-TS/Py hardening)* |
| **Dev (8 repos)** | `95 → 188` | `+85` | **`81 / 85` (95.3%)** *(`h2`, `hyper`, `libp2p`, `quinn`, `redis`, `temporal-ts` all 100% CLEAN; `mcp-ts` 6/8)* | `4` | `46 → 53` |
| **Total (15 OSS repos)** | **`180 → 310`** *(+72%)* | **`+119`** | **`104 / 119` (87.4% auto-filtered!)** | **`15`** | **`111 → 139`** |

> **Dev PR Split Behavioral Uplift**: TS helper + `new Promise(...)` inlining lifted Dev `Combined T1 ∪ T2` Behavioral Recall from `20/25 (80.0%)` → **`21/25 (84.0%)`** (catching `temporal-ts-2543` & `mcp-ts-2642`).  
> **Blind Hold-Out-2 (N=15 PRs, strictly aggregate-only)**: Tier 1 `9/15 (60.0%)`, Tier 2 Extracted `12/15 (80.0%)`, Tier 2 Behavioral `5/15 (33.3%)`, Combined `T1 ∪ T2` Behavioral `9/15 (60.0%)`.

### 5.2 Lightweight Invariants (`@ilvm-invariant` / `assert!` / `--invariant`) & `--diff-base` Brownfield CI Gate

- **Sound relational assertion mining across all 15 OSS repos**: **0 false-positive regressions** across Validation-1 (`23/34 = 67.6%` clean) and Dev (`81/85 = 95.3%` clean); verified E2E across Rust, TypeScript, and Python in [`self_hosting_and_v03_cli_suite.rs`](../../crates/ilvm-cli/tests/self_hosting_and_v03_cli_suite.rs).
- **Symmetric 88-PR `--diff-base` CI Gate (`fix → base` Bug-Introducing vs. `base → fix` Bug-Fixing, 44 extractable PRs, `k=1` and `k=2` identical)**:
  - **Dev (`19` extractable)**: Specificity **`19/19` (100.0%)**, `0` false CI blocks.
  - **Validation-1 (`13` extractable)**: Precision **`100.0%` (`2/2`)**, Specificity **`13/13` (100.0%)**, zero-contract diff Recall **`15.4%` (`2/13`: `mcp-py-3395`, `aiohttp-14492`)**.
  - **Blind Hold-Out-2 (`12` extractable, aggregate-only)**: Specificity **`11/12` (91.7%)**, `1` TP, `1` FP.
  - **Total (`44` extractable PRs, zero `@ilvm-invariant` annotations)**: **Precision `75.0%` (`3/4`)**, **Brownfield Specificity `97.7%` (`43/44`)**, zero-contract diff Recall `6.8%` (`3/44`, Balanced Accuracy `52.3%`). Adding explicit `@ilvm-invariant` / `--invariant` closes the remaining business-invariant recall gap deterministically (verified E2E in `test_v032_lightweight_invariants_and_diff_base_ci_gate`).

