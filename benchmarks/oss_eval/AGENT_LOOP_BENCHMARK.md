# ILVM `FAULT_BROKEN_INVARIANT` & Agent Closed-Loop Benchmark

> **Blind-Split Integrity**: All source inspection, precision audits, and Agent Closed-Loop annotations were conducted strictly on **Dev + Validation-1**. **Blind Hold-Out-2** (`holdout2_manifest.json`, 15 PRs / 7 unseen repos) was evaluated strictly black-box with **aggregate integer counts only** in Zero-Spec mode — zero files inside `repos/holdout2/` or `holdout2_manifest.json` were read, inspected, or annotated.

Reproduce every number below with one command:

```bash
python3 benchmarks/oss_eval/agent_loop_eval.py
```

Raw JSON results: [`results/agent_loop_eval.json`](results/agent_loop_eval.json).

---

## 1. Engine Upgrades Evaluated (100% Zero-Wordlist, Alpha-Invariant, Fail-Closed)

1. **Hardened Happy-Path Self-Consistency Oracle (`GraphLintKind::FaultBrokenInvariant`)**:
   - Distinguishes `ExecControl::ReturnedErr` from `ReturnOk` in `ilvm-core/src/checker.rs`, separating sequential normal-completion `happy_states` from fault (`Rejected`/`Ambiguous`/`Cancel`), early error return (`ReturnErr`), and `k=2` concurrent interleaving paths.
   - **Purely semantic Silent-State-Tear filter** (zero identifier wordlists, 100% alpha-invariant): flags a relational invariant (`A => B`, `A => !B`, `s.len() <= 1`) that holds non-vacuously on 100% of `happy_states` yet is violated on an adversarial/error/cancel/concurrent Idle state **only when** the violating state is neither torn-down/dropped nor explicitly marked by another field entering a fault-only error value (e.g., `failed = true`, `compress_cancelled = true`, `phase = NeedsReconcile`).
   - Integrated directly into `analyze_state_graph` (`ilvm fsm-check` and `ilvm fsm-check --diff-base`), respecting proven Strong-Fairness cancel-recovery (`LIVE_CANCEL_RECOVERY_*`).
2. **Strong-Fairness Liveness Candidate Mining (`--suggest-invariants` -> `@ilvm-eventually`)**:
   - Strictly advisory `LOCK_CANDIDATE`s (never auto-blocking CI) now mine both safety relations (`@ilvm-invariant`) and SF-proven resettable/drainable liveness contracts (`@ilvm-eventually: <f> ~> !<f>`).
   - Single-pass bounded mutant exploration fixes multi-minute mutation stalls on large Python classes (`modelcontextprotocol/python-sdk` `--suggest-invariants`: `>120s` hang → **`495 ms`**; all 15 Dev+Val-1 OSS repos combined: **`3.35s`**).
3. **POR-Sound Liveness & Hoare Idle-Boundary Semantics + Language-Semantics Precision**:
   - `graph_lint.rs` evaluates Streett SF `eventually` liveness on the complete unpruned Phase-1 sequential graph (preventing `k=2` conflict-POR pruning/truncation from dropping or falsifying user `@ilvm-eventually` checks) and checks code-first `@ilvm-invariant` class contracts at observable `Idle` boundaries.
   - Extractor precision: JS/TS `try/catch` covers rejections/aborts (`RedisClusterSlots`), JS `async *` generators are not eagerly inlined (`openai-node::ResultCollection`), Go `if err != nil` runs identically on context cancellation, bounded `inline_helper_stmts` eliminates 56k-line IR blowup (`mcp-py::StreamableHTTPServerTransport`), and empty `if` bodies no longer consume `ExtCondBinder` slots (`MultipartReader`).
4. **Algebraic ADT Implicit-State Elimination (`adt_refactors` inside `--suggest-invariants`, zero new CLI flags)**:
   - Computes exact equivalence classes and connected constraint clusters (`Mutex` + `Implies`) directly over the BFS reachable state graph (`all_states` and `happy_states`) to synthesize provably ghost-state-eliminating algebraic type foldings (`ADT_BUNDLE`, `ADT_NEST`, `ADT_MUTEX_ENUM`, `ADT_LIFECYCLE_ENUM`) with exact `Cartesian -> Reachable` state counts and idiomatic skeletons for Rust, TypeScript, Python, Go, and Java.
   - Flags `ELIMINATES_FAULT_TEAR` when bundling fields that are coupled on 100% of `happy_states` yet torn on fault/error paths makes the tear unrepresentable at compile time.

---

## 2. Suite 1 — Retrospective 54 Real Historical OSS PRs (Symmetric `--diff-base`)

Symmetric evaluation across all 44 extractable historical PRs (`fix → base` Bug-Introducing TP vs. `base → fix` Bug-Fixing FP):

| Split (Extractable / Total) | Tier A: Zero-Spec `k=1` (v0.4.0) | Tier B: Zero-Spec `k=2` (`+FAULT_BROKEN`) | Tier C: Dev+Val-1 1-Click Auto-Lock (`--suggest-invariants`, 0 manual authoring) |
|---|---:|---:|---:|
| **Dev** (`19 / 25`) | `0/19` (0.0% Rec), `0` FP (`100%` Spec) | `0/19` (0.0% Rec), `0` FP (`100%` Spec) | `0/19` (0.0% Rec), `0` FP (`100%` Spec) |
| **Validation-1** (`13 / 14`) | `2/13` (15.4% Rec), `0` FP (`100%` Spec) | **`3/13` (23.1% Rec)**, `0` FP (`100%` Spec) | **`4/13` (30.8% Rec, 2×)**, `0` FP (`100%` Spec) |
| **Dev + Validation-1** (`32 / 39`) | `2/32` (6.3% Rec), `0` FP (`100%` Spec) | **`3/32` (9.4% Rec)**, `0` FP (`100%` Spec) | **`4/32` (12.5% Rec, 2×)**, `0` FP (`100%` Spec), avg `2.12` lines |
| **Blind Hold-Out-2** (`12 / 15`, *aggregate-only*) | `1/12` (8.3% Rec), `1` FP (`91.7%` Spec) | `1/12` (8.3% Rec), `1` FP (`91.7%` Spec, `0` new FP) | *Untouched (blind split)* |
| **All 54 PRs Total** (`44 / 54`) | `3/44` (6.8% Rec), `1` FP (`97.7%` Spec, `75.0%` Prec) | **`4/44` (9.1% Rec, +2.3 pp)**, `1` FP (`97.7%` Spec, **`80.0%` Prec**) | *See Dev+Val-1 above* |

### Honest Ceiling Decomposition on the 32 Extractable Dev + Val-1 Historical PRs
- **`4 / 32` caught** (`100%` Precision, `100%` Specificity):
  - `mcp-py-3395` (`StreamableHTTPServerTransport`): `TERMINAL_RESURRECTION` + 3× `EXACT` `FAULT_BROKEN_INVARIANT`
  - `aiohttp-14492` (`StreamWriter`): `TERMINAL_RESURRECTION` (`EXACT`)
  - `aiohttp-14519` (`StreamWriter`): `CONCURRENT_TERMINAL_RESURRECTION` (`k=2`)
  - `aiohttp-14552` (`StreamWriter`): `LIVENESS_VIOLATION` via 1-click auto-mined `# @ilvm-eventually: chunked ~> !chunked` & `has_compress ~> !has_compress`
- **`13 / 32` provably identical control-plane `.ilvm`**: Data-plane bugs (integer window math `h2-1002`, GC WeakRef `openai-node-2745`, map key/value data `libp2p-6714/6710`, lock-order/packet counters) — outside pure control-plane FSM abstraction (covered by `--emit-replay` / CodeQL).
- **`8 / 32` PR fixes added a brand-new state field absent on `base`**: e.g., `_closed`, `_body_written`, `write_failed`, `has_sender`, `has_pending_result` — field-level diff cannot reference a field before it exists (caught when a `.ilvm` contract is checked in via `--sync`).
- **`7 / 32` modified unmodeled helper/closure/branch details**.

### Whole-Repo Precision Sweep (15 Dev + Validation-1 OSS Repos, 183 Stateful Types)
- Across all **183** extracted stateful types in 15 real OSS repos (`k=1`), `FAULT_BROKEN_INVARIANT` emitted only **4 types / 6 alerts** (**`0` alerts across all 8 Dev repos + `httpx` + `openai-node` + `rustls` + `socketio` + `tower`**), surfacing real upstream partial-init fault tears including **`aiohttp::WebSocketResponse::prepare`** (`has_loop => has_reader`), **`mcp-py::Client::__aenter__`** (`entered => has_exit_stack`), and **`mcp-py::StreamableHTTPServerTransport`**.

---

## 3. Suite 2 — Prospective AI-Agent Coding Loop on Real OSS Classes (5 Languages)

Evaluates **20 realistic 1–3 line regression PRs** + **20 clean-refactor negative-control PRs** (`40` total symmetric `--diff-base` checks) across real unmodified OSS classes (`quinn`, `rustls`, `libp2p`, `codex-rs`, `node-redis`, `playwright`, `aiohttp`, `mcp-python-sdk`, `kubernetes/kubernetes` Kubelet & Scheduler core, Java `ConnectionPool`):

| Tier | Recall (`TP / 20`) | Specificity (`Clean / 20`) | Precision | Balanced Accuracy | Avg Latency |
|---|---:|---:|---:|---:|---:|
| **Tier A: Zero-Spec `k=1` (pre-`FAULT_BROKEN`)** | `4 / 20` (**20.0%**) | `20 / 20` (**100.0%**) | **100.0%** | **60.0%** | `52.2 ms` |
| **Tier B1: Zero-Spec `k=1` (`+FAULT_BROKEN_INVARIANT`)** | `7 / 20` (**35.0%**, **+15.0 pp**) | `20 / 20` (**100.0%**) | **100.0%** | **67.5%** | `52.2 ms` |
| **Tier B2: Zero-Spec `k=2` (`+FAULT_BROKEN_INVARIANT`)** | `11 / 20` (**55.0%**, **+35.0 pp**) | `20 / 20` (**100.0%**) | **100.0%** | **77.5%** | `318.8 ms` |
| **Tier C: Agent Closed-Loop (`--suggest-invariants` → 1.0 line `@ilvm-invariant`/`@ilvm-eventually` → `--diff-base`)** | **`18 / 20` (90.0%, `+70.0 pp` / `4.5×`)** | **`20 / 20` (100.0%, `0` FP)** | **100.0%** | **95.0%** | `331.1 ms` |

- **Origin of Winning 1-Line Contracts**: **`17 / 20` (85.0%)** auto-mined verbatim by `ilvm fsm-check --suggest-invariants` (`AUTO_MINED`), `3 / 20` authored from `available_fields` (`AGENT_GUIDED`), average **`1.0` comment line per class**.
- **2 Honest Misses (`S2-11`, `S2-15`)**:
  - `S2-11-playwright-watcher-ready`: `_stopWatcher()` lives inside a returned JS arrow-function disposal closure not lowered as a standalone flow.
  - `S2-15-mcp-py-client-aenter-tear`: `mcp-py::Client::__aexit__` calls `self._exit_stack.__aexit__` without resetting `_entered`/`_exit_stack` attributes on `self`.

---

## 4. Algebraic ADT Implicit-State Folding on Real Unmodified OSS Classes

Running `ilvm fsm-check <file> --suggest-invariants` directly on unmodified upstream classes (zero LLM, purely BFS-proven over reachable Idle states) synthesizes exact algebraic state compressions across all 4 refactor primitives:

| Upstream OSS Class (Lang) | Proposal Kind | Fields Folded | State Compression | Compile-Time Guarantee |
|---|---|---|---|---|
| `mcp-py::StreamableHTTPServerTransport` (Py) | **`ADT_BUNDLE`** | `{has_read_stream, has_read_stream_writer, has_write_stream, has_write_stream_reader}` | `16 -> 2` (**-14 ghost, -87.5%**) | **`ELIMINATES_FAULT_TEAR`** (makes all 6 real upstream partial-init tears unrepresentable) |
| `hyper::proto::h1::conn::State` (Rust) | **`ADT_LIFECYCLE_ENUM`** | `{has_h1_header_read_timeout, has_h1_header_read_timeout_fut, h1_header_read_timeout_running}` | `8 -> 4` (**-4 ghost, -50.0%**) | Collapses 3-field monotonic timeout chain out of 6,144 reachable states into 4-variant Rust `enum` |
| `quinn::State` (Rust) | **`ADT_NEST`**, **`ADT_MUTEX_ENUM`** | `{has_timer, has_timer_deadline}`; `{has_on_handshake_data, has_error}` | `4 -> 3` (**-1 ghost**) each | Structurally eliminates the `quinn#2989` dangling-deadline class via `Option<NestedState>` |
| `aiohttp::WebSocketResponse` (Py) | **`ADT_BUNDLE`**, **`ADT_NEST`** | `{has_loop, has_reader}`; `{has_heartbeat_reset_handle, need_heartbeat_reset}`; `{has_writer, has_parser}` | `4 -> 2` (**-2 ghost**) ×2, `4 -> 3` | **`ELIMINATES_FAULT_TEAR`** on `{has_loop, has_reader}` (`prepare()` tear) |
| `aiohttp::StreamWriter` (Py) | **`ADT_MUTEX_ENUM`** | `{has_headers_buf, headers_written}` | `4 -> 3` (**-1 ghost**) | Replaces two mutually exclusive flags with 3-state `Enum` |
| `node-redis::RedisClusterSlots` (TS) | **`ADT_BUNDLE`** | `{isopen, isready}` | `4 -> 2` (**-2 ghost**) | Atomic `{ isopen, isready } \| undefined` union |
