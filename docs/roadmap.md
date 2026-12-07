# ILVM Roadmap — From Zero-Intrusion FVDD Small Tools to a Verifiable Intent Language

> **Core Strategy**: Build a **single zero-dependency, zero-TLA+/JVM binary** spanning a zero-friction 3-tier ladder — (1) **Structural AST/CFG Lint** (`ilvm fsm-scan --ast`, millisecond zero-build radar across Rust/TS/Python), (2) **Code-First Abstract `.ilvm` Extraction & Semantic Model-Checking Lint** (`ilvm fsm-extract` / `ilvm fsm-check`, projecting **both pure-core and impure I/O** existing code directly into `.ilvm` to catch multi-step deadlocks, terminal-state resurrection, cancel/error tears, and **state-space explosion itself** as a first-class lint), and (3) **Spec-First `.ilvm` Core & Zero-Alloc Codegen** (`ilvm build`) for P0 systems cores. Keep the language core razor-thin (**6 irreducible primitives**), and verify ILVM's own soundness at every stage.

---

## 1. Guiding Principles & Architectural Boundaries

1. **Zero-Friction 3-Tier Lint-to-Codegen Ladder (No TLA+, No Forced Rewrite)**  
   Teams rarely adopt a brand-new specification language or JVM/TLA+ toolchain on day one, but they *will* run a 0.1-second single binary that catches real bugs in existing code immediately:
   - **Tier 1 · Structural Lint (`ilvm fsm-scan --ast`)**: Zero-build cross-file AST + intra-procedural CFG radar catching implicit multi-flag FSMs, asymmetric/missing cleanups, `?`/`throw`/`raise` state tears, and `.await` cancel hazards in ~100 ms.
   - **Tier 2 · Code-First Semantic Model-Checking Lint (`ilvm fsm-extract` / `ilvm fsm-check`)**: Projects existing **pure-core AND non-pure-core (impure I/O)** Rust/TS/Python types directly into clean, human-readable **`.ilvm`** (no `.tla` or JVM needed!) via SLAM-style Predicate/Domain Abstraction, then runs `ilvm-core`'s native pure-Rust BFS to lint **multi-step protocol bugs** (deadlocks, unreachable dead branches, terminal resurrection, multi-step cancel/error tears), **state-space complexity itself** (`STATE_SPACE_EXPLOSION`, `GHOST_STATE_RATIO`), and **Code ⇄ `.ilvm` drift** (`--sync`).
   - **Tier 3 · Optional Spec-First Sanctuary (`ilvm build`)**: For the critical 5–10% P0 cores needing verified multi-language generation or unbounded Lean 4 proofs, refine the extracted `.ilvm` and compile directly to zero-alloc Rust/TS.
2. **State-Space Explosion Is a First-Class Lint Defect (Not a Verifier Failure)**  
   Traditional formal tools treat state explosion as a tool timeout; ILVM inverts it into an architectural complexity gate (state-space analog of cyclomatic complexity):
   - Small reachable state space (e.g., ≤ 256 states) → native BFS exhausts it in milliseconds and reports exact shortest multi-step counterexamples.
   - Oversized reachable state space (`STATE_SPACE_EXPLOSION`) → flags a God FSM that neither humans nor unit tests can cover, forcing orthogonal decomposition.
   - Extreme illegal-state sparsity (`GHOST_STATE_RATIO`, e.g., $2^{16} = 65{,}536$ Cartesian combinations vs. 40 reachable states = 99.94% ghost states) → recommends folding mutually exclusive flags/`Option`s into an explicit `enum`.
3. **Two-Zone Architecture (`Extracted/Verified Core` vs. `Host I/O Shell`)**
   - **Verified Control Plane (P0 cores — either extracted into `.ilvm` or compiled from `.ilvm`)**: Finite discrete control state verified by native BFS/DST/Liveness.
   - **Host I/O Shell (~90–95% of LOC, plus legacy/impure code)**: Storage engines, VMM/container runtimes, FUSE, HTTP/RPC transports, SIMD/GPU data paths. Never forced into a rewrite; **impure I/O calls (`?`, `throw`, `raise`, `.await`) are abstracted directly into `.ilvm`'s native `perform io_step() on { Rejected | Ambiguous }` + `Cancel` non-determinism** so even impure legacy classes get model-checked.
4. **One Pure Core, Three Shell Commit Policies (No Artificial Split)**  
   ILVM emits **zero-dependency pure cores + thin Port interfaces (~30 LOC) + an in-memory reference Port** — never a heavyweight multi-database ORM/Outbox framework. One generated `step(state, input)` serves all three shell commit policies cleanly:
   - **Ephemeral / In-Memory**: 0 disk I/O (vLLM KV-block tables, Ray Plasma/slot pools, online RV monitors).
   - **Batched WAL / Group-Commit** *(TigerBeetle / Raft / FoundationDB style)*: 100k–1M TPS in-memory `step()` amortized into batched `fdatasync` commits — durable *and* ultra-high-throughput.
   - **Per-Step CAS + Outbox**: Single-transaction SQL/KV atomic state + outbox commit for low-frequency control planes (sandbox lifecycle, billing, approvals).
5. **Control-Plane FSM × Native Data-Plane**  
   In low-level systems (`mabox`, Ray Plasma, MinIO, vLLM, Linux kernel control paths), ILVM locks down **protocol & resource-lifecycle correctness at nanosecond cost**; native Rust/C++/CUDA handles zero-copy `mmap`, weak memory barriers (`Acquire/Release`), SIMD, and GPU kernels.
6. **LLVM-Style Language Extensibility (Rust + TypeScript + Python First)**  
   `FlowIR`, the verifier, upgrade lenses, and JSONL trace tools are **100% language-neutral**. Pure-Rust parsers (`syn`, `oxc_parser`, `rustpython-parser`) compile into the single `ilvm` binary with zero external runtimes, while future Go/C/Java adapters stay thin plug-ins.
7. **Two-Ended Convergence & Zero-TLA+ User Experience**
   - [`hrhrng/fvdd-skill`](https://github.com/hrhrng/fvdd-skill): Soft architectural discipline for humans & AI agents.
   - [`hrhrng/ilvm`](https://github.com/hrhrng/ilvm): Hard executable single-binary CI linter, extractor, native model checker, and intent compiler — **users never install TLA+, TLC, or Java**.
   - **Reuse Mature Engines Strategically**: Use `syn` / `oxc_parser` / `rustpython-parser` inside `ilvm`; keep `integrations/codeql/` (`ilvm-ql`) as a zero-maintenance optional pack for OSS/GHAS users; keep `Quint/TLC` strictly as an **internal developer cross-audit oracle** for verifying `ilvm-core` itself (not a user dependency); use `Z3`/`cvc5` and `Lean 4` only at L6 unbounded proofs.

---

## 2. Occam's Razor Core: 6 Irreducible Primitives & Pattern Encodings

Stress-tested across **11 real systems** (`mabox`, MinIO, Hadoop, Ray, ClickHouse, vLLM, PyTorch, Codex, Linux, Temporal, Kubernetes), the language core stays locked to **6 orthogonal primitives**:

1. **Pure Value Model & Pure Functions**: `enum` / `struct` / `set` / `map` / `Option` / `Result` / `secret<T>`, pure `fn`, and quantifiers `forall` / `exists`.
2. **CALM Monotonicity**: `monotonic` fields (compile-time and runtime non-decreasing lattice guarantees).
3. **Durable Named Checkpoints & Bidirectional Lenses**: `@checkpoint` (CPS-lowered) + `migrate v1 ↔ v2`.
4. **Fail-Closed Effects & Capabilities**: 3-class `IoOutcome` (`Ok | Rejected(code) | Ambiguous`), mandatory `Ambiguous` on `mutating` (`idempotent(op_id)` vs. non-idempotent), `Cancel`, `StaleRead` on `readonly stale_allowed`, and `requires_cap(...)`.
5. **Unified Structured Concurrency**: `quorum(k of n)` (single IR primitive).
6. **Safety & Liveness Specifications**: `invariant` + `eventually` (with adversarial timers, network faults, and TrueTime 3-state leases `Valid | Expired | Uncertain`).

### Higher-Level Pattern Encoding Guide (Preserving Expressiveness Without Syntax Bloat)

Every higher-level pattern trimmed by Occam's Razor compiles cleanly onto the 6 primitives above:

| Higher-Level Pattern | Exact Encoding on the 6 Core Primitives |
| :--- | :--- |
| **`parallel` / `join_all`** | `quorum(N of N)` |
| **`race` (first wins, cancel rest)** | `quorum(1 of N)` |
| **5-Class `IoOutcome`** (`Conflict` / `Retryable` / `Permanent`) | 3-class `Ok \| Rejected(code) \| Ambiguous` where `Conflict` / `Retryable` / `Permanent` are typed error codes inside `Rejected` |
| **Stateless `policy` (Cedar-style RBAC / SSRF)** | Pure `fn evaluate(...) -> Decision` + `property forall ...` (directly exported to Z3 / Lean 4) |
| **Temporal `query` / `signal` / `update`** | `query` = pure read-only `fn(&State) -> T`; `signal` = checkpoint event returning `()`; `update` = checkpoint event returning `Result<T, E>` |
| **Temporal Transactional Sub-FSMs (`MutableState`)** | `children: map<Id, ChildStruct>` + pure helper `fn step_child(...)` + `forall c in children: child_inv(c)` |
| **Temporal Append-Only `HistoryEvents` / CDC** | `monotonic next_event_id: u64` + `Effect::AppendHistory(seq, ...)` (or host JSONL transition log) |
| **Long-Running `Heartbeat(progress)`** | Checkpoint event `on heartbeat(p)` updating a `monotonic progress: u64` field |
| **Verified `reconcile` / `admin_reset` Escape Hatch** | Normal verified `flow reconcile(...) requires phase == NeedsReconcile` checked by the exact same BFS invariants |
| **Linux `rv` Online Monitor × Reactor** | Same generated `Machine` exposing both `step(input)` (primary execution) and `observe(event)` (out-of-band monitor) parameterized by `OnViolation::{Log, FailFast}` |

---

## 3. Guaranteeing High-Performance Generated Code

To ensure generated Rust/TS cores match hand-tuned systems code (suitable for Ray Plasma, vLLM schedulers, Batched-WAL storage, and `#![no_std]` kernel modules), `ilvm build` enforces **5 compilation rules + 1 CI performance gate**:

1. **Verification Copy vs. Production In-Place (`&mut self`)**: Deep state cloning (`Clone + Hash`) is used *only* during model checking. Production code mutates `&mut self` in place; pure scalar/enum/bitmask states derive `Copy` and stay purely in registers/stack.
2. **Finite-Domain Compression (`set<Enum>` → `u64` Bitmask & Static Jump Tables)**: Any `set<E>` where `|E| <= 64` lowers automatically to a `u64` bitmask (`1` CPU instruction, zero heap allocation, `live_nodes.count_ones() <= 1` = single `POPCNT`). Under `--no-std`, bounded machines emit static lookup tables inspired by Linux `rv` (`dot2c`).
3. **Zero-Heap Effect Dispatch**: Because maximum effects per transition are statically bounded at compile time, generated `step()` returns stack values (`Option<Effect>` / `[Option<Effect>; K]`) or invokes a monomorphized callback `impl FnMut(Effect)` — zero `Vec` allocation, zero `Box<dyn Future>` dynamic dispatch.
4. **Tiered Invariant Cost**: Quantified `O(N)` `forall` invariants run at compile time (BFS/Z3/Lean) and in debug/test builds; production `OnViolation::FailFast` emits only `O(1)` incremental assertions.
5. **Batching & Handle-Only Purity**: Support `step_batch(&mut self, inputs: &[Input])` for cache-hot Batched-WAL loops; heavy payloads (`Vec<u8>`, disk blocks) stay in zero-copy native memory referenced only by lightweight handle IDs inside `.ilvm`.
6. **CI Microbenchmark & Allocation Gate**: `criterion` / `divan` regression tests on emitted Rust verifying **0 heap allocations/step** and **< 50 ns/step** on hot-path profiles.

---

## 4. Phased Verification of ILVM Itself (Who Verifies the Verifier?)

A buggy verifier is worse than no verifier. ILVM validates its own soundness progressively at every stage:

| Stage | Target | How ILVM Verifies Itself |
| :--- | :--- | :--- |
| **v0.1 *(Done ✅)*** | Parser, validator, single-flow BFS, Rust/TS emitters | **Paired Anti-Vacuity Tests** (every invariant has safe-pass + buggy-fail dual tests); **3-Way Cross-Language DRT** (`ilvm-core` interpreter vs. `rustc` Rust vs. `node` TS on identical JSON traces); **Self-Dogfooding** (`ilvm ledger-check` + `ilvm fsm-scan --purity-check` on `ilvm-core`). |
| **v0.2 *(Done ✅)*** | `ilvm-scan` (Rust/TS/Python Workspace AST+CFG), `trace-mine`, `ilvm-ql` | **3-Split 54-PR Open-Source Benchmark** (Dev + Validation-1 + Permanently Blind Hold-Out-2 across 26 repos, zero wordlists, alpha-invariant); **4 Zero-Mock E2E Live 0-Days**; **8-Repo Head-to-Head vs. CodeQL 2.27.6 (`ilvm-ql`)** (`15/17 = 88.2%` vs. `14/17 = 82.4%` at **413× speedup**). |
| **v0.2.5 *(Next)*** | Code-First `.ilvm` extractor (`fsm-extract` / `fsm-check`) & State-Complexity Lint | **Round-Trip Soundness**: every extracted `.ilvm` must parse, validate, and pass/counterexample cleanly in `ilvm check`; **Spurious-Path Audit** (`EXACT` vs. `SYMBOLIC` separation + same-expression predicate binding); **Real Multi-Step Bug Reproduction** on ≥ 3 impure open-source classes (`h2`, `aiohttp`, `mcp-py`/`socketio`) without writing `.ilvm` or `.tla` by hand. |
| **v0.3** | Optimizing codegen (`&mut self`, bitmasks, `--no-std`), `quorum`, lenses | **4-Way Translation Validation**: identical random traces replayed across (`ilvm-core` reference interpreter == standard Rust == `--no-std` bitmask/table Rust == TypeScript), proving zero semantic drift from optimizations; **`cargo-mutants` on `ilvm-core`** proving every validator/checker branch is load-bearing. |
| **v0.4** | Native Rust Distributed/Liveness Checker (TLC replacement) | **Cross-Verifier Differential Testing against Official TLC/Quint**: feed identical `.ilvm` specs to both ILVM's native Rust checker and official TLC (25-year battle-tested oracle), asserting exact agreement on reachable states (pre-reduction), Safety verdicts, and Liveness verdicts. |
| **v1.0** | Unbounded Proofs & Full Compiler Soundness | **De Bruijn Trusted Kernel**: Lean 4 / Z3 independently check exported proof certificates (a bug in `ilvm` cannot forge a Lean 4 proof); **Csmith-Style Random `.ilvm` Program Fuzzer** cross-checking native checker vs. TLC vs. Z3 vs. compiled Rust/TS execution. |

### Grounded 3-Layer Strategy Against State-Space Explosion

1. **Small-Scope Exhaustive BFS** *(Jackson's Alloy Small-Scope Hypothesis; AWS Newcombe et al., CACM 2015; Emerson & Kahlon Cutoff Theorems)*: 2–3 actors × 2–3 objects catches the vast majority of distributed bugs in milliseconds.
2. **Deterministic Simulation Testing (DST) + Swarm Testing** *(FoundationDB, SIGMOD 2021; TigerBeetle VOPR; Groce et al., ISSTA 2012)*: Seamless seed-reproducible (`--seed u64`) 100k–1M step simulation when BFS hits `max_states`.
3. **Symbolic & Unbounded Proofs** *(Bradley IC3/PDR, VMCAI 2011; Padon et al. Ivy EPR, PLDI 2016; Konnov et al. Apalache, OOPSLA 2019; AWS Cedar + Lean 4, OOPSLA 2024)*: Export `FlowIR` to Z3 (`SMT-LIB`) and Lean 4 for arbitrary integer/graph induction.

### Equivalence Mapping to the TLA+ Ecosystem

| TLA+ Ecosystem Component | ILVM Equivalent | Roadmap Milestone |
| :--- | :--- | :--- |
| `.tla` specification language | `.ilvm` + `FlowIR` (6 core primitives) | v0.1 → v0.3 |
| **TLC** (explicit BFS + concurrency + Liveness) | **`ilvm-core` built-in pure-Rust model checker** (parallel BFS + symmetry/POR + multi-actor network + Tarjan SCC Liveness) | v0.1 Safety → v0.3 TLC bridge → **v0.4 native replacement** |
| **Apalache** (symbolic model checker) | `FlowIR → SMT-LIB` (Z3 / cvc5) | **v1.0 (L6)** |
| **TLAPS** (unbounded theorem prover) | `FlowIR → Lean 4` | v0.1 stub → **v0.3 / v1.0 (L6)** |

---

## 5. Phased Milestones (Strict P0 Must-Haves vs. Stretch + Hard Exit Criteria)

### Phase 1 — v0.1: Zero-Intrusion Small Tools & `FlowIR` Prototype *(Shipped ✅)*

- **Small Tools**: `ledger-check`, `fsm-scan` (L1 lexer + mutability/`Option`/clippy-suppression + `--purity-check` + JSON), `trace-check` (incl. `effect_cancel`), `trace-coverage`.
- **FlowIR Core**: CPS `@checkpoint` lowering, Fail-Closed `Ambiguous`, CALM `monotonic`, single-flow Multi-shot BFS, `diff` (`v1 → v2`), `graph`, `traces`, `build` (Rust, TS, Quint, Lean 4, Mermaid).
- **Exit Criterion (Met ✅)**: Dogfooded on `ilvm` (`INV-ILVM-1..12`, 14/14 tests, 0 clippy warnings) and verified read-only on 279k-LOC `mabox`.

---

### Phase 2 — v0.2 (`v0.2.0` → `v0.2.4`): Multi-Language Workspace AST/CFG Radar & Trace Mining *(Shipped ✅)*

**Delivered**:
1. **Zero-Build Workspace Multi-File AST + CFG Radar (`crates/ilvm-scan`)** across **Rust (`syn`)**, **TypeScript/JS (`oxc_parser`)**, and **Python 3 (`rustpython-parser`)** with **zero identifier wordlists** and **alpha-invariance**:
   - Split-file Rust `impl`/`Drop`/`Future` merging & `Arc<Mutex<Inner>>` / lock-guard wrapper resolution; cross-file TS/Python `import` + `extends` / inheritance & `super.*` cleanup propagation;
   - Detects `IMPLICIT_FSM`, `ASYMMETRIC_CLEANUP`, `MISSING_TEARDOWN_CLEANUP`, `EARLY_RETURN_STATE_TEAR`, and `ASYNC_AWAIT_CANCEL_UNSAFE` (including Python 3.8+ `CancelledError` bypass of `except Exception:`), plus starter `--scaffold` and `--purity-check`.
2. **Dynamic Trace Mining (`ilvm trace-mine`)**, **`ilvm grammar`** (<400-token LLM card), **Permanent Counterexample Bank (`--counterexamples-dir`)**, and **`ilvm mutate`**.
3. **Optional Open-Source CodeQL Query Pack (`integrations/codeql/`, `ilvm-ql`)**: 16 compiled state-lifecycle queries across Rust (5), JS/TS (5), and Python (6) for OSS/GHAS repos.

**v0.2 Exit Criteria (Met ✅)**:
- 3-split 54-PR benchmark across 26 OSS repos (`37/54 = 68.5%`, `9.3×` over L1 lexer; blind Hold-Out-2 `9/15 = 60.0%` with `0` alerts on `reqwest` and exact 1-class hit on `trpc`), **4 strict zero-mock E2E reproduced live 0-days** (`mcp/python-sdk`, `socketio/socket.io`, `mcp/typescript-sdk`);
- Head-to-head on 8 real OSS repos against CodeQL 2.27.6 running `ilvm-ql`: **`15/17` (88.2%) vs. `14/17` (82.4%)** historical PR recall, lower false-positive noise, and **413× faster end-to-end (`0.91 s` vs. `375.1 s`)**.

---

### Phase 2.5 — v0.2.5: Code-First Abstract `.ilvm` Extraction, State-Complexity Lint & Zero-TLA+ Multi-Step BFS Linter *(Active Next Milestone)*

> **Goal**: Close the gap between Tier 1 structural scanning and formal model checking **without forcing users to rewrite code or install TLA+/JVM** — directly project **both pure-core AND non-pure-core (impure I/O)** existing Rust, TypeScript, and Python classes into valid `.ilvm` and run `ilvm-core`'s native pure-Rust BFS as a millisecond semantic linter.

**P0 Must-Haves**:
1. **SLAM-Style Impure-to-`.ilvm` Control-Plane Extractor (`ilvm fsm-extract <path> --type <T> [--out <file.ilvm>]`)**:
   - **Finite State Projection (Discard Data Plane)**:
     - Explicit `enum` fields → preserved as `.ilvm` `type ... = enum { ... }`;
     - `bool` / `AtomicBool` → `bool`;
     - `Option<T>` / handles / timers (`JoinHandle`, `AbortController`, `Task`, `Timer`) → abstract presence `bool` (`has_<field>`);
     - Collections (`HashMap`, `VecDeque`, `Map`, `Set`, `dict`, `list`) → abstract occupancy `bool` (`<field>_nonempty`);
     - All data-plane payloads (`Bytes`, `String`, buffers, sockets, SQL payloads) projected away.
   - **Per-Method Control-Flow Lowering (Pure & Impure Code)**:
     - Exact guards on tracked state fields (`if self.closed`, `if self.timer.is_some()`, `match self.state`) → `.ilvm` `if` / `requires` branches;
     - Field mutations (`self.x = true`, `self.x = None`, `self.map.insert(...)`, `self.map.clear()`, `super().close()`, `impl Drop`) → `.ilvm` `Assign` statements;
     - **Impure I/O, Fallible `?`/`throw`/`raise`, and Async `.await`** → lowered directly to `.ilvm` `@checkpoint` + `perform io_<site>() on { Rejected => <catch/early-return>, Ambiguous => <uncertain/cancel> }` (native `ilvm check` automatically explores `Ok`, `Rejected`, `Ambiguous`, and `Cancel` without TLA+ `pc` boilerplate!);
     - **Unknown External Conditions** (`if external_pred()`) → lowered to bounded `bool` flow parameters (with **same-expression predicate binding** inside a method so `if f(x)` and `if !f(x)` share one symbol, eliminating mutually exclusive spurious paths).
   - **Auto-Synthesized Default Safety Properties** (plus optional user `assert!` / `debug_assert!` / `@ilvm-invariant` extraction):
     - Terminal-cleanup invariant (`closed_or_dropped => !has_handle && !col_nonempty`);
     - No-resurrection check on terminal flags/variants;
     - Deadlock / bricked-state check (reachable non-terminal state where no mutating method guard holds).
2. **State-Space Complexity, Implicit-State Discovery & Semantic BFS Lint (`ilvm fsm-check <path> [--type <T>] [--max-reachable-states N] [--max-ghost-ratio P]`)**:
   - Runs `fsm-extract` in-memory → feeds straight into `ilvm-core::checker` (native pure-Rust BFS) in milliseconds:
     - **Implicit-State Discovery & Mutex-Flag Enum Folding**: Enumerates every reachable `Idle` field combination discovered by BFS (surfacing unexpected hidden combinations reachable via error/cancel paths that developers never named!), detects **mutually exclusive flag cliques** (boolean fields never simultaneously `true` across all reachable states) to recommend exact `enum` foldings, and infers observed **implication invariants** (`a => b`);
     - **`STATE_SPACE_EXPLOSION`**: Reachable state count exceeds budget (default `256`) → flags a God FSM that humans & unit tests cannot cover, listing the top orthogonal field clusters driving the product and recommending decomposition;
     - **`GHOST_STATE_RATIO`**: Reports `cartesian_states` vs. `reachable_states` (e.g., `65,536` theoretical vs. `40` reachable = `99.94%` ghost states) → quantifies illegal-state exposure;
     - **Multi-Step Semantic Violations**: Reports shortest concrete multi-step call traces (`Init -> start() [cancelled @ line 88 .await] -> close() -> write()`) for **deadlocks**, **unreachable dead methods/branches**, **terminal-state resurrection**, and **multi-step tear-after-cancel/error**;
     - **Confidence Grading**: Tags every counterexample as **`EXACT`** (100% determined by tracked state guards — zero external branch assumptions, CI-blocking error) vs. **`SYMBOLIC`** (traversed ≥ 1 abstract external condition — warning / CEGIS-reproducible candidate).
3. **Zero-TLA+ Code ⇄ `.ilvm` Sync & Drift CI Gate (`ilvm fsm-check <path> --type <T> --sync <contract.ilvm>`)**:
   - Re-extracts `.ilvm` from current production code and runs structural/behavioral diff (`ilvm diff`) against the checked-in `<contract.ilvm>` (plus optional `--update-sync` to refresh intentional changes). If a PR alters state transitions in impure production code without updating the contract — or breaks a checked-in invariant — CI fails immediately, **with zero TLA+, zero TLC, and zero JVM**.

**v0.2.5 Exit Criteria**:
- **Rust, TypeScript, and Python** non-pure-core types extract cleanly into valid `.ilvm` that passes `ilvm-core` parse + type/validate with 0 syntax errors;
- On real open-source impure classes (e.g., `aiohttp::StreamWriter`, `mcp-py::ClientSessionGroup`, `socketio::Polling`/`Server`, `hyper::State`, `h2::GoAway`/`PingPong`), `ilvm fsm-check` computes exact `Cartesian vs. Reachable vs. Ghost Ratio` metrics in `< 200 ms` per class and reproduces **≥ 3 genuine multi-step / cancel-tear / deadlock counterexamples** purely via native Rust BFS (0 TLA+);
- `--sync` catches an injected transition-drift mutation in CI (`exit != 0`) and clears cleanly when synchronized.

---

### Phase 3 — v0.3: Production `.ilvm` Core, `quorum`, Zero-Alloc Codegen & Differential TCK

**P0 Must-Haves**:
1. **Complete the 6 Core Primitives in `FlowIR`**:
   - Value types (`struct`, `map<K, V>`, `Option`, `Result`, bounded `list`, `secret<T>`), pure `fn`, `forall` / `exists`;
   - Unified **`quorum(k of n)`** structured concurrency (`1 of n` = race, `n of n` = all);
   - 3-class `IoOutcome` (`Ok | Rejected(code) | Ambiguous`) + `mutating idempotent(op_id)` vs. non-idempotent + `requires_cap(...)` + adversarial **`StaleRead`** on `readonly stale_allowed`;
   - Logical timers & TrueTime 3-state leases (`Valid | Expired | Uncertain`) with Lamport boundary-jumping;
   - Checkpoint interrupts (`on <event> while @label`) & **bidirectional canary rollback (`v1 ↔ v2`)** in `ilvm diff`.
2. **High-Performance Unified Codegen, FVDD 5-File Layout & Online RV Monitor**:
   - In-place `&mut self`, `u64` bitmask sets, stack/callback zero-heap effects, `--no-std` table-driven Rust profile, `--layout fvdd` emitting standard 5-file FVDD `core/fsm/<subsys>/{state,input,effect,transition,invariants}.rs`, and unified `step()` + `observe()` + `OnViolation::{Log, FailFast}` (plus `criterion` 0-alloc / `<50ns` CI gate).
3. **Thin Port Interfaces & Differential TCK (`ilvm test-harness`)**:
   - Auto-generate thin Port traits/interfaces (~30 LOC), **Reference In-Memory Port + Multi-Backend Differential Oracle TCK + Outbox Crash-Point Simulator**, and one-click export of any counterexample to a host `#[test]` / `vitest` regression test (no bloated ORM/Outbox framework).
4. **4-Way Translation Validation + `cargo-mutants`** gating `ilvm-core` itself.

*Stretch / Deferred*: Transitional `ilvm verify --backend quint|tlc|lean` runner before v0.4 lands.

**v0.3 Exit Criteria**:
- Replace **≥ 2 real P0 state machines in `mabox`** with `.ilvm`-generated Rust passing 100% of tests + mutation gates at **0 allocs/step & <50ns/step**;
- Ship **1 end-to-end TypeScript Agent Harness reference** (`quorum` tool calls + stop cancel + pure-`fn` permission check + `secret<T>`).

---

### Phase 4 — v0.4: Native Pure-Rust Concurrency, Distributed & Liveness Verifier (Zero-TLA+ Complete), DST & Contracts

**P0 Must-Haves**:
1. **Native Pure-Rust Multi-Frame / Distributed Model Checker** *(completes 100% TLA+/TLC elimination for users)*:
   - **Multi-Frame Concurrent Interleaving** on a single object (2+ concurrent tasks interleaving across `.await` checkpoints — unlocks re-entrancy & concurrent `close()` race detection directly on `v0.2.5`-extracted impure classes!);
   - `actor` / `cluster` topology over an adversarial network (reorder, duplicate, drop, partition, crash-restart);
   - Parallel BFS + canonical fingerprinting + **Symmetry Reduction** + **Partial-Order Reduction (POR)**;
   - **Native Liveness (`eventually`)**: Tarjan SCC + Weak (`WF`) / Strong (`SF`) Fairness, including **Anvil (OSDI 2024) ESR** controller convergence;
   - **Seed-Reproducible DST + Swarm Testing Fallback (`--seed N`)** when BFS truncates;
   - **Internal Cross-Verifier Differential Suite against TLC/Quint** (developer CI oracle only — never required by end users).
2. **Cross-Service Assume-Guarantee Verification**: compositional `contract` imports ($S_A + S_B$) + bounded joint checking for critical pairs.
3. **Dual-Trace Hyperproperties**: multi-tenant non-interference, crash/sleep transparency, and reference-vs-optimized core equivalence.

*Stretch / Deferred*: L4 Semgrep YAML dominator/taint rule exporter; pragmatic self-hosting of ILVM's own multi-backend verification orchestrator.

**v0.4 Exit Criteria**:
- Verify (Safety + Liveness + 100k-step DST + TLC cross-agreement) **one MinIO-style EC Quorum write + heal flow** and **one Ray Plasma-style `#![no_std]` object Pin/Evict/Spill lifecycle** purely with native `ilvm`.

---

### Phase 5 — v1.0: L6 Unbounded Proof Backends, IDE Loop & Pluggable Language Expansion

**P0 Must-Haves**:
1. **L6 Symbolic & Unbounded Backends**:
   - Direct `FlowIR → SMT-LIB` (Z3 / cvc5 bounded symbolic checks & `k-induction`/IC3-PDR);
   - Full **Lean 4** unbounded induction proof obligation export (independently checked by the Lean 4 kernel);
   - Retain `--emit quint/tla` as an **independent third-party cross-auditor** + Csmith-style random `.ilvm` compiler fuzzer.
2. **Real-Time IDE / AI Loop (`ilvm-lsp`)**: live counterexamples and Mermaid graphs on save.

*Experimental / Post-v1.0 Plug-Ins*: Thin `emit/{go,python,c}.rs` codegen backends (verified via `ilvm traces` DRT) and `tree-sitter-{go,c}` extractors/scanners in `crates/ilvm-scan` (Rust, TypeScript, and Python Code-First extractors are already promoted to v0.2.5).

---

## 6. Open-Source Self-Check Benchmark Matrix

### A. Static Radar Self-Check (`ilvm fsm-scan` AST+CFG — v0.2)

| Ecosystem | Target Open-Source Repos | Primary Bug Classes to Hunt |
| :--- | :--- | :--- |
| **Rust Systems & Infra** | `openma-ai/mabox`, `hyperium/h2`, `hyperium/hyper`, `quinn-rs/quinn`, `tokio-rs/tokio`, `libp2p/rust-libp2p`, `rustls/rustls`, `tower-rs/tower`, `nats-io/nats.rs`, `seanmonstar/reqwest` | Multi-`bool`/`Option` implicit lifecycles, asymmetric init/teardown & `?` leaks, pooled-slot security resets, async `.await` cancel-safety |
| **TypeScript Agents & Workflows** | `socketio/socket.io`, `modelcontextprotocol/typescript-sdk`, `openai/openai-node`, `redis/node-redis`, `temporalio/sdk-typescript`, `grpc/grpc-node`, `trpc/trpc` | Concurrent tool-call cancellation, approval/permission bypass, dangling pending-RPC maps, unguarded `AbortSignal` cleanup |
| **Python Async Frameworks & SDKs** | `aio-libs/aiohttp`, `modelcontextprotocol/python-sdk`, `encode/httpx`, `urllib3/urllib3`, `Kludex/uvicorn` | `asyncio.CancelledError` (`BaseException`) bypassing `except Exception:` cleanup, streaming EOF re-entrancy, partial-init tears |

### A2. Code-First `.ilvm` Extraction & Multi-Step BFS Lint Targets (`ilvm fsm-extract` / `fsm-check` — v0.2.5)

| Target Impure Class | Language | Key Semantic Lint Signal Stress-Tested |
| :--- | :--- | :--- |
| `aiohttp::StreamWriter` | Python | Multi-step error/cancel tear across `write()` → `write_eof()` + `GHOST_STATE_RATIO` |
| `mcp-py::ClientSessionGroup` | Python | Cancel at `await` bypassing `except Exception:` → leaked session/exit-stack invariant violation |
| `socketio::Server` / `Polling` | TypeScript | Asymmetric close across inherited transport state + terminal resurrection check |
| `hyper::proto::h1::conn::State` | Rust | `STATE_SPACE_EXPLOSION` / `GHOST_STATE_RATIO` ($2^{16} = 65{,}536$ Cartesian states) + `idle()` teardown invariant |
| `h2::GoAway` / `PingPong` | Rust | Compact multi-step `.ilvm` extraction + exact deadlock / reachability check + `--sync` drift detection |

### B. End-to-End `.ilvm` Modeling & Codegen Benchmarks (v0.3–v1.0)

| Benchmark Subsystem (Inspired By) | Key ILVM Capabilities Stress-Tested |
| :--- | :--- |
| **1. `mabox` Sandbox Migration, VFS Barrier & `PooledSlot`** | Single-active fencing, `v1 ↔ v2` canary rollback, multi-backend differential TCK, multi-tenant non-interference |
| **2. `MinIO` EC Quorum Write & Heal / `HDFS` NameNode HA** | `quorum(k of n)`, partial-disk `Ambiguous` healing, TrueTime 3-state leases, Liveness convergence |
| **3. `Ray` Plasma Shared-Memory Object Lifecycle** | `#![no_std]` zero-heap O(1) core (`<50ns/step`), prevent premature eviction (`SIGBUS`), client-crash orphan cleanup, Small-Scope BFS + DST |
| **4. `Codex` Coding Agent Harness** | TypeScript codegen, `quorum(N of N)` / `quorum(1 of N)` tools, mid-turn `Cancel`, pure-`fn` permission guards, `secret<T>` |
| **5. `ClickHouse` ReplicatedMergeTree / `vLLM` KV-Block Scheduler / Linux `rv`** | Batched-WAL & Ephemeral commit policies, unified `step()`/`observe()` online Monitor × Reactor |
| **6. `Kubernetes` Controllers & `Temporal` Server (`Shard` / `MutableState`)** | `StaleRead` Informer fault injection, `Rejected(Conflict)` CAS, `Finalizer` & Anvil ESR Liveness, `map<Id, SubState>` + `forall` composition |

### C. Explicit Negative Controls (Scope Guardrails)

- **`PyTorch` Autograd / CUDA / TorchInductor** (95% numerical computing & compiler optimization);
- **`ClickHouse` SIMD vectorized execution & `MinIO` AVX-512 erasure math** (data-plane microarchitecture);
- **`Linux` RCU weak memory barriers, DMA/IRQ handlers & hardware driver quirks** (belongs to Rust-for-Linux, LKMM/Herd7, seL4, Verus);
- **Hard real-time continuous clock zones** (aviation/automotive CAN bus — belongs to UPPAAL, not ILVM).

---

## 7. Explicit Non-Goals

- **Never become a general-purpose systems language** or a heavyweight multi-database ORM/Outbox runtime framework.
- **Never build a custom SMT solver or rewrite `rustc` / CodeQL**.
- **Never force P1/P2 ephemeral local state into `.ilvm`**.
- **Never compromise `ilvm-core` purity**: `crates/ilvm-core` stays zero-I/O, zero-external-dependency, deterministic, and `#![forbid(unsafe_code)]`, dogfooding every invariant in [`spec/invariants.md`](../spec/invariants.md).
