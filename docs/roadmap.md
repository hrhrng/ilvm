# ILVM Roadmap — From Zero-Intrusion FVDD Small Tools to a Verifiable Intent Language

> **Core Strategy**: Build a **single zero-dependency, zero-TLA+/JVM binary** spanning a zero-friction 4-tier ladder — (1) **Structural AST/CFG Lint** (`ilvm fsm-scan --ast`, millisecond zero-build radar across Rust/TS/Python/Go/Java), (2) **Code-First Abstract `.ilvm` Extraction & Semantic Model-Checking Lint** (`ilvm fsm-extract` / `ilvm fsm-check`, projecting **both pure-core and impure I/O** existing code directly into `.ilvm` to discover hidden implicit states and catch deadlocks, terminal resurrection, cancel/error tears, and **state-space explosion itself**), (2.8) **Zero-Production-Intrusion Concrete Verification Layer** (`--emit-repro` / `--emit-replay`, concretizing BFS counterexamples into runnable Rust/TS/Python/Go/Java real-code tests to eliminate `SYMBOLIC` abstraction loss + emitting coverage-guided **Stateless Replay / DST** drivers that run real business logic with **zero `Clone + Hash + Eq` or `Model` trait intrusion**), and (3) **Spec-First `.ilvm` Core & Zero-Alloc Codegen** (`ilvm build` for Rust/TS/Go/Java/Quint/TLA+/Lean 4) for P0 systems cores. Keep the language core razor-thin (**6 irreducible primitives**), and verify ILVM's own soundness at every stage.

---

## 1. Guiding Principles & Architectural Boundaries

1. **Zero-Friction 4-Tier Lint-to-Codegen Ladder (No TLA+, No Forced Rewrite)**  
   Teams rarely adopt a brand-new specification language or JVM/TLA+ toolchain on day one, but they *will* run a 0.1-second single binary that catches real bugs in existing code immediately:
   - **Tier 1 · Structural Lint (`ilvm fsm-scan --ast`)**: Zero-build cross-file AST + intra-procedural CFG radar catching implicit multi-flag FSMs, asymmetric/missing cleanups, `?`/`throw`/`raise` state tears, and `.await` cancel hazards in ~100 ms.
   - **Tier 2 · Code-First Semantic Model-Checking Lint (`ilvm fsm-extract` / `ilvm fsm-check`)**: Projects existing **pure-core AND non-pure-core (impure I/O)** Rust/TS/Python types directly into clean, human-readable **`.ilvm`** (no `.tla` or JVM needed!) via SLAM-style Predicate/Domain Abstraction, then runs `ilvm-core`'s native pure-Rust BFS to discover **hidden reachable implicit states**, lint **multi-step protocol bugs** (deadlocks, unreachable dead branches, terminal resurrection, multi-step cancel/error tears), **state-space complexity itself** (`STATE_SPACE_EXPLOSION`, `GHOST_STATE_RATIO`), and **Code ⇄ `.ilvm` drift** (`--sync`).
   - **Tier 2.8 · Zero-Production-Intrusion Concrete Verification Layer (`--emit-repro` / `--emit-replay`)**: Closes the "abstraction gap" *without* forcing `Stateright`-style production intrusion (`Clone + Hash + Eq` or `impl Model/Actor`):
     1. **Counterexample Concretization (CEGAR Verdict)**: Automatically emits runnable host tests (Rust `#[test]`, TypeScript/Node `.mjs`, Python `asyncio`/`pytest`) that instantiate the real target class, execute every BFS counterexample sequence (with test-side fault/`CancelledError`/`AbortError` injection), and separate **CONFIRMED real bugs** (0 abstraction loss) from **SPURIOUS abstract paths** (`SYMBOLIC` pruning).
     2. **Abstract-Guided Stateless Replay & Seeded DST**: Emits test-side coverage-guided explorers across **Rust, TypeScript, and Python** that construct fresh real instances per prefix (no `Clone + Hash + Eq` required on production structs!), replay real business logic + data-plane arithmetic, and use the projected control-plane fingerprint to steer exploration toward uncovered states — catching pure data-plane/arithmetic bugs while keeping production code untouched.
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
6. **LLVM-Style Language Extensibility (Rust + TypeScript + Python + Go + Java)**  
   `FlowIR`, the verifier, upgrade lenses, and JSONL trace tools are **100% language-neutral**. Embedded parsers (`syn`, `oxc_parser`, `rustpython-parser`, `tree-sitter-go`, `tree-sitter-java`) compile directly into the single `ilvm` binary with zero external runtimes, while future C/C++ adapters stay thin plug-ins.
7. **Two-Ended Convergence & Zero-TLA+ User Experience**
   - [`hrhrng/fvdd-skill`](https://github.com/hrhrng/fvdd-skill): Soft architectural discipline for humans & AI agents.
   - [`hrhrng/ilvm`](https://github.com/hrhrng/ilvm): Hard executable single-binary CI linter, extractor, native model checker, and intent compiler — **users never install TLA+, TLC, or Java**.
   - **Reuse Mature Engines Strategically**: Use `syn` / `oxc_parser` / `rustpython-parser` / `tree-sitter-go` / `tree-sitter-java` inside `ilvm`; keep `integrations/codeql/` (`ilvm-ql`, 26 queries across 5 languages) as a zero-maintenance optional pack for OSS/GHAS users; keep `Quint/TLC` strictly as an **internal developer cross-audit oracle** for verifying `ilvm-core` itself (not a user dependency); use `Z3`/`cvc5` and `Lean 4` only at L6 unbounded proofs.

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
| **v0.2.5 *(Done ✅)*** | Code-First `.ilvm` extractor (`fsm-extract` / `fsm-check`), implicit-state discovery & State-Complexity Lint | **Round-Trip Soundness**: every extracted `.ilvm` parses, validates, and BFS-checks cleanly; **Spurious-Path Audit** (`EXACT` vs. `SYMBOLIC` separation + same-expression predicate binding); **6-Repo Real Impure OSS Benchmark** (`h2::GoAway`, `hyper::State`, `socketio::Server`, `mcp-ts`, `aiohttp::StreamWriter`, `mcp-py::ClientSessionGroup`, 24–85 ms each, 0 TLA+); `--sync` drift CI gate. |
| **v0.2.8 *(Done ✅)*** | Zero-Intrusion Concrete Verification Layer (`--emit-repro` / `--verify-repro` / `--emit-replay`) + Core Concurrency/Liveness/DST Slice | **Live 3-Language Concrete Execution E2E**: compiled/ran emitted Rust (`rustc`), Node (`.mjs`), and Python (`python3`) harnesses on untouched non-`Clone`/non-`Hash` classes (`CONFIRMED_REAL_BUG`, one-command `--verify-repro` CEGAR refutation `SPURIOUS_ABSTRACT_PATH`, and Zero-`Clone` Stateless Replay catching concrete arithmetic bugs) + **Multi-Frame Concurrency (`--concurrency K`)**, **Native Tarjan SCC Liveness (`eventually` + `LIVELOCK_TRAP`)**, and **Seeded Native DST (`--seed u64`)** in pure `ilvm-core`. |
| **v0.3 *(Shipped ✅ — Complete Core, Self-Hosting & Code-First Bridge)*** | Complete 6-primitive core (`struct`, `map`, `secret<T>`, pure `fn`, `forall`/`exists`, `quorum(k of n)`, `Rejected(code)`, `idempotent(key)`, `requires_cap`, `StaleRead`, TrueTime `lease`, `on <sig> while @cp`), zero-alloc `#![no_std]`/`--layout fvdd` Rust + TS codegen, `ilvm validate`, `ilvm test-harness` Outbox crash simulator, bidirectional `v1 ↔ v2`, pragmatic self-hosting, Two-Stage `--audit`, lightweight `@ilvm-invariant`/`assert!`/`--invariant`, and incremental `--diff-base` CI gate | **4-Way Translation Validation (`INV-ILVM-22`)** + `#[global_allocator]` **0-alloc / ~38 ns/step** proof + **`quorum`/`StaleRead`/`v1 ↔ v2` (`INV-ILVM-23`)** + **Pragmatic Self-Hosting (`INV-ILVM-24`, zero drift + 100% mutate)** + **Value Types / `secret<T>` / Leases / Interrupts / Outbox Crash-Point Simulator (`INV-ILVM-25..26`)** + **Two-Stage `--audit` (85.8% auto-clean on 15 OSS repos; 97.6% Dev)** + **Lightweight Invariants & `--diff-base` CI gate (42/44 = 95.5% brownfield PR pass)**! |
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

### Phase 2.5 — v0.2.5: Code-First Abstract `.ilvm` Extraction, Implicit-State Discovery & Zero-TLA+ Multi-Step BFS Linter *(Shipped ✅)*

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

**v0.2.5 Exit Criteria (Met ✅)**:
- **Rust, TypeScript, and Python** non-pure-core types extract cleanly into valid `.ilvm` that passes `ilvm-core` parse + type/validate with 0 syntax errors;
- On 6 real open-source impure classes (`h2::GoAway`, `hyper::State`, `socketio::Server`, `mcp-ts::WebStandardStreamableHTTPServerTransport`, `aiohttp::StreamWriter`, `mcp-py::ClientSessionGroup`), `ilvm fsm-check` computes exact `Cartesian vs. Reachable vs. Ghost Ratio`, discovers implicit states & mutex flag cliques in `24–86 ms` per class, and reproduces genuine multi-step deadlock / terminal-resurrection / cancel-tear counterexamples purely via native Rust BFS (0 TLA+);
- `--sync` catches injected transition-drift mutations in CI (`exit != 0`) and clears cleanly when synchronized.

---

### Phase 2.8 — v0.2.8: Zero-Production-Intrusion Concrete Verification Layer, Multi-Frame Concurrency, Tarjan SCC Liveness & Seeded DST *(Shipped ✅)*

> **Goal**: Close the abstraction gap between Tier 2 abstract `.ilvm` BFS and `Stateright`-grade **real business code execution (0 abstraction loss)** — *without* forcing production classes to implement `Model`/`Actor`, derive `Clone + Hash + Eq`, or rewrite I/O into `Out<Self>`. All instrumentation lives strictly in emitted test-side harnesses across **Rust, TypeScript/JS, and Python**.

**P0 Must-Haves**:
1. **AST Signature & Constructor Extraction (`crates/ilvm-scan/src/extract.rs`)**:
   - Capture real constructor names & parameter lists (`new(...)`, `Default`, `constructor(...)`, `__init__(...)`) and per-method concrete signatures (parameter names/types, defaults, `&mut self` vs. `self`, `async`, `Result`) without any identifier wordlists.
2. **Counterexample Concretization / CEGAR Verdict Emitter (`ilvm fsm-check ... --emit-repro <dir>`)**:
   - Translates every `GraphLintViolation` trace (`Init -> start() -> @io_* [Ambiguous/Rejected] -> close() -> write()`) into a standalone runnable host test (`repro_<type>.{rs,mjs,py}`) that:
     - Instantiates the real unmodified target class and invokes its real methods;
     - Injects real test-side `asyncio.CancelledError` / JS `AbortError` / fallible mock errors at `.await`/I/O fault checkpoints;
     - Evaluates concrete runtime field projections (`project_control_state`) and asserts concrete invariants (`INV_TEARDOWN_CLEAN`, `INV_CANCEL_SAFE_*`, no terminal resurrection);
     - Reports explicit **CEGAR verdicts**: `CONFIRMED_REAL_BUG` (real code broke the invariant with 0 abstraction loss) vs. `SPURIOUS_ABSTRACT_PATH` (concrete data-plane guard blocked the `SYMBOLIC` trace).
3. **Zero-`Clone` Abstract-Guided Stateless Replay & Seeded DST Emitter (`ilvm fsm-check ... --emit-replay <dir> [--replay-seed N] [--replay-depth D]`)**:
   - Emits a standalone runnable test-side explorer (`replay_<type>.{rs,mjs,py}`) across **Rust, TypeScript/JS, and Python**:
     - **Stateless Prefix Replay (Zero Production Intrusion)**: Requires **no `Clone`, `Hash`, or `Eq`** on the production struct/class — replays each action prefix from a fresh real constructor call with concrete business arguments and seeded fault/cancel injection;
     - **Control-Plane Coverage Guidance**: Uses the real object's projected control-plane state fingerprint (derived from `fsm.fields`) to prioritize prefixes reaching **new control states** instead of blind random fuzzing;
     - **Real Data-Plane & Arithmetic Bug Discovery**: Catches concrete counter/threshold/collection bugs invisible to boolean abstraction and emits ILVM-compatible JSONL counterexample traces (`replay_counterexample.jsonl`).

**v0.2.8 Exit Criteria (Met ✅)**:
- **Live 3-Language Execution E2E (`rustc --test`, `node`, `python3`)** against unmodified non-`Clone`/non-`Hash` impure classes verified:
  1. Genuine multi-step / async-cancel / resurrection bugs **CONFIRM** on real code (`CONFIRMED_REAL_BUG`), including one-command `--verify-repro` live CEGAR execution;
  2. Data-plane-infeasible `SYMBOLIC` traces are **REFUTED** on real code (`--verify-repro` -> `[CEGAR-REFUTED]`, exit 0);
  3. **Stateless Coverage-Guided Replay + Seeded DST** discovers a pure data-plane arithmetic bug (`ticks == 3`) on an untouched non-`Clone` struct without any `impl Model` or production edits;
- **Core Concurrency, Liveness & Native DST Slice Landed in `ilvm-core`**:
  4. **Multi-Frame Concurrent Interleaving (`--concurrency K`)** with canonical-order task-ID symmetry reduction catches async `.await` TOCTOU / concurrent `close()` races on both `.ilvm` specs and untouched Rust source code (`fsm-check --concurrency 2`);
  5. **Native Pure-Rust Iterative Tarjan SCC Liveness (`eventually` `<> Q` / `P ~> Q` Leads-To + automatic `LIVELOCK_TRAP` SCC detection)** catches deadlocks & multi-state livelock cycles with stem+cycle lasso witnesses while yielding 0 false positives on fair retry loops;
  6. **Seed-Reproducible Native SplitMix64 DST (`--seed u64`)** deterministically catches deep bugs beyond BFS truncation.

---

### Phase 3 — v0.3.0: Complete 6-Primitive Core, Zero-Alloc Codegen, Outbox Crash-Point TCK, Bidirectional Lenses & Pragmatic Self-Hosting *(Shipped ✅)*

**Delivered**:
1. **High-Performance Unified Codegen, FVDD 5-File Layout & Online RV Monitor (`INV-ILVM-22`)**:
   - In-place `&mut self`, automatic `u64` bitmask sets (`<Enum>Set(u64)`), zero-heap callback dispatch (`step_into` / `step_batch`), `--no-std` pure Rust profile, `--layout fvdd` emitting standard 5-file FVDD `{mod,state,input,invariants,transition,effect}.rs`, unified `observe()` RV monitor (`OnViolation::{Log, FailFast}`), thin `<State>Port` + `InMemoryPort` TCK, and `#[global_allocator]` **0-alloc / <50 ns/step** CI proof + 4-Way Translation Validation.
2. **Distributed Concurrency, Adversarial Cache & Rollback Primitives (`INV-ILVM-23`)**:
   - Unified **`quorum(k of n)`** structured concurrency (`1 of n` = race, `n of n` = parallel, `k of n` = MinIO EC / Raft majority) across parser, validator (Fail-Closed `Ambiguous`), FlowIR, partial-write BFS, and `#![no_std]` `u64` bitmask Rust + TS codegen (`examples/quorum_ec_write.ilvm`, 100% mutation score);
   - Adversarial **`StaleRead`** on `readonly stale_allowed` effects catching Kubernetes Informer / cache TOCTOU bugs (`examples/stale_read_buggy.ilvm`);
   - **Bidirectional Canary Rollback (`v1 ↔ v2`)** in `ilvm diff --bidirectional` proving both forward migration and safe rollback (`migrate v2 -> v1`).
3. **Pragmatic Control-Plane Self-Hosting (`INV-ILVM-24`)**:
   - `ilvm` verifies its own `--verify-repro` CEGAR decision FSM ([`spec/cegar_verifier.ilvm`](../spec/cegar_verifier.ilvm): Safety + Tarjan SCC Liveness + 100% mutation kill), compiles it via `ilvm build --emit rust --layout fvdd` into `crates/ilvm-cli/src/cegar_verifier_v1/`, drives it at runtime in `ilvm-cli` via `CegarStatePort` + `observe(OnViolation::FailFast)`, and gates CI on byte-for-byte zero drift.
4. **Complete Value Model, Security Flow, Leases, Interrupts & Outbox Crash-Point TCK (`INV-ILVM-25..26`)**:
   - `struct`, `map<K, V>`, `secret<T>` (static `E_SECRET_LEAK` non-leakage + `<REDACTED>` Debug), pure `fn` (`if` expressions), and bounded quantifiers `forall` / `exists` across BFS, Rust, TS, Quint, and Lean 4;
   - Typed `Rejected(code)` (`rejects ErrEnum`), `mutating idempotent(key)` at-most-once BFS deduplication, `requires_cap(...)` Fail-Closed capability propagation, TrueTime 3-state `lease` (`Valid | Expired | Uncertain`) adversarial `@clock` drift, and `on <signal> while @<label>` checkpoint interrupts;
   - `ilvm validate` fast static gate + `ilvm test-harness --lang rust|ts --run` (Differential TCK + Outbox Crash-Point Simulator + Counterexample Regression Exporter) + end-to-end **TypeScript Agent Harness reference** ([`examples/codex_agent_harness.ilvm`](../examples/codex_agent_harness.ilvm)).
5. **Code-First Tier 2 → Tier 3 Bridge & Incremental CI Adoption *(Shipped ✅)***:
   - **Two-Stage Heuristic Locator → Strict Formal Judge (`--audit`)**: widens candidate discovery (Rust ecosystem containers & async poll drivers, TS reactive `Subject`/`EventEmitter`/`WeakMap`/`this[k*]`, Python teardown classes) with 0 raw heuristic alerts; Stage-2 BFS auto-proves `85.8%` (`103/120`, `97.6%` Dev) clean across 15 OSS repos;
   - **Lightweight Target Invariants**: bridges Tier 2 to Tier 3 via in-code `@ilvm-invariant` annotations (Rust/TS/Python), sound auto-mined relational `assert!` / `debug_assert!` / `assert` invariants (filtered for 0 external params + relational safety coupling + holds-in-`Init`), and repeatable CLI `--invariant <expr>` on `fsm-extract` & `fsm-check`;
   - **Incremental Brownfield CI Gate (`fsm-check --diff-base <git-ref|path>`)**: compares `base` vs. `head` with renumbering-invariant violation keys, blocking CI **only** on newly introduced regressions (`NEW` or `SYMBOLIC -> EXACT`) while marking legacy debt `PRE-EXISTING` (non-blocking) and highlighting `FIXED` resolutions (`42/44 = 95.5%` brownfield PR pass across 54 historical PRs).

*External Integration / Stretch*: Adopting generated cores into external downstream repos (`mabox`) and optional `cargo-mutants` source-level mutation runs when installed in CI.

---

### Phase 4 — v0.4.0: Native Pure-Rust Distributed Verifier, WF/SF Fairness, Swarm DST, Composition, Hyperproperties & Invariant Gap Radar *(Shipped ✅)*

**Delivered**:
1. **Native Pure-Rust Distributed Cluster Checker, Exact Fairness & Swarm DST (`INV-ILVM-27..28`)**:
   - **Exact Emerson-Lei Weak (`WF`) / Strong (`SF`, Anvil OSDI 2024 ESR) / Unfair (`None`) Liveness** (`--fairness none|weak|strong` + inline `eventually weak_fair|strong_fair|unfair`) distinguishing continuous enablement (`WF`), intermittent fault-recovery convergence (`SF`), and rejecting adversarial-only escapes (`LIVENESS_SF_VIOLATION`);
   - **Native `cluster N { ... }` Distributed Verifier (`ilvm cluster-check`)** over an adversarial network (drop, duplicate, reorder, bipartition + fair heal, node crash-restart with `durable` WAL preservation), `route [broadcast|unicast|reply]`, cluster safety (`at_most_one`, `agreement`, `quorum_support`, `all_nodes`), cluster `SF`/`WF` liveness, and **exact $S_N$ Node Symmetry Reduction** (`5.5×` state reduction on 3-node Raft §5.2 election [`examples/distributed_leader_lease.ilvm`](../examples/distributed_leader_lease.ilvm));
   - **Groce-style Seeded Swarm Testing DST (`--swarm --seed N --dst-trials M --dst-steps K`)** + `--por` conflict-based Partial-Order Reduction directly on `ilvm check` & `ilvm cluster-check`;
   - **TLA+ (`.tla` + `.cfg`) Emitter (`--emit tla`) & Independent Brute-Force Cross-Verifier Oracle** (`INV-ILVM-32`).
2. **Cross-Service Assume-Guarantee Verification & Zero-Intrusion Pair Check (`INV-ILVM-29`)**:
   - `ilvm compose <a.ilvm> <b.ilvm> --link a:eff=flow --joint-invariant <expr> [--strict-ag]` verifying modular local safety, RPC fault coupling (`Ok`/`Rejected`/`Ambiguous(applied=false|true)`), strict callee precondition adherence (`AG_ASSUMPTION_VIOLATED`), and joint invariants;
   - Zero-intrusion **`ilvm fsm-check <path> --pair TypeA,TypeB --joint-invariant <expr>`** composing two extracted Rust/TS/Python/Go/Java classes directly from unmodified source code.
3. **Dual-Trace Hyperproperties (`INV-ILVM-30`)**:
   - `ilvm hyper-check` self-composition & product-automaton BFS verifying **Multi-Tenant Non-Interference**, **Crash/Sleep Transparency**, and **Reference vs. Optimized Core Equivalence**.
4. **Daikon-on-BFS Invariant Gap Radar (`--suggest-invariants`, `INV-ILVM-31`)**:
   - Identifies naked stateful FSMs (`NO_INVARIANTS_ON_STATEFUL_FSM`), weak specs (`LOW_MUTATION_KILL_SCORE`), and Happy-Path vs. Adversarial **`FAULT_BROKEN_CANDIDATE`s** + anti-vacuity mutant-killing **`LOCK_CANDIDATE`s**, emitting ready-to-paste `@ilvm-invariant` annotations & JSON Agent loops with 0 noise on pure DTOs.
5. **First-Class Go & Java Full-Stack Support (`INV-ILVM-33`)**:
   - **Tier 1 (`ilvm-scan` + `ilvm-ql`)**: Official `tree-sitter-go` & `tree-sitter-java` CST→AST workspace CFG scanners (`go_ast.rs`, `java_ast.rs`, zero wordlists, alpha-invariant) resolving split-file Go receiver methods/embedded structs/`defer`/`select`/`ctx.Done()` and cross-file Java `extends`/`super.*`/`try-catch-finally`/`InterruptedException`/blocking `Future.get()`, plus 10 companion Go & Java CodeQL queries (`integrations/codeql/{go,java}`);
   - **Tier 2 & 2.8 (`extract.rs`, `repro.rs`)**: Impure Go & Java `.ilvm` extraction (`iota`/Java enums, `@ilvm-invariant`/`@ilvm-eventually`, assertion/panic mining), `--pair`, `--diff-base`, and Go (`*_test.go`) / Java (`Repro*.java`/`Replay*.java`) CEGAR + Zero-`Clone` Stateless Replay/DST harnesses (`--verify-repro`);
   - **Tier 3 (`ilvm-core` zero-dep codegen)**: Deterministic Go 1.21+ (`--emit go`) and Java 11+/17+/21+ (`--emit java`) codegen (`Secret<T>` redaction, `quorum(k of n)`, `forall`/`exists`, `Observe`, `Port`/`InMemoryPort`) and Differential TCK + Outbox Crash-Point Simulator harnesses (`ilvm test-harness --lang go|java`), syntax-verified with 0 tree-sitter errors across all 5 authoritative `.ilvm` benchmarks.

**v0.4 Exit Criteria *(Verified ✅)***:
- **MinIO-style EC Quorum Write + Heal** ([`examples/minio_ec_quorum_heal.ilvm`](../examples/minio_ec_quorum_heal.ilvm)): 1,411 states, 4 Safety invariants, 2 `SF` Liveness properties, **100% mutation score (8/8)**, **100k+ step Swarm DST**, `#![no_std]` `rustc` zero-alloc compile, TLA+ `.tla`/`.cfg` + independent oracle agreement;
- **Ray Plasma-style `#![no_std]` Object Pin/Evict/Spill Lifecycle** ([`examples/ray_plasma_lifecycle.ilvm`](../examples/ray_plasma_lifecycle.ilvm)): 77 states, 5 Safety invariants (zero SIGBUS / data loss / mmap leaks), 3 `SF` Liveness properties, **86% mutation score (20/23)**, **100k+ step Swarm DST**, `#![no_std]` `rustc` zero-alloc compile, TLA+ `.tla`/`.cfg` + independent oracle agreement.

---

### Phase 5 — v1.0: L6 Unbounded Proof Backends, IDE Loop & Pluggable Language Expansion

**P0 Must-Haves**:
1. **L6 Symbolic & Unbounded Backends**:
   - Direct `FlowIR → SMT-LIB` (Z3 / cvc5 bounded symbolic checks & `k-induction`/IC3-PDR);
   - Full **Lean 4** unbounded induction proof obligation export (independently checked by the Lean 4 kernel);
   - Retain `--emit quint/tla` as an **independent third-party cross-auditor** + Csmith-style random `.ilvm` compiler fuzzer.
2. **Real-Time IDE / AI Loop (`ilvm-lsp`)**: live counterexamples and Mermaid graphs on save.

*Experimental / Post-v1.0 Plug-Ins*: Thin `emit/{python,c}.rs` codegen backends (verified via `ilvm traces` DRT) and `tree-sitter-{c,cpp}` extractors/scanners in `crates/ilvm-scan` (Rust, TypeScript, Python, Go, and Java Code-First extractors & scanners are already shipped).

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
