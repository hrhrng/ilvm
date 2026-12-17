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
8. **Formalizing All Three Sources of Correctness ("Hollow Dots vs. Filled Dots" & Translation Validation)**  
   As AI agents collapse code-generation cost, **formal verification — and tamper-resistant verification signals — becomes the true bottleneck**. Grounded in classical FV theory, ILVM formalizes all three sources of correctness across live systems: (a) **axiomatic formal specs & compiled ledgers** (`.ilvm` modules & Liskov-Wing behavioral contracts), (b) **concrete falsification / CEGAR** (`--verify-repro`, `--emit-replay`, `test-harness`), and (c) **Translation Validation against an existing system as operational semantics** *(Pnueli, Siegel & Singerman, TACAS 1998; Barthe et al., POPL 2011; Abadi & Lamport, TCS 1991)*:
   - **Hollow Dots (Catastrophic Side-Effect Risks — Prevent *A Priori*)**: Failures you can *never* afford to discover on live traffic (double-billing, rate-limit double-counting, split-brain, secret leakage, broken canary rollback) are prevented statically and exhaustively via safety invariants, `idempotent(key)`, Fail-Closed `Ambiguous`, `secret<T>` non-interference, `requires_cap` type-and-effect shadow isolation, `hyper-check`, and `diff --bidirectional`.
   - **Filled Dots (Combinatorial & Data-Plane Quirks — Catch via Relational Equivalence & Formal RV)**: $2^N$ feature-flag interactions and byte-level serialization quirks (where a 98% unit-test pass rate can still hide ~24% live parity) are caught by combining stutter-invariant BFS/Swarm control-plane bisimulation, `<1s` bounded concrete dual-run translation validation, and information-flow-safe runtime checkpoint quotienting (`trace diff`).
9. **De Bruijn Minimal TCB, Tamper-Resistant Formal Signals & Zero Uncompiled Rules**  
   - **Never Trust the Generator (Anti-Vacuity & Anti-Overfitting)**: Following the **De Bruijn Criterion** and **Vacuity / CEGIS Overfitting Theory** *(Beer et al., CAV 1997; Kupferman & Vardi, CAV 1999; Cousot & Cousot, POPL 1977)*, never trust an AI agent's process discipline. Every `diff` gate formally checks **semantic contract entailment** ($\Phi_{\text{head}} \models \Phi_{\text{base}}$, `CONTRACT_WEAKENED`), **abstraction-precision & effect-alphabet monotonicity** (`VERIFICATION_COVERAGE_REGRESSED`), **mutant kill-set monotonicity**, and **bidirectional non-vacuous CEGAR witnesses** ($M_{\text{base}} \not\models_\pi \varphi \land M_{\text{head}} \models_\pi \varphi$).
   - **All Rules Compiled, All Ledgers Formalized**: Never embed uncompiled rule expressions in Markdown tables (where syntax/type errors and renamed-class silent `0`-match vacuity go undetected). Even the **invariant ledger itself is formalized in `.ilvm`** — one compiled, human- and agent-readable language from spec to ledger to Liskov-Wing behavioral subtyping obligations (with Markdown rendered as a read-only view if desired).
   - **Minimal TCB & 6-Verb CLI Occam's Razor**: Keep `ilvm` a pure, sub-second, deterministic verification kernel (never embedding LLM orchestration) and mirror the 6 irreducible core language primitives with **6 orthogonal top-level CLI verbs** (`check`, `diff`, `trace`, `extract`, `build`, `inspect`).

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
| **Bounded Response (`P ~>[<=k] Q`) & Budget Termination** | `monotonic budget: u64` + `invariant budget <= K` + terminal fallback `invariant (budget == K) => (Q \|\| phase == FailedClosed)` |
| **Linearizability ($M_{\text{conc}} \sqsubseteq_{\text{lin}} M_{\text{seq}}$)** *(Herlihy & Wing)* | Preset on `ilvm diff --mode refine`: stutter-invariant refinement of concurrent/cluster $M_{\text{conc}}$ against atomic sequential spec $M_{\text{seq}}$ |
| **Rely-Guarantee Shared-State Decomposition** *(Jones)* | Preset on `compose --strict-ag` + `StaleRead` + `on <sig> while @cp` modeling permitted peer interference |
| **Consistency Models & 5 Abstract Middleware Presets** *(Viotti & Vukolić; Adya; Cerone et al.)* | 0 product-specific models & 0 new core syntax: compose **5 thin abstract environment presets** via Assume-Guarantee — `RPC/Idempotent` & `Lease` *(built-in)* + parameterized `Storage(Linearizable\|Causal(RYW,MR)\|Eventual\|RC\|SI\|SER)`, `Cache(LookAside)`, and `Queue(AtLeastOnce\|FIFO)` |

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
| **v0.4 *(Shipped ✅)*** | Native Rust Distributed/Liveness Checker (`cluster-check`), `WF`/`SF` fairness, Swarm DST, `compose`/`--pair`, `hyper-check`, `--suggest-invariants` + `FAULT_BROKEN_INVARIANT` + ADT folding, Go & Java full-stack (`INV-ILVM-27..33`) | **Cross-Verifier Oracle & TLA+ Agreement (`INV-ILVM-32`)** across 6 authoritative specs including MinIO EC Quorum+Heal (100% mutate, 100k Swarm DST, `#![no_std]`) and Ray Plasma (`#![no_std]`, SIGBUS anti-vacuity); **Symmetric 54-PR Historical + 40-PR Agent Closed-Loop Benchmark (`90%` recall, `100%` precision)**; 20-artifact zero-syntax-error Go/Java tree-sitter verification (`INV-ILVM-33`). |
| **v0.5.0 *(Shipped ✅)*** | Formal Semantic Contract Monotonicity & Vacuity Gates, Stutter-Invariant Relational Translation Validation (`EquivLens` + Bounded Dual-Run), Formal RV / Effect-Isolated Shadow Quotienting (`trace diff`), Formalized `.ilvm` Ledger & Liskov-Wing Behavioral Subtyping, Occam's Razor 6-Verb CLI, **9-Pillar Minimal-TCB Formal Trust Gate** (Official TLC 2.19 + 4-Lang Live Execution + Official Lean 4.36.0 Pillars 6–8 + Pillar 9a 4-Lang Real-Source TV + Pillar 9b Event-Labeled Certified CPS Lowering + Pillar 9c 6-Kernel Paranoid Attestation), plus early v0.6/v0.7 foundations (`INV-ILVM-34..42`) | **9-Pillar Public CI (`ALL GATES PASSED`)**: `1,262/1,262` Official TLC 2.19, `188/188` 4-Lang Live TCK, `149/149` Lean 4.36.0 zero-`sorryAx` (Pillars 6–8), **Pillar 9 Minimal-TCB Frontier** (`16/16` real-source 4-lang TV + `6/6` mutations, `5/5` certified lowering + `3/3` faults, `5/5 × 6` independent proof kernels including `lean4lean` / `nanoda` / `con-leche` / `con-ron` + `2/2` tampered proofs, `112` theorems zero-`sorryAx`); **0 Clippy warnings**; **v0.5.0 baseline ablation snapshot** (`benchmarks/oss_eval/results/ablation/v0.5.0-baseline.json`). |
| **v0.6.0 *(Shipped ✅)*** | Modular `ilvm-scan`/`ilvm-cli` split (`#4`), Returned-Closure & Cross-Object Extractor Semantics (`#5`), True Predicate-Lifting CEGAR (`#6`), Control-Plane Guided Data-Plane Replay Bridge (`#7`), Go & Java Uncontaminated Blind Benchmark (`#8`), Project-Wide Multi-File `ilvm lsp` + VS Code/Zed extensions (`#9`), Frontend Browser/UI Async FSM Semantics + Live Playwright Suite (`#14`), Cross-Platform CI (Linux/macOS/Windows), Automated 5-Target Prebuilt Releases + Homebrew, OASIS SARIF 2.1.0 & 1-Step GitHub PR Action (`#13`) | **Every Issue Gated by Controlled `OFF → ON` Ablation (`benchmarks/oss_eval/results/ablation/issue-{4..9,13,14}.json`)**: `#4` pure-refactor zero drift (`Δ Recall = 0`, `Δ FP = 0`, `-11.8%` latency); `#5` Suite 2 Tier C **`90% → 100%` (`20/20`, `0 FP`)**; `#6` `CONFIRMED_REAL_BUG` **`0 → 11`**, `INCONCLUSIVE` **`21 → 9`**, deeper bugs unmasked **`0 → 3`**; `#7` 5-lang guided data-plane replay **`0% → 100%` (`14/14`, `0 FP`, `28/28` valid traces)**; `#8` 12 real Go/Java OSS repos (`5,037` files, `0` parse errors) alert density **`-10.9%` Dev / `-12.1%` Blind Hold-Out**; `#9` `215 ms` workspace index / `62.3 ms` p50 save-to-diag; `#14` live Chromium Playwright **`6/6` RED → `6/6` GREEN**, Recall **`16.7% → 100%`**, `0` OSS FP regression; `#13` Linux/macOS/Windows CI **4/4 green** (`15.96–23.98 MiB` stripped binaries, `34 ms` PR Action E2E) + 9-Pillar CI **5/5 green**. |
| **v0.7.0 *(Shipped ✅)*** | Full Compiled `spec/ledger.ilvm` Takeover & Self-Hosted `diff_gate_v1` (`#15`), Pure SMT-LIB 2.6 Backend (`z3`/`cvc5` `k-induction`), `CompactStateTable` BFS, `--cache` Incremental Monorepo Scan & `0-alloc` Perf Gate (`#18`), Zero-PII OTel/Structured-Log Trace Ingest & Live `--shadow-probe` (`#17`), Differential Base-Contract Regression Oracle (`#24`), First-Class Kernel `guarded_by(mu)` Lock-Set Semantics & 5-Language Protocol Parity (`#21`–`#25`) | **Every Issue Gated by Controlled `OFF → ON` Ablation (`issue-{15,17,18,21..25}.json`) + 6-Job 9-Pillar CI (`#48296688292`) & 4-Job Cross-Platform CI (`#48296688145`)**: `#15` `43/43` compiled ledger zero-drift + `9/9` diff-gate mutants killed; `#18` live Z3 `PROVED_UNBOUNDED`, `2.39×` faster BFS, `10k`-file `--cache` `0.177s` / `16.3 MB` RSS, `0` allocs / `1.92 ns/step`; `#17` `221k–604k ev/s` OTel/log ingest (`100%` `secret<T>` redaction); `#24` `Suite 2` Zero-Spec `k=1` `20%→75%` / `k=2` `60%→90%`, `val1` `23.1%→30.8%` (`100%` Spec); `#25` kernel `guarded_by(mu)` Z3-proved, `30/70` blind `Juliet Java` `65.8%→94.7%` (`100%` Spec), `ASPLOS Go` `12→18 TP` (`81.8%` Prec), `7,010` OSS files net `-6` alerts (`0` parse errors). |
| **v1.0.0 *(Shipped ✅ — Tracked in `#2`, `#10`–`#12`, `#16`, `#19`, `INV-ILVM-47..50`)*** | Sandboxed Proof Bundles & Randomized Compiler TV/Lowering Fuzzer (`#2`), Composable User-App × Middleware + Elle Audit (`#10`), Multi-File `.ilvm` Imports + `ilvm fmt` + `100%` Rich Spans (`#16`), Tier-3 `--emit python` 5-Lang Closure (`#19`), 6-Kernel Extension Soundness + 10-Pack `--lib-model` + 4-Layer Ledger + Frozen `transition_kernel` (`INV-ILVM-47..50`), Production `mabox` Dogfooding (`#11`), and **`v1.0.0` Stable Contract Freeze** (`#12`, `docs/v1.0-compatibility.md`) | **Full `v0.5.0 → v1.0.0` Single-Commit Rollup (`benchmarks/oss_eval/results/ablation/v1.0.0-rollup.json`)** across **30** ablation JSONs + **6-Job 9-Pillar Minimal-TCB CI** + **4-Job Cross-Platform CI**. |
| **v1.1.0 *(Current Release ✅ — 100% Backwards-Compatible SemVer Minor)*** | First-class `hidden` state fields + `reveals(...)` observability clauses (`E_HIDDEN_GHOST`, `E_REVEALS_NOT_HIDDEN`, `E_REVEALS_UNKNOWN_FIELD`, idempotent `ilvm fmt`), `check_hidden_non_interference` 2-Safety verification in `ilvm-core` & `ilvm check --check-hidden` / `--hyper hidden-non-interference`, fail-closed strong-bisimulation equivalent-mutant detection in `ilvm check --mutate`, and 4-way quantitative baseline (`benchmarks/baseline_comparison/`, ILVM vs TLC 2.19 / Stateright / Quint) | Full workspace test suite + `0` Clippy warnings + compiled ledger/purity self-dogfooding + `INV-ILVM-24` zero drift + downstream `ilvm-rlvr` compatibility verified; zero breaking changes against `docs/v1.0-compatibility.md`. |

### Grounded 3-Layer Strategy Against State-Space Explosion

1. **Small-Scope Exhaustive BFS** *(Jackson's Alloy Small-Scope Hypothesis; AWS Newcombe et al., CACM 2015; Emerson & Kahlon Cutoff Theorems)*: 2–3 actors × 2–3 objects catches the vast majority of distributed bugs in milliseconds.
2. **Deterministic Simulation Testing (DST) + Swarm Testing** *(FoundationDB, SIGMOD 2021; TigerBeetle VOPR; Groce et al., ISSTA 2012)*: Seamless seed-reproducible (`--seed u64`) 100k–1M step simulation when BFS hits `max_states`.
3. **Symbolic & Unbounded Proofs** *(Bradley IC3/PDR, VMCAI 2011; Padon et al. Ivy EPR, PLDI 2016; Konnov et al. Apalache, OOPSLA 2019; AWS Cedar + Lean 4, OOPSLA 2024)*: Export `FlowIR` to Z3 (`SMT-LIB`) and Lean 4 for arbitrary integer/graph induction.

### Equivalence Mapping to the TLA+ Ecosystem

| TLA+ Ecosystem Component | ILVM Equivalent | Roadmap Milestone |
| :--- | :--- | :--- |
| `.tla` specification language | `.ilvm` + `FlowIR` (6 core primitives) | v0.1 → v0.3 |
| **TLC** (explicit BFS + concurrency + Liveness) | **`ilvm-core` built-in pure-Rust model checker** (parallel BFS + symmetry/POR + multi-actor network + Tarjan SCC Liveness) | v0.1 Safety → v0.3 TLC bridge → **v0.4 native replacement** |
| **Apalache** (symbolic model checker) | `FlowIR → SMT-LIB` (real CI-verified `z3` / `cvc5`) | **v0.8.0 (`#18`)** |
| **TLAPS** (unbounded theorem prover) | `FlowIR → Lean 4` (Pillars 6–9 + 6 independent kernels) | **v0.5.0 (Shipped ✅)** → `#2` |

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

### Phase 4.5 — v0.5.0: Formal Contract Monotonicity, Relational Translation Validation, Effect-Isolated RV Shadowing, Formalized `.ilvm` Ledger & Occam's Razor 6-Verb CLI *(Shipped ✅)*

> **Goal**: Elevate `ilvm` into a **strictly formal, 100%-compiled, De-Bruijn-minimal Verification Kernel** covering the complete formal-methods lifecycle for AI-assisted engineering, verified refactoring/optimization, and live-system migrations (both **same-language** and **cross-language "Parallel-Ship"**) — replacing informal Markdown/heuristic gates with exact mathematical relations (semantic entailment, stutter-invariant bisimulation, Abadi-Lamport refinement, type-and-effect shadow non-interference, and Liskov-Wing behavioral subtyping) while shrinking the CLI from 20 commands to **6 orthogonal verbs**.

**P0 Must-Haves**:

1. **Semantic Contract Monotonicity, Formal Vacuity & Abstraction-Precision Soundness (`INV-ILVM-34`)**:
   - **Semantic Invariant Entailment (`CONTRACT_WEAKENED`)**: Rather than brittle syntactic diffing of comments, check logical entailment $\Phi_{\text{head}} \models \Phi_{\text{base}}$ directly over the finite abstract state domain $\mathcal{D}$ (reusing `ilvm-core::checker::eval_expr`). Whenever $\exists s^* \in \mathcal{D} : \Phi_{\text{head}}(s^*) \land \neg \Phi_{\text{base}}(s^*)$ (covering `@ilvm-invariant`, mined relational `assert!`/`debug_assert!`, and compiled ledger obligations) — or whenever a liveness property `P ~> Q` is dropped/relaxed — block CI with the **exact witnessing counterexample state $s^*$**.
   - **Formal Vacuity & Mutant Kill-Set Monotonicity (`MUTATION_SCORE_REGRESSED`)** *(Beer et al., CAV 1997; Kupferman & Vardi, CAV 1999)*: Reject PRs whose mutant kill-set strictly shrinks ($K_{\text{head}} \subsetneq K_{\text{base}}$) or introduces unreachable obligations/antecedents.
   - **Abstraction-Precision & Effect-Alphabet Monotonicity (`VERIFICATION_COVERAGE_REGRESSED`)** *(Cousot & Cousot, POPL 1977; Clarke et al., CAV 2000)*: Close CEGIS Oracle-Overfitting & verifier-gaming loopholes mathematically:
     - Downgrading a counterexample from `EXACT` to `SYMBOLIC` is an **abstraction-precision loss**, never a `FIXED` proof;
     - Dropping tracked state variables ($V_{\text{base}} \setminus V_{\text{head}} \neq \emptyset$), turning flows unreachable (`UNREACHABLE_FLOW`), or omitting observable external `perform` effect checkpoints ($\Sigma_{\text{eff}}^{\text{base}} \setminus \Sigma_{\text{eff}}^{\text{head}} \neq \emptyset$, catching hardcoded stub shortcuts) raises an explicit soundness-regression gate.
   - **Bidirectional Non-Vacuous CEGAR Witnesses**: When `--verify-repro` runs with `--base`, require every concrete regression trace $\pi$ to prove both falsification and satisfaction: $M_{\text{base}} \not\models_\pi \varphi \;\land\; M_{\text{head}} \models_\pi \varphi$.
   - **Formal Seam Proof Summary (`--format seam`)**: Compact Markdown + Mermaid PR review summary displaying reachable state/transition/effect-alphabet deltas, semantic entailment & kill-set verdicts, proof strength (`EXACT` / `CEGAR-CONFIRMED` / `SYMBOLIC` / `VERIFICATION_COVERAGE_REGRESSED`), and behavioral-change boundaries for human sign-off at the seam.

2. **Relational Translation Validation — Stutter-Invariant Bisimulation & Abadi-Lamport Refinement (`EquivLens` + Bounded Concrete Dual-Run — `INV-ILVM-35`)**:
   - **Zero-Duplicate-Engine Relational Kernel (`EquivLens` on `ilvm-core::hyper`)** *(Pnueli, Siegel & Singerman, TACAS 1998; Milner 1989; Lamport $\square[N]_v$; Abadi & Lamport, TCS 1991; Barthe et al., POPL 2011)*: Extend existing `check_refinement_equivalence` (`crates/ilvm-core/src/hyper.rs`) with a **statically type-checked mapping lens** $\mathcal{L} = (\pi_{\text{obs}}, \rho_{\text{ev}})$ (reusing `upgrade.rs` lens semantics) and **stutter-invariance ($\tau$-closure across internal steps between observable `@checkpoint` / `Idle` boundaries)** so cross-language and refactored implementations never fail spuriously on step-granularity differences. Supports two exact formal modes:
     - `--mode bisim`: **Weak / Stutter-Invariant Observational Bisimulation** ($M_1 \approx_{\mathcal{L}} M_2$) proving pure refactors, lock-free/bitmask optimizations, and 1-to-1 Parallel-Ship migrations preserve identical observable event alphabets and state projections;
     - `--mode refine`: **Abadi-Lamport Refinement + Happy-Path Bisimulation** ($M_2 \sqsubseteq_{\mathcal{L}} M_1 \;\land\; M_2^{\text{ok}} \approx_{\mathcal{L}} M_1^{\text{ok}} \;\land\; R_{\text{fault}}(M_2) \subsetneq R_{\text{fault}}(M_1)$) — formally closing the loop on `ilvm`'s own `adt_refactors` (`ADT_BUNDLE`, `ADT_NEST`, `ADT_MUTEX_ENUM`, `ADT_LIFECYCLE_ENUM`) and targeted bugfixes by proving 100% happy-path preservation while strictly eliminating torn/ghost states.
   - **Unified Across All 4 Parity Workflows**:
     1. **Spec ↔ Spec**: `ref.ilvm ↔ opt.ilvm` optimization equivalence;
     2. **Same-Language Refactor / Optimization / ADT-Folding Parity**: `old.rs:A ↔ new.rs:B` (across Rust/TS/Python/Go/Java, or zero-boilerplate `git base ↔ head`);
     3. **Cross-Language "Parallel-Ship" Migration Parity**: `old.py:OldClass ↔ new.rs:NewStruct` (or TS/Go/Java ↔ Rust), projecting both sides via 5-language `fsm-extract` into unified `FlowIR`;
     4. **Moving-Target Dual-Change CI Gate (`--parity-manifest`)**: Whenever `base → head` alters a legacy implementation's `FlowIR`, CI automatically verifies its parallel twin remains bisimilar/refining (or requires a compiled ledger exemption).
   - **Bounded Concrete Translation Validation (`--emit parity-replay`, `<1s` Inner-Loop Falsification)**:
     - Extends Tier 2.8 `repro.rs` to run the **same concrete input sequence + injected `@checkpoint` environment outcomes** side-by-side against unmodified `A` and `B`, closing the data-plane abstraction gap (catching silent serialization/arithmetic non-equivalence):
       - **Same-language fast path**: single-process, single-file harness loading `A` and `B` together (`mod old`/`mod new`, dual `importlib`/ESM `import`), sharing native concrete inputs in memory;
       - **Cross-language unified path**: feeds identical JSONL inputs & recorded/scripted `@checkpoint` environment responses into both language runners and checks equivalence via `ilvm trace diff`.

**P1 Must-Haves**:

3. **Formal Runtime Verification (RV), Type-and-Effect Shadow Isolation & Information-Flow Quotienting (`ilvm trace diff` — `INV-ILVM-36`)**:
   - **Type-and-Effect Shadow Non-Interference (Preset on Existing Effects, 0 New Core Syntax)**: Reuses existing `mutating` vs. `readonly` + `requires_cap(...)` in `validate.rs` (no new language keyword) to statically verify that shadowed execution paths emit zero non-idempotent mutating side effects ($\text{Effects}(\text{shadow}) \subseteq \text{ReadOnly} \cup \text{ShadowSafe}$) — formally preventing "Hollow Dot" production incidents (double-billing / double rate-limit).
   - **Low-Security Observational Projection (`secret<T>` Information-Flow Non-Interference)**: Extends `ilvm`'s unified JSONL trace schema (shared across `observe()`, `trace check/cov/mine/diff`, and `--counterexamples-dir`) with optional `features: [...]` stratum tags and `digest: { piece, len, hash, first_diff_offset }` structural digests — statically erasing `secret<T>` / high-security payloads so emitted logs and agent work orders carry **zero PII**.
   - **I/O Automata Environment Factorization** *(Lynch & Tuttle)*: Factors external nondeterminism at `@checkpoint` inputs; fixing the recorded environment trace $\omega_{\text{env}}$ reduces $(M_{\text{old}} \| \omega_{\text{env}}, M_{\text{new}} \| \omega_{\text{env}})$ to deterministic trace-equivalence verification.
   - **Pure `ilvm-core::trace_diff` Quotienting Engine (Zero I/O, Zero External Deps)**:
     - **First-Divergent-Checkpoint Equivalence Classes**: partitions paired `(old.jsonl, new.jsonl)` counterexamples into canonical equivalence classes $[c] = (\text{cp}, \text{piece}, \text{first\_diff\_offset}, \text{len\_old}, \text{len\_new}, \text{outcome\_pair})$, collapsing $10^5$ duplicate logs into 1 canonical work order ranked by live hit frequency;
     - **Causal Prefix-Masking Partial Order ($c_A \prec c_B$)**: tracks downstream checkpoints shadowed by an upstream divergence so resolving $c_A$ cleanly distinguishes newly unmasked downstream $c_B$ from regressions;
     - **Feature-Stratified A/B Trace-Set Clearance (`--baseline` vs. `--candidate`)**: compares shadow corpora under identical `features` strata to confirm target equivalence-class elimination; surviving witnesses export automatically into `--counterexamples-dir` and `trace cov`.
   - **Zero-Alloc `observe()` Shadow Probe Mode**: Generated Rust/TS/Go/Java `observe()` monitors gain an optional zero-PII shadow JSONL emitter adhering to the unified schema.

4. **Formalized `.ilvm` Obligation Ledger & Compiled Behavioral Subtyping (Liskov & Wing, *TOPLAS 1994* — `INV-ILVM-37`)**:
   - **Zero `FlowIR` Bloat — Thin Compiled Ledger + Standard `.ilvm` Contracts**: Upgrade the invariant ledger from an uncompiled Markdown table into a **first-class compiled `spec/ledger.ilvm`** with only minimal top-level binding declarations (`obligation`, `bind implements Trait => Contract`, `exempt`), natively readable by both humans and agents (`ilvm check spec/ledger.ilvm`). Markdown tables (such as `invariants.md`) become a generated read-only view (legacy `ledger-check` retained only for compatibility).
   - **Compiled Behavioral Subtyping (Reusing `INV-ILVM-35`'s Refinement Kernel)**: Interface/trait behavioral contracts are written as **ordinary `.ilvm` modules** (0 new `FlowIR` primitives, full expressiveness of the 6 core primitives: `invariant`, `WF`/`SF` `eventually`, `quorum`, `secret<T>`). `workspace.rs` resolves all implementing types (Rust `impl Trait`, TS/Java `implements`/`extends`, Python subclasses, Go embedded interfaces) and checks $C \models \text{Inv}_I \land C \models \text{Live}_I$ (and optionally $C \sqsubseteq_{\mathcal{L}} I$) directly via the `EquivLens` refinement kernel.
   - **Strict Fail-Closed Compilation**:
     - Every binding and contract passes the full `ilvm-core` lexer → parser → typechecker → validator (field/type mismatches fail at compile time with `E_UNKNOWN_FIELD` / type errors);
     - **Zero-Target Vacuity Error (`E_VACUOUS_CONTRACT_SCOPE`)**: if a `bind` target trait/interface/module matches `0` concrete implementations (e.g., after a rename), compilation fails closed — never silent green;
     - **Typed Exemptions & Canonical Diagnostic Fingerprints**: every diagnostic across `check`, `diff`, and `trace diff` carries a stable, line-number-independent structural fingerprint ID, and any accepted divergence or long-lived upstream blocker must be declared as a typed `exempt` entry in `ledger.ilvm` (auditable and protected against unapproved weakening).

5. **Occam's Razor 6-Verb CLI Consolidation & Minimal TCB Hygiene (De Bruijn Criterion — `INV-ILVM-38`)**:
   - Collapses all **20 legacy subcommands + all v0.5 capabilities** into **6 orthogonal top-level verbs** mirroring the 6 irreducible core primitives — with **0 new top-level commands** and **100% backward-compatible hidden aliases** for all 20 legacy command names:

   | Core Verb | Orthogonal Responsibility | Legacy Commands Subsumed (Kept as Aliases) | v0.5 Formal Capabilities Hosted |
   | :--- | :--- | :--- | :--- |
   | **`ilvm check`** | Single-target formal verification (auto-dispatches `.ilvm`, `cluster`, compiled ledger/contracts, source dirs) | `check`, `validate` (`--static`), `cluster-check`, `mutate` (`--mutate`), `compose` (`--compose`/`--pair`), `hyper-check` (`--hyper non-interference\|crash`), `fsm-check`, `fsm-scan` (`--fast`/`--purity`), `ledger-check` | Compiled `.ilvm` ledger & Liskov-Wing behavioral subtyping (`E_VACUOUS_CONTRACT_SCOPE`); bidirectional non-vacuous `--verify-repro`; canonical fingerprint IDs |
   | **`ilvm diff`** | Any relational two-system / two-version comparison, upgrade, bisimulation, or refinement proof | `diff` (`v1 ↔ v2`), `fsm-check --diff-base`, `fsm-check --sync`, `hyper-check --mode equivalence` | Semantic entailment `CONTRACT_WEAKENED` ($\Phi_{\text{head}} \models \Phi_{\text{base}}$), `VERIFICATION_COVERAGE_REGRESSED`, `--format seam`, stutter-invariant `EquivLens` (`--mode bisim\|refine`), `--parity-manifest` dual-change CI gate |
   | **`ilvm trace`** | Formal Runtime Verification & trace lifecycle (`check \| cov \| mine \| diff`) | `trace-check`, `trace-coverage`, `trace-mine` | `trace diff` zero-PII equivalence-class quotienting, causal prefix-masking order, feature-stratified A/B clearance |
   | **`ilvm extract`** | Abstraction projection from code or logs into `.ilvm` | `fsm-extract`, `fsm-scan --scaffold`, `trace-mine --emit-ilvm` | Unified single extraction entry point |
   | **`ilvm build`** | Forward verified codegen, concrete falsification harnesses, diagrams, rendered ledger views & monitors | `build`, `graph` (`--emit mermaid`), `traces` (`--emit traces`), `test-harness` (`--emit harness`), `--emit-repro`/`--emit-replay` | `--emit parity-replay` (same-language in-process & cross-language JSONL bounded concrete translation validation); zero-PII `observe()` shadow probe; optional Markdown ledger rendering |
   | **`ilvm inspect`** | Read-only IR & LLM grammar introspection | `inspect`, `grammar` (`--grammar`) | Pure read-only inspection |

   - **Minimal TCB & Modularity Hygiene**: Split oversized orchestration/extraction files (`crates/ilvm-cli/src/main.rs`, `crates/ilvm-scan/src/extract.rs`) into cohesive modules while preserving `crates/ilvm-core` as a minimal, zero-I/O, zero-external-dependency, deterministic `#![forbid(unsafe_code)]` Trusted Computing Base.

**v0.5 Hard Exit Criteria *(Verified ✅)***:
- **Semantic Entailment & Anti-Vacuity Red-Team Suite (`INV-ILVM-34`)**: 100% detection across red-team agent-gaming PRs (semantic predicate relaxation producing concrete witness state $s^*$, deleted `@ilvm-invariant`, dropped `assert!`, `EXACT -> SYMBOLIC` precision loss, dropped tracked state variable, omitted `perform` effect checkpoint, mutant kill-set regression, vacuous green repro test), with 0 false positives on legitimate clean fixes/refactors;
- **Stutter-Invariant Bisimulation & Abadi-Lamport Refinement E2E (`INV-ILVM-35`)**:
  - Same-language `--mode refine` formally proves $M_2 \sqsubseteq_{\mathcal{L}} M_1 \land M_2^{\text{ok}} \approx_{\mathcal{L}} M_1^{\text{ok}}$ + strict fault-state elimination after applying `ilvm`'s own `ADT_BUNDLE` / `ADT_MUTEX_ENUM` refactors on real OSS classes (even across differing internal $\tau$-step counts), while `--mode bisim` catches 1-line semantic regressions;
  - Cross-language Python/TS ↔ Rust translation validation catches both control-plane FSM non-bisimulation (BFS in `<100ms`) and silent data-plane serialization non-equivalence (live `--emit parity-replay` in `<1s`);
- **Effect-Isolated, Zero-PII RV Quotienting Suite (`INV-ILVM-36`)**: Static rejection of non-shadow-safe `mutating` calls on shadow paths; on a 10,000-trace synthetic shadow corpus with overlapping bugs, causal prefix masking, and `secret<T>` payloads: zero PII leakage, exact equivalence-class quotienting ranked by hit count, accurate downstream unmasking, and deterministic feature-stratified A/B clearance;
- **Compiled `.ilvm` Ledger & Liskov-Wing Behavioral Subtyping Suite (`INV-ILVM-37`)**: Self-dogfooded compiled `spec/ledger.ilvm` passes `ilvm check` with 0 errors; cross-class trait/interface contract verifies all conforming implementations and catches a violating subclass automatically; renaming the target interface triggers Fail-Closed `E_VACUOUS_CONTRACT_SCOPE`;
- **6-Verb CLI & Backward-Compatibility Gate (`INV-ILVM-38`)**: All 6 canonical verbs + all 20 legacy aliases pass end-to-end CLI tests with 0 regressions across existing v0.1–v0.4 suites and 0 clippy warnings.

---

### Phase 5 — v0.5.0 Completion, Real Existing-Repo Breakthrough (`v0.6.0`), Composable Systems (`v0.7.0`), Scale & Dogfooding (`v0.8.0`) → `v1.0.0` *(Active — Tracked in GitHub Issues `#1`–`#20`)*

> **Honest Realignment**: With the **9-Pillar Minimal-TCB Formal Trust Gate** shipped (`#1`, closed ✅ — moving all 4 code emitters, `lower.rs`, and the Lean C++ kernel out of the TCB via 6 independent proof kernels), the highest-leverage remaining gaps are **real-world existing-repository verification** (closing the `9.1%` historical PR Zero-Spec ceiling documented in [`benchmarks/oss_eval/AGENT_LOOP_BENCHMARK.md`](../benchmarks/oss_eval/AGENT_LOOP_BENCHMARK.md)), codebase modularity (`extract.rs` 12k LOC / `main.rs` 6k LOC), cross-platform CI/release packaging, and disciplined per-issue **Ablation Metric Gates** (`AGENTS.md` §3). We explicitly sequence these into incremental releases rather than jumping straight to `v1.0.0`:

#### Track A — Formal Verification & TCB Minimization
- **`#1` (`v0.5.0` — Shipped ✅)**: Pillar 9a (4-Lang Real-Source TV, catching real TS Bug `D14`) + Pillar 9b (Event-Labeled Certified CPS Lowering) + Pillar 9c (6-Kernel Paranoid Proof Attestation: `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`), 112 theorems zero-`sorryAx`, 100% green in public CI.
- **`#2` *(Closed ✅ — Hardened Minimal-TCB, Sandboxed Proof Bundle & Randomized Compiler Fuzzer)*:** Linux `bwrap`-sandboxed (`--require-sandbox`) & standalone zero-elaborator `.ndjson` proof-cone export/verification (`--export-out`, `--from-export`, `verify_proof_bundle.sh` + `PROOF_BUNDLE_SHA256SUMS.txt` archived 90 days in CI), 4-layer anti-vacuity rejection of 0-declaration exports (`D27`), plus Csmith-style randomized `.ilvm` compiler TV (Rust/TS/Go/Java) & certified CPS lowering fuzzer (`185/185` zero-`sorryAx` across seeds `20260409` + `20260410`, discovering & fixing 12 real discrepancies `D15`–`D27`).

#### Track B — Engineering, Real Existing-Repo Verification & Developer Experience
- **`v0.5.0` Release Hygiene *(Shipped ✅)***:
  - **`#3` *(Closed ✅)*:** Option A cleanup (removing unverified/overlapping `cert.rs`, `cutoff.rs`, `emit/smt.rs` and premature `v1.0` labels), 0 Clippy warnings (`-D warnings`), roadmap realignment, `AGENTS.md` Ablation Metric Gate, `v0.5.0` baseline snapshot, and `v0.5.0` tag cut.
- **`v0.6.0` Real Existing-Repo Verification Breakthrough & Cross-Platform Distribution *(Shipped ✅)***:
  - **`#4` *(Closed ✅ — Refactor P0)*:** Split monolithic `crates/ilvm-scan/src/extract.rs` (12k LOC) and `crates/ilvm-cli/src/main.rs` (6k LOC) into cohesive modules with verified zero-drift ablation (`Δ Recall = 0`, `Δ FP = 0`, `-11.8%` latency).
  - **`#5` *(Closed ✅ — Extractor Semantics)*:** Returned cleanup closures (`S2-11` Playwright), cross-object delegation (`S2-15` `mcp-py::Client::__aexit__`), and multi-object coordination → Suite 2 Tier C **`90.0% (18/20) → 100.0% (20/20), 0 FP`**.
  - **`#6` *(Closed ✅ — True Predicate-Lifting CEGAR)*:** Branch-predicate lifting (`graph_lint.rs`), concrete `@ilvm-invariant` evaluation in `repro.rs`, and constructor/DI concretization → `CONFIRMED_REAL_BUG` **`0 → 11`**, `INCONCLUSIVE` **`21 → 9`**, deeper bugs unmasked **`0 → 3`**, `0` false confirmations.
  - **`#7` *(Closed ✅ — Data-Plane Replay Bridge)*:** Control-plane guided stateless zero-`Clone` replay/DST across 5 languages → **`0.0% (0/14) → 100.0% (14/14), 0 FP`**, `28/28` valid `trace check` + `trace cov`, deterministic seed replay.
  - **`#8` *(Closed ✅ — Go & Java Blind OSS Benchmark)*:** Uncontaminated Dev + permanently Blind Hold-Out benchmark across 12 real OSS Go/Java repos (`5,037` files, `0` parse errors, `48` PRs) + precision hardening → alert density **`-10.9%` Dev / `-12.1%` Blind Hold-Out**, `0` recall drop.
  - **`#14` *(Closed ✅ — Frontend / Browser Async FSM Suite)*:** 6 alpha-invariant React/Vue/DOM/WebSocket/AbortController lifecycle semantics backed by zero-mock live Chromium Playwright (`6/6` Buggy RED → `6/6` Fixed GREEN) → Recall **`16.7% → 100.0%`**, Specificity **`83.3% → 100.0%`**, `0` OSS FP regression.
  - **`#9` *(Closed ✅ — Project-Wide Multi-File `ilvm lsp`)*:** Wired `lsp.rs` into `workspace.rs` for cross-file resolution (`215 ms` cold index, `62.3 ms` p50 save-to-diag), debounced burst coalescing, real LSP quick-fixes, and thin VS Code / Zed extensions (`editors/`).
  - **`#13` *(Shipped ✅ — Cross-Platform CI, Prebuilt Releases, SARIF & PR Action)*:** Linux/macOS/Windows CI (`4/4` green, `15.96–23.98 MiB` stripped binaries), automated 5-target GitHub Releases + `SHA256SUMS.txt` + Homebrew formula (`packaging/homebrew/ilvm.rb`), pure-stdlib OASIS SARIF 2.1.0 (`--format sarif`), and 1-step reusable GitHub PR Action (`action.yml`, `34 ms` E2E).
- **`v0.7.0` *(Shipped ✅ — Self-Hosting, Real SMT, Production Trace RV, Differential Base-Contract Oracle & Kernel Lock-Set)*:**
  - **`#15` *(Closed ✅ — Full Compiled Ledger & Self-Hosting)*:** Migrated 100% of `INV-ILVM-1..43` into compiled `spec/ledger.ilvm` with zero-drift read-only `spec/invariants.md` (`--verify-markdown`) and expanded pragmatic self-hosting (`INV-ILVM-24`/`43`) to `spec/diff_gate.ilvm` → `crates/ilvm-cli/src/diff_gate_v1/` (`9/9` mutants killed, 0 purity violations, live `OnViolation::FailFast` RV).
  - **`#18` *(Closed ✅ — Real SMT, Compact BFS, Monorepo Cache & 0-Alloc Gate)*:** Pure quantifier-free SMT-LIB 2.6 backend (`ilvm smt`, `ilvm check --smt`, live Z3 `k-induction` `PROVED_UNBOUNDED` CI job), `CompactStateTable` BFS (`2.39×` faster), `--cache` content-hashed incremental monorepo scan (`10,008` files 1-file edit `0.177s`, `16.3 MB` RSS), and `#[global_allocator]` `0` alloc / `1.92 ns/step` CI perf gate.
  - **`#17` *(Closed ✅ — Zero-PII Production RV Trace Bridge)*:** Pure OTel OTLP JSON (`221k ev/s`) & structured log (`604k ev/s`) → ILVM JSONL adapter (`ilvm trace ingest`, `100%` `secret<T>` redaction) and fixed live `--shadow-probe` (`observe_shadow_jsonl` + `Machine::current_checkpoint()`).
  - **`#21`–`#25` *(Closed ✅ — Kernel `guarded_by(mu)` Lock-Set, 5-Language Protocol Parity & Differential Base-Contract Oracle)*:** First-class `ilvm-core` kernel `guarded_by(mu)` semantics (BFS + Z3 `PROVED_UNBOUNDED`), Differential Base-Contract Oracle (`Suite 2` zero-spec `k=1` `20%→75%` / `k=2` `60%→90%`, `val1` `23.1%→30.8%`), frozen `30/70` third-party blind splits (`NIST Juliet Java` 70% blind `65.8%→94.7%` at `100%` Spec; `ASPLOS Go` `12→18 TP`, `81.8%` Prec; `7,010` OSS files net `-6` alerts, `0` parse errors).
- **`v0.8.0 → v1.0.0` *(Shipped ✅ — Hardened Minimal-TCB, Composable Middleware, `.ilvm` Ergonomics, Python Codegen, Kernel Soundness & Dogfooding)*:**
  - **`#2` *(Closed ✅ — Sandboxed Proof-Export Bundle & Randomized Compiler TV/Lowering Fuzzer)*:** Linux `bwrap`-sandboxed (`--require-sandbox`) / decoupled `.ndjson` proof-cone verification (`--export-out`, `--from-export`, zero-ILVM `verify_proof_bundle.sh`) archived in 90-day SHA-256 CI bundles + 4-layer anti-vacuity hardening (`D27`) + Csmith-style randomized `.ilvm` compiler/emitter TV (4 langs) & certified CPS lowering fuzzer (`D15`–`D26` discovered & fixed, `100%` zero-`sorryAx`).
  - **`#10` *(Closed ✅ — Composable User-App × Middleware Checking, 4-Lang Port TCKs & Jepsen/Elle Audit)*:** Graduated standalone `consistency.rs`/`middleware.rs` (`INV-ILVM-41`) to pure IR-to-IR `--env storage:rc|si|ser|eventual|linearizable,cache:lookaside|lookaside-fenced,queue:at_least_once|at_least_once_idempotent|partition_fifo` composition on arbitrary user `.ilvm` apps (`0% → 100%` Recall across 6 injected middleware bugs, `0/9` FP on fixed variants, `3.25 ms` avg), complete 4-family (`Storage`/`Cache`/`Queue`/`Lease`) × 4-language (`Rust`/`TS`/`Go`/`Java`) live-executed Port TCKs + 16 thin `--adapter postgres,redis,kafka,etcd` skeletons (`GuardedPort<P>` `+3.03 ns/tx` / `+2.77%` overhead), and Jepsen/Elle (`rw-register` + `list-append`) JSONL DSG/Linearizability auditing (`1.7–11.1 ms` up to `500` txs, `issue-10.json`).
  - **`#16` *(Closed ✅ — Multi-File `.ilvm` Imports, Canonical `ilvm fmt` + LSP & 100% Rich Span Diagnostics)*:** Pure zero-I/O `SourceResolver` / `MapResolver` + CLI/LSP `FsSourceResolver` supporting shared library `.ilvm` files, diamond/transitive imports (`4`-file diamond check `9.04 ms`, `20`-file chain `5.69 ms`), cycle/conflict/shadowing detection (`4/4` negative controls, `0` `ilvm-core` purity violations); deterministic AST-based `ilvm fmt [--check] [--stdout]` + LSP `textDocument/formatting` (`16/16 = 100%` idempotent, `100%` comment-preserving, `100%` semantic equivalence across `examples/` + `spec/` at `2.30 ms` avg); and rustc-style `-->`/`:::` underlined snippets, cross-file secondary spans & Levenshtein `"did you mean?"` hints pushing static span coverage **`75.6% → 100.0%` (`205/205`)** and remediation hint coverage **`0.0% → 100.0%` (`205/205`)** (`issue-16.json`).
  - **`#19` *(Closed ✅ — Tier-3 Python Codegen, Differential TCK & 5-Language Live CI Closure)*:** Pure zero-dependency stdlib-only Python 3 emitter (`crates/ilvm-core/src/emit/python.rs`, `--emit python`, `dataclasses`, `(str, Enum)`, `Secret[T]` `<REDACTED>`, `quorum(k of n)`, `forall`/`exists`, `observe()` RV monitor, `Port`/`InMemoryPort`, `drive_with_port`, `migrate_from_vN`) + `ilvm test-harness --lang python --run` + live 5-language CI closure (`Rust`, `Node 24 TS`, `Python 3`, `Go`, `Java` in `run_cross_oracle.py` & `formal-trust-gate.yml`): **`60/60` (`100%`)** flagship 5-lang TCK matrix (`12/12` per lang; Python `26.33 ms` avg, `605.7k steps/s`), **`40/40`** Pillar 4 random-fuzz + repo Python TCK (`seed=20260402`), **`7/7`** official `tlaplus/Examples` Python TCK (`159.14 ms`), exact step-by-step DRT on self-hosted `cegar_verifier`/`diff_gate`, `+0.31 s` CI marginal wall-clock, `0` `ilvm-core` purity violations (`issue-19.json`).
  - **`#11` *(Closed ✅ — Production Downstream Dogfooding)*:** Live adoption on `mabox` (9 Rust specs + 15 contiguous commits) & `mabox-lab` (TS): `3/10 → 10/10` FVDD specs passing (`57` crash points, `quorum_wal` `1.19 ns/step` zero-alloc), scoped diff extraction cutting PR seam-gate median latency `7,190 ms → 781 ms` (`9.21×`, `2 → 0` FPs, `15/15 PASS`), and live `--shadow-probe` + `ilvm trace diff` compressing `300` raw divergences into `2` canonical fingerprints (`150×`) at `435k–501k ev/s` with `0` PII leaks (`issue-11.json`).
- **`v1.0.0` Convergence Gate (`#12` — Shipped ✅)**:
  - Frozen `.ilvm` 6-primitive syntax, 6-verb CLI surface & exit codes, `fp:` diagnostic fingerprints, and unified JSONL trace schema with SemVer guarantees in [`docs/v1.0-compatibility.md`](v1.0-compatibility.md), backed by single-commit rollup script [`benchmarks/oss_eval/rollup_v1.py`](../benchmarks/oss_eval/rollup_v1.py) → `v1.0.0-rollup.json`.
- **`post-v1.0` Ecosystem Expansion (`#20`)**:
  - `tree-sitter-c` / `tree-sitter-cpp` scanner/extractor and zero-alloc C11 `--emit c` backend (explicitly non-blocking for `v1.0.0`).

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

### B2. Formal Contract Monotonicity, Translation Validation, RV Quotienting & Behavioral Subtyping Benchmarks (v0.5)

| Benchmark Scenario | Formal Relation / Mode | Key v0.5 Formal Capabilities Stress-Tested |
| :--- | :--- | :--- |
| **1. Red-Team Agent Gaming PRs** | Semantic Entailment $\Phi_{\text{head}} \models \Phi_{\text{base}}$ & Precision Monotonicity (`ilvm diff --base`) | Concrete weakening witness $s^*$, `MUTATION_SCORE_REGRESSED`, `EXACT -> SYMBOLIC` & dropped-`perform` `VERIFICATION_COVERAGE_REGRESSED`, bidirectional non-vacuous `--verify-repro`, `--format seam` |
| **2. Same-Language ADT Folding & Lock-Free Optimization** | Stutter-Invariant Bisimulation / Abadi-Lamport Refinement (`ilvm diff --mode bisim\|refine`) | Typed `EquivLens` + $\tau$-closure, $M_2 \sqsubseteq_{\mathcal{L}} M_1 \land M_2^{\text{ok}} \approx_{\mathcal{L}} M_1^{\text{ok}}$ + strict fault-state elimination on real `ADT_BUNDLE`/`ADT_MUTEX_ENUM` refactors, in-process `--emit parity-replay` |
| **3. Cross-Language "Parallel-Ship" API / Stream Migration** | Cross-Language Relational Translation Validation (`ilvm diff` + `--parity-manifest`) | 5-language `fsm-extract` → `FlowIR` stutter-invariant bisimulation, moving-target dual-change CI gate, `<1s` cross-language JSONL bounded concrete validation + `requires_cap` type-and-effect shadow isolation |
| **4. 10k-Trace Production Shadow & A/B Clearance** | I/O Automata Environment Factorization & RV Quotienting (`ilvm trace diff`) | `@checkpoint` replay boundary, zero-PII `secret<T>`/`digest` low-projection, $10^5 \to 1$ equivalence-class quotienting, causal prefix-masking order ($c_A \prec c_B$), feature-stratified `--baseline`/`--candidate` A/B clearance |
| **5. Compiled `.ilvm` Ledger & Liskov-Wing Subtyping** | Behavioral Subtyping $C \models \text{Inv}_I \land C \models \text{Live}_I$ (`ilvm check spec/ledger.ilvm`) | Self-dogfooded compiled `spec/ledger.ilvm`, cross-class trait/interface verification via `workspace.rs`, Fail-Closed `E_VACUOUS_CONTRACT_SCOPE` on renamed targets, typed auditable exemptions |

### C. Explicit Negative Controls (Scope Guardrails)

- **`PyTorch` Autograd / CUDA / TorchInductor** (95% numerical computing & compiler optimization);
- **`ClickHouse` SIMD vectorized execution & `MinIO` AVX-512 erasure math** (data-plane microarchitecture);
- **`Linux` RCU weak memory barriers, DMA/IRQ handlers & hardware driver quirks** (belongs to Rust-for-Linux, LKMM/Herd7, seL4, Verus);
- **Hard real-time continuous clock zones** (aviation/automotive CAN bus — belongs to UPPAAL, not ILVM).

---

## 7. Explicit Non-Goals

- **Never become a general-purpose systems language** or a heavyweight multi-database ORM/Outbox runtime framework.
- **Never build a custom SMT solver or rewrite `rustc` / CodeQL**.
- **Never embed LLM API calls, chat/Slack bots, or brittle agent orchestration loops inside `ilvm`**: keep `ilvm` a pure, sub-second, tamper-resistant Verification Signal Engine so external agent loops stay simple and scale automatically with model capability.
- **Never force P1/P2 ephemeral local state into `.ilvm`**.
- **Never compromise `ilvm-core` purity**: `crates/ilvm-core` stays zero-I/O, zero-external-dependency, deterministic, and `#![forbid(unsafe_code)]`, dogfooding every invariant in [`spec/invariants.md`](../spec/invariants.md).
