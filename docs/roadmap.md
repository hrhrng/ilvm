# ILVM Roadmap — From Zero-Intrusion FVDD Small Tools to a Verifiable Intent Language

> **Core Strategy**: Start with standalone, zero-dependency small tools that catch real state-machine bugs in existing codebases **today** (zero rewrite) — focus deeply on **Rust + TypeScript** first by reusing mature ecosystems (`syn`, `oxc_parser`, Z3, Lean 4, Quint/TLC, Semgrep), keep the language core razor-thin (**6 irreducible primitives**), and verify ILVM's own soundness at every stage.

---

## 1. Guiding Principles & Architectural Boundaries

1. **Small Tools First → Language Later (Zero-Friction Funnel)**  
   Teams rarely adopt a brand-new language on day one, but they *will* run a 0.1-second CLI (`ilvm fsm-scan`, `ilvm ledger-check`, `ilvm trace-check`) that uncovers hidden state-machine bugs in their existing Rust/TS repo immediately — and progressively migrate P0 cores into `.ilvm`.
2. **Two-Zone Security Architecture (`Sanctuary` vs. `Host I/O Shell`)**
   - **Inside the `.ilvm` Sanctuary (~5–10% of LOC, P0 cores)**: Persistent, cross-node, or security-critical control planes. Verified at compile time by construction.
   - **Outside in the Host I/O Shell (~90–95% of LOC, plus legacy repos)**: Storage engines, VMM/container runtimes, FUSE, HTTP proxies, SIMD/GPU data paths. Never rewritten in `.ilvm`, **permanently guarded by ILVM's small tools** so rogue implicit state machines, asymmetric cleanups, or `.await` cancel leaks cannot regrow.
3. **One Pure Core, Three Shell Commit Policies (No Artificial Split)**  
   ILVM emits **zero-dependency pure cores + thin Port interfaces (~30 LOC) + an in-memory reference Port** — never a heavyweight multi-database ORM/Outbox framework. One generated `step(state, input)` serves all three shell commit policies cleanly:
   - **Ephemeral / In-Memory**: 0 disk I/O (vLLM KV-block tables, Ray Plasma/slot pools, online RV monitors).
   - **Batched WAL / Group-Commit** *(TigerBeetle / Raft / FoundationDB style)*: 100k–1M TPS in-memory `step()` amortized into batched `fdatasync` commits — durable *and* ultra-high-throughput.
   - **Per-Step CAS + Outbox**: Single-transaction SQL/KV atomic state + outbox commit for low-frequency control planes (sandbox lifecycle, billing, approvals).
4. **Control-Plane FSM × Native Data-Plane**  
   In low-level systems (`mabox`, Ray Plasma, MinIO, vLLM, Linux kernel control paths), ILVM locks down **protocol & resource-lifecycle correctness at nanosecond cost**; native Rust/C++/CUDA handles zero-copy `mmap`, weak memory barriers (`Acquire/Release`), SIMD, and GPU kernels.
5. **LLVM-Style Language Extensibility (Rust + TypeScript First)**  
   `FlowIR`, the verifier, upgrade lenses, and JSONL trace tools are **100% language-neutral**. Mastering **Rust** + **TypeScript** first cuts engineering effort by ~70% while keeping future Go/Python/C/Java emitters and `tree-sitter` scanners thin plug-in adapters.
6. **Two-Ended Convergence & Companion Ecosystem**
   - [`hrhrng/fvdd-skill`](https://github.com/hrhrng/fvdd-skill): Soft architectural discipline for humans & AI agents.
   - [`hrhrng/ilvm`](https://github.com/hrhrng/ilvm): Hard executable CI tools & intent compiler.
   - Decoupled companions: protocol attack corpora (`fvdd-corpus`) and host runtime test suites (`Shuttle`, `Miri`, `Bolero`, `fast-check`, `cargo-mutants`).
7. **Reuse Mature Engines — Never Reinvent `rustc`, CodeQL, or Z3**  
   Use `syn` (Rust AST), `oxc_parser` (pure-Rust TS/JS AST, compiled into the single `ilvm` binary), `Semgrep` (L4 taint/dominator rules), `Quint/TLC` (transitional & cross-audit oracle), `Z3`/`cvc5` (SMT), and `Lean 4` (unbounded induction).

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
| **v0.2** | `ilvm-scan` (AST+CFG) & `trace-mine` | **Real-World Bug Recall Corpus** (known historical leaks/cancel bugs from `mabox`/`sdk-core`/`codex`) + **False-Positive Ceiling (< 5%)** on clean repos; **Parser Fuzzing** (`Bolero`) for zero panics. |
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

### Phase 2 — v0.2: Real AST/CFG Shell Radar (`Rust` + `TypeScript`) & Trace Mining

**P0 Must-Haves**:
1. **New crate `crates/ilvm-scan`** (keeps `ilvm-core` 100% zero-dep):
   - **Rust (`syn`) + TypeScript (`oxc_parser`)**: exact `struct`/`class` method-to-field read/write matrix;
   - **Asymmetric Init/Teardown & `?`/throw Early-Return Leak Detector**;
   - **Intra-Procedural Async `.await` Cancel-Safety CFG Check**;
   - **`--scaffold`**: auto-drafts a starter `.ilvm` file from a high-risk implicit FSM.
2. **Dynamic Trace Mining (`ilvm trace-mine <logs.jsonl>`)**: zero-dep, language-agnostic clustering of runtime JSONL logs into an observed Mermaid graph, spec diff, and `.ilvm` skeleton.
3. **AI-Native CEGIS Loop & Spec Anti-Vacuity**:
   - `ilvm grammar` (< 400-token LLM syntax card) + structured `--format json` Fix-It diagnostics across `check` / `diff` / `trace-check`;
   - **Permanent Counterexample Bank (`--counterexamples-dir`)**: `<1ms` historical replay before BFS;
   - Dead-flow / unreachable-checkpoint warnings + `ilvm mutate` (spec mutation testing).

*Stretch / Deferred*: `ilvm init` 5-ring scaffolding; standalone interactive dual-view (`business` / `engineering`) HTML graph export.

**v0.2 Exit Criteria**:
- Running `ilvm fsm-scan` (AST+CFG) on `mabox` + ≥ 2 real open-source Rust/TS repos uncovers **≥ 3 previously unknown real resource-leak, asymmetric-cleanup, or `.await` cancel-safety bugs** with `< 5%` false-positive rate.

---

### Phase 3 — v0.3: Production `.ilvm` Core, `quorum`, Zero-Alloc Codegen & Differential TCK

**P0 Must-Haves**:
1. **Complete the 6 Core Primitives in `FlowIR`**:
   - Value types (`struct`, `map<K, V>`, `Option`, `Result`, bounded `list`, `secret<T>`), pure `fn`, `forall` / `exists`;
   - Unified **`quorum(k of n)`** structured concurrency (`1 of n` = race, `n of n` = all);
   - 3-class `IoOutcome` (`Ok | Rejected(code) | Ambiguous`) + `mutating idempotent(op_id)` vs. non-idempotent + `requires_cap(...)` + adversarial **`StaleRead`** on `readonly stale_allowed`;
   - Logical timers & TrueTime 3-state leases (`Valid | Expired | Uncertain`) with Lamport boundary-jumping;
   - Checkpoint interrupts (`on <event> while @label`) & **bidirectional canary rollback (`v1 ↔ v2`)** in `ilvm diff`.
2. **High-Performance Unified Codegen & Online RV Monitor**:
   - In-place `&mut self`, `u64` bitmask sets, stack/callback zero-heap effects, `--no-std` table-driven Rust profile, and unified `step()` + `observe()` + `OnViolation::{Log, FailFast}` (plus `criterion` 0-alloc / `<50ns` CI gate).
3. **Thin Port Interfaces & Differential TCK (`ilvm test-harness`)**:
   - Auto-generate thin Port traits/interfaces (~30 LOC), **Reference In-Memory Port + Multi-Backend Differential Oracle TCK + Outbox Crash-Point Simulator**, and one-click export of any counterexample to a host `#[test]` / `vitest` regression test (no bloated ORM/Outbox framework).
4. **4-Way Translation Validation + `cargo-mutants`** gating `ilvm-core` itself.

*Stretch / Deferred*: Transitional `ilvm verify --backend quint|tlc|lean` runner before v0.4 lands.

**v0.3 Exit Criteria**:
- Replace **≥ 2 real P0 state machines in `mabox`** with `.ilvm`-generated Rust passing 100% of tests + mutation gates at **0 allocs/step & <50ns/step**;
- Ship **1 end-to-end TypeScript Agent Harness reference** (`quorum` tool calls + stop cancel + pure-`fn` permission check + `secret<T>`).

---

### Phase 4 — v0.4: Native Rust Distributed/Liveness Verifier (TLC Replacement), DST & Contracts

**P0 Must-Haves**:
1. **Native Pure-Rust Distributed Model Checker**:
   - `actor` / `cluster` topology over an adversarial network (reorder, duplicate, drop, partition, crash-restart);
   - Parallel BFS + canonical fingerprinting + **Symmetry Reduction** + **Partial-Order Reduction (POR)**;
   - **Native Liveness (`eventually`)**: Tarjan SCC + Weak (`WF`) / Strong (`SF`) Fairness, including **Anvil (OSDI 2024) ESR** controller convergence;
   - **Seed-Reproducible DST + Swarm Testing Fallback (`--seed N`)** when BFS truncates;
   - **Cross-Verifier Differential Suite against Official TLC/Quint** validating ILVM's native checker.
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

*Experimental / Post-v1.0 Plug-Ins*: Restricted Rust/TS subset frontends (only if real users outgrow `.ilvm` syntax); thin `emit/{go,python,c}.rs` backends (verified via `ilvm traces` DRT) and `tree-sitter-{go,python,c}` adapters in `crates/ilvm-scan`.

---

## 6. Open-Source Self-Check Benchmark Matrix

### A. Static Radar Self-Check (`ilvm fsm-scan` AST+CFG — v0.2)

| Ecosystem | Target Open-Source Repos | Primary Bug Classes to Hunt |
| :--- | :--- | :--- |
| **Rust Systems & Infra** | `openma-ai/mabox`, `temporalio/sdk-core`, `tikv/raft-rs`, `firecracker-microvm/firecracker`, `qdrant/qdrant`, `quinn-rs/quinn`, `hyperium/hyper`, `risingwavelabs/risingwave` | Multi-`bool`/`Option` implicit lifecycles, asymmetric init/teardown & `?` leaks, pooled-slot security resets, async `.await` cancel-safety |
| **TypeScript Agents & Workflows** | `openai/codex`, `temporalio/sdk-typescript`, `modelcontextprotocol/typescript-sdk`, `cline/cline` | Concurrent tool-call cancellation, approval/permission bypass, dangling pending-RPC maps, unguarded `AbortSignal` cleanup |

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
