# ILVM Roadmap — From Zero-Intrusion FVDD Small Tools to a Verifiable Intent Language

> **Core Strategy**: Start with standalone, zero-dependency small tools that catch real state-machine bugs in existing codebases **today** (zero rewrite) — focus deeply on **Rust + TypeScript** first by reusing mature ecosystems (`syn`, `oxc_parser`, Z3, Lean 4, Quint/TLC, Semgrep), then expand effortlessly to other languages over the language-neutral `FlowIR`.

---

## 1. Guiding Principles & Architectural Boundaries

1. **Small Tools First → Language Later (Zero-Friction Funnel)**  
   Teams rarely adopt a brand-new language on day one, but they *will* run a 0.1-second CLI (`ilvm fsm-scan`, `ilvm ledger-check`, `ilvm trace-check`) that uncovers hidden state-machine bugs in their existing Rust/TS repo immediately — and progressively migrate P0 cores into `.ilvm`.
2. **Two-Zone Security Architecture (`Sanctuary` vs. `Host I/O Shell`)**
   - **Inside the `.ilvm` Sanctuary (~5–10% of LOC, P0 cores)**: Persistent, cross-node, or security-critical control planes. Verified at compile time by construction (types, capability whitelist, Fail-Closed `Ambiguous`, CALM monotonicity, exhaustive fault/cancel checking, upgrade lenses).
   - **Outside in the Host I/O Shell (~90–95% of LOC, plus legacy repos)**: Storage engines, VMM/container runtimes, FUSE, HTTP proxies, SIMD/GPU data paths. Never rewritten in `.ilvm`, **permanently guarded by ILVM's small tools** so rogue implicit state machines, asymmetric cleanups, or `.await` cancel leaks cannot regrow.
3. **One Pure Core, Three Shell Commit Policies (No Artificial Split)**  
   A generated `.ilvm` core exposes one deterministic, zero-I/O `step(state, input) -> (next_state, effects[])` (supporting `#![no_std]` zero-heap O(1) execution). Durability is a **pluggable shell commit spectrum**, not a separate language:
   - **Ephemeral / In-Memory**: 0 disk I/O (vLLM KV-block tables, Ray Plasma/slot pools, online RV monitors).
   - **Batched WAL / Group-Commit** *(TigerBeetle / Raft / FoundationDB style)*: 100k–1M TPS in-memory `step()` amortized into batched `fdatasync` commits — both durable *and* ultra-high-throughput.
   - **Per-Step CAS + Outbox**: Single-transaction SQL/KV atomic state + outbox commit for low-frequency control planes (sandbox lifecycle, billing, approvals).
4. **Control-Plane FSM × Native Data-Plane**  
   In low-level systems (`mabox`, Ray Plasma, MinIO, vLLM, Linux kernel control paths), ILVM locks down **protocol & resource-lifecycle correctness at nanosecond cost**; native Rust/C++/CUDA handles zero-copy `mmap`, weak memory barriers (`Acquire/Release`), SIMD, and GPU kernels.
5. **LLVM-Style Language Extensibility (Rust + TypeScript First)**  
   `FlowIR`, the verifier, upgrade lenses, and JSONL trace tools are **100% language-neutral**. Mastering **Rust** (systems/infra) + **TypeScript** (apps/full-stack/AI agents) first cuts engineering effort by ~70% while keeping future Go/Python/C/Java emitters and `tree-sitter` scanners thin plug-in adapters.
6. **Two-Ended Convergence & Companion Ecosystem**
   - [`hrhrng/fvdd-skill`](https://github.com/hrhrng/fvdd-skill): Soft architectural discipline for humans & AI agents.
   - [`hrhrng/ilvm`](https://github.com/hrhrng/ilvm): Hard executable CI tools & intent compiler (`ilvm init` scaffolds the 5-ring `fvdd-skill` layout).
   - Decoupled companions: protocol attack corpora (`fvdd-corpus`) and host runtime test suites (`Shuttle`, `Miri`, `Bolero`, `fast-check`, `cargo-mutants`).
7. **Reuse Mature Engines — Never Reinvent `rustc`, CodeQL, or Z3**  
   Use `syn` (Rust AST), `oxc_parser` (pure-Rust TS/JS AST, compiled into the single `ilvm` binary), `Semgrep` (L4 taint/dominator rules), `Quint/TLC` (transitional/audit verifier), `Z3`/`cvc5` (SMT), and `Lean 4` (unbounded induction).
8. **Occam's Razor — 7 Irreducible Core Primitives** *(stress-tested across mabox, MinIO, Hadoop, Ray, ClickHouse, vLLM, PyTorch, Codex, Linux, Temporal & Kubernetes)*  
   Resist syntax bloat. All target control planes compose from **7 orthogonal primitives**: (1) pure value types (`enum`/`struct`/`set`/`map`) + `forall`/`exists`; (2) CALM `monotonic`; (3) durable `@checkpoint` + `migrate v1 ↔ v2`; (4) Fail-Closed `effects` (`Ambiguous`/`Cancel`/`StaleRead`/`requires_cap`); (5) structured concurrency (`parallel`/`quorum(k of n)`/`race`); (6) stateless `policy`; (7) `invariant` + `eventually` (with adversarial timers, network & stale-cache faults).

---

## 2. Verification & Anti-State-Explosion Stack

### Equivalence Mapping to the TLA+ Ecosystem

| TLA+ Ecosystem Component | ILVM Equivalent | Roadmap Milestone |
| :--- | :--- | :--- |
| `.tla` specification language | `.ilvm` + `FlowIR` (and v1.0 Rust/TS subset frontends) | v0.1 → v0.3 → v1.0 |
| **TLC** (explicit-state BFS + concurrency + Liveness) | **`ilvm-core` built-in pure-Rust model checker** (parallel BFS + symmetry/POR + multi-actor network + Tarjan SCC Liveness) | v0.1 Safety → v0.3 TLC bridge → **v0.4 native replacement** |
| **Apalache** (symbolic model checker) | `FlowIR → SMT-LIB` (Z3 / cvc5) | **v1.0 (L6)** |
| **TLAPS** (unbounded theorem prover) | `FlowIR → Lean 4` | v0.1 stub → **v0.3 / v1.0 (L6)** |

### Grounded 3-Layer Strategy Against State-Space Explosion

Explicit BFS alone cannot exhaustively enumerate large clusters or unbounded `map<K, V>` graphs. ILVM explicitly combines three battle-tested academic & industry layers:

1. **Small-Scope Exhaustive BFS** *(Daniel Jackson's Alloy Small-Scope Hypothesis; AWS Newcombe et al., CACM 2015; Emerson & Kahlon Cutoff Theorems)*: Default exhaustive checking at small scopes (2–3 actors × 2–3 objects) catches the vast majority of distributed logic bugs in milliseconds.
2. **Deterministic Simulation Testing (DST) + Swarm Testing** *(FoundationDB, SIGMOD 2021; TigerBeetle VOPR; Groce et al., ISSTA 2012 Swarm Testing)*: When BFS hits `max_states`, fall back seamlessly to seed-reproducible (`--seed u64`) 100k–1M step fault-injected simulation toggling random subsets of faults per seed.
3. **Symbolic & Unbounded Proofs** *(Bradley IC3/PDR, VMCAI 2011; Padon et al. Ivy EPR, PLDI 2016; Konnov et al. Apalache, OOPSLA 2019; AWS Cedar + Lean 4, OOPSLA 2024)*: Export `FlowIR` to Z3 (`SMT-LIB`) for arbitrary integer/inductive proofs and to Lean 4 for unbounded graph/non-interference induction.

---

## 3. Phased Milestones (Strict P0 Must-Haves vs. Stretch + Hard Exit Criteria)

### Phase 1 — v0.1: Zero-Intrusion Small Tools & `FlowIR` Prototype *(Shipped ✅)*

- **Small Tools**: `ledger-check`, `fsm-scan` (L1 lexer + mutability/`Option`/clippy-suppression + `--purity-check` + JSON), `trace-check` (incl. `effect_cancel`), `trace-coverage`.
- **FlowIR Core**: CPS `@checkpoint` lowering, Fail-Closed `Ambiguous`, CALM `monotonic`, single-flow Multi-shot BFS, `diff` (`v1 → v2`), `graph` (Mermaid + red counterexamples), `traces` (cross-language DRT verified on `rustc` + `node`), `build` (Rust, TS, Quint, Lean 4, Mermaid).
- **Exit Criterion (Met ✅)**: Dogfooded on `ilvm` (`INV-ILVM-1..12`, 14/14 tests, 0 clippy warnings) and verified read-only on 279k-LOC `mabox` (0 purity violations across 28 pure-core files; 83/83 ledger paths verified; real implicit FSMs surfaced).

---

### Phase 2 — v0.2: Real AST/CFG Shell Radar (`Rust` + `TypeScript`) & Trace Mining

**P0 Must-Haves**:
1. **New crate `crates/ilvm-scan`** (keeps `ilvm-core` 100% zero-dep):
   - **Rust (`syn`) + TypeScript (`oxc_parser`)**: exact `struct`/`class` method-to-field read/write matrix.
   - **Asymmetric Init/Teardown & `?`/throw Early-Return Leak Detector**: flags setup paths populating $k$ flags/`Option` handles where abort/`Drop`/`finally`/error paths clear fewer than $k$.
   - **Intra-Procedural Async `.await` Cancel-Safety CFG Check**: flags state mutations or acquired resource handles held across `.await` without RAII/cleanup guards.
   - **`--scaffold`**: auto-drafts a starter `.ilvm` file from a discovered high-risk implicit FSM.
2. **Dynamic Trace Mining (`ilvm trace-mine <logs.jsonl>`)**: zero-dep, language-agnostic clustering of runtime JSONL logs into an observed Mermaid graph, spec diff, and `.ilvm` starter skeleton.
3. **AI-Native CEGIS Loop & Spec Anti-Vacuity**:
   - `ilvm grammar` (< 400-token syntax card for LLMs) + structured `--format json` Fix-It diagnostics across `check` / `diff` / `trace-check`;
   - **Permanent Counterexample Bank (`--counterexamples-dir`)**: replays all saved historical counterexamples in `<1ms` *before* BFS (zero AI whack-a-mole);
   - Dead-flow / unreachable-checkpoint warnings + `ilvm mutate` (spec mutation testing to catch vacuous invariants).

*Stretch / Deferred from v0.2*: `ilvm init` 5-ring scaffolding; standalone interactive dual-view (`business` / `engineering`) HTML graph export.

**v0.2 Exit Criteria**:
- Running `ilvm fsm-scan` (AST+CFG) on `mabox` + ≥ 2 real open-source Rust/TS repos uncovers **≥ 3 previously unknown real resource-leak, asymmetric-cleanup, or `.await` cancel-safety bugs** with low false-positive noise.

---

### Phase 3 — v0.3: Production `.ilvm` Core, Quorum Concurrency, Timers, Online RV Monitor & Host SDK

**P0 Must-Haves**:
1. **Production Language & `FlowIR` Expressiveness**:
   - Value types: `struct`, `map<K, V>`, `Option<T>`, `Result<T, E>`, bounded `list<T>`, and **`secret<T>`** (compile-time non-leak taint boundary).
   - **Structured Concurrency & Quorum Primitives**: `parallel` fan-out, **`quorum(k of n)`** (MinIO EC / HDFS replication), and `race` / cancellation (Codex parallel tools / Ray gather).
   - **Stateless `policy` Declarations (Cedar-Style)**: pure decision functions sharing types with `flow`s (auth, RBAC, isolation, egress SSRF).
   - **5-Class `IoOutcome` (`Ok | Conflict | Retryable | Rejected | Ambiguous`)** + `mutating idempotent(op_id)` vs. non-idempotent dual-track fallback + explicit **`ProviderCapabilities` (`requires_cap(...)`)** + **Adversarial `StaleRead` Fault Injection** on `readonly stale_allowed` effects (modeling K8s Informer stale caches, DB read-replica lag, Redis stale reads, and S3 eventual-consistency listings without new syntax).
   - **Timers, Leases & Clock Skew** *(Gray-Cheriton Leases + Lamport Real-Time boundary jumping + TrueTime `Valid | Expired | Uncertain(clock_skew)`)*.
   - External interrupts while parked at checkpoints (`on <event> while @label`) & **bidirectional canary rollback (`v1 ↔ v2`)** in `ilvm diff`.
2. **Linux `kernel/trace/rv/`-Inspired Codegen & Runtime Hardening**:
   - **`--no-std` / `--emit rust-table`**: zero-heap, fixed-capacity, O(1) table-driven Rust FSMs suitable for high-frequency schedulers and kernel/embedded modules;
   - **Online Monitor × Reactor (`Log | Block | FailFast`)**: embeddable zero-copy out-of-band monitor subscribing to existing `tracing` / OpenTelemetry events, plus `--prod-invariants fail-fast` (TigerBeetle style).
3. **Ergonomic Rust & TS Host SDK + Multi-Port TCK (`ilvm test-harness`)**:
   - Thin adapters for Ephemeral, Batched-WAL, and Persist-Before-Effect Outbox commit policies;
   - Auto-generated **Reference In-Memory Port + Multi-Backend Differential Oracle TCK + Outbox Crash-Point Simulator**, plus one-click export of any counterexample to a Rust `#[test]` / TS `vitest` regression test.

*Stretch / Deferred from v0.3*: Transitional `ilvm verify --backend quint|tlc|lean` runner for multi-actor concurrency & Liveness before v0.4 lands.

**v0.3 Exit Criteria**:
- Replace **≥ 2 real P0 state machines in `mabox`** with `.ilvm`-generated Rust passing 100% of existing tests + mutation gates with zero latency regression;
- Ship **1 end-to-end TypeScript Agent Harness reference** (parallel tool calls + stop cancellation + permission policy) using generated TS code + `ilvm-runtime`.

---

### Phase 4 — v0.4: Native Rust Distributed/Liveness Verifier (TLC Replacement), DST & Cross-Service Contracts

**P0 Must-Haves**:
1. **Native Pure-Rust Distributed Model Checker (Retiring JVM/TLC from Main Path)**:
   - First-class `actor` / `cluster` topology over an adversarial network (reorder, duplicate, drop, partition, crash-restart);
   - Parallel BFS + canonical fingerprinting + **Symmetry Reduction** + **Partial-Order Reduction (POR)**;
   - **Native Liveness (`eventually` / `leads_to`)**: Tarjan SCC + Weak (`WF`) / Strong (`SF`) Fairness directly on `FlowIR` (zero JVM, 10–100x faster than TLC), including **Anvil (OSDI 2024) ESR (Eventually Stable Reconciliation)** patterns for cluster controllers;
   - **Seed-Reproducible DST + Swarm Testing Fallback (`--seed N`)** when state spaces exceed BFS bounds.
2. **Cross-Service Assume-Guarantee Verification**:
   - Compositional `contract` imports ($S_A + S_B$ complexity) + bounded joint verification for tightly coupled pairs (`control × worker`).
3. **Dual-Trace Hyperproperties**:
   - Multi-tenant non-interference, crash/sleep transparency, and reference-vs-optimized core equivalence.

*Stretch / Deferred from v0.4*: L4 Semgrep YAML dominator/taint rule exporter from `.ilvm` contracts; pragmatic self-hosting of ILVM's own multi-backend verification orchestrator.

**v0.4 Exit Criteria**:
- Model and exhaustively verify (Safety + Liveness + DST 100k steps) **one MinIO-style Erasure-Coding Quorum write + heal flow** and **one Ray Plasma-style shared-memory object Pin/Evict/Spill lifecycle** purely with native `ilvm` (zero JVM/TLC required).

---

### Phase 5 — v1.0: Rust/TS Subset Frontends, L6 Unbounded Backends & Multi-Language Expansion

**P0 Must-Haves**:
1. **Host-Language Subset Frontends**: compile restricted pure subsets of **Rust** and **TypeScript** directly into `FlowIR` (eliminating new-syntax friction for humans & LLMs).
2. **L6 Symbolic, Timed-Zone & Unbounded Backends**:
   - Direct `FlowIR → SMT-LIB` (Z3 / cvc5 bounded symbolic checks, `k-induction`/IC3-PDR, and **Alur & Dill / UPPAAL DBM clock-zone constraints**);
   - Full **Lean 4** unbounded induction proof obligation export;
   - Keep `--emit quint/tla` permanently as an **independent third-party cross-auditor**.
3. **Real-Time IDE / AI Loop (`ilvm-lsp`)**: live counterexamples and dual-view Mermaid graphs on save.

*Extensibility (Post-v1.0 Plug-Ins)*: Thin `emit/{go,python,c}.rs` backends (automatically verified via `ilvm traces` cross-language DRT) and `tree-sitter-{go,python,c}` adapters in `crates/ilvm-scan`.

---

## 4. Open-Source Self-Check Benchmark Matrix (开源系统自检基准)

To keep ILVM grounded in real systems instead of synthetic demos, every milestone is benchmarked against real open-source codebases and canonical subsystems:

### A. Static Radar Self-Check (`ilvm fsm-scan` AST+CFG on Real Repos — v0.2)

| Ecosystem | Target Open-Source Repos | Primary Bug Classes to Hunt |
| :--- | :--- | :--- |
| **Rust Systems & Infra** | `openma-ai/mabox`, `temporalio/sdk-core`, `tikv/raft-rs`, `firecracker-microvm/firecracker`, `qdrant/qdrant`, `quinn-rs/quinn`, `hyperium/hyper`, `risingwavelabs/risingwave` | Multi-`bool`/`Option` implicit lifecycles, asymmetric init/teardown & `?` leaks, pooled-slot security resets, async `.await` cancel-safety |
| **TypeScript Agents & Workflows** | `openai/codex` (TS/Rust harness), `temporalio/sdk-typescript`, `modelcontextprotocol/typescript-sdk`, `cline/cline` | Concurrent tool-call cancellation, approval/permission bypass, dangling pending-RPC maps, unguarded `AbortSignal` cleanup |

### B. End-to-End `.ilvm` Modeling & Codegen Benchmarks (v0.3–v1.0)

| Benchmark Subsystem (Inspired By) | Key ILVM Capabilities Stress-Tested |
| :--- | :--- |
| **1. `mabox` Sandbox Migration, VFS Barrier & `PooledSlot`** | Single-active fencing, `v1 ↔ v2` canary rollback, multi-backend differential TCK, multi-tenant non-interference |
| **2. `MinIO` Erasure-Coding Quorum Write & Heal / `HDFS` NameNode HA** | `quorum(k of n)` fan-out, partial-disk `Ambiguous` healing, lease fencing under clock skew, Liveness convergence |
| **3. `Ray` Plasma Shared-Memory Object Lifecycle & Distributed Refcount** | `#![no_std]` zero-heap O(1) core, prevent premature eviction (`SIGBUS`), client-crash orphan cleanup, Small-Scope BFS + DST |
| **4. `Codex` Coding Agent Harness** | TypeScript codegen, `parallel`/`race` tool calls, mid-turn `Cancel`, `policy` non-escalation, `secret<T>` non-leak |
| **5. `ClickHouse` ReplicatedMergeTree Queue / `vLLM` KV-Block Scheduler / Linux `rv` Monitor** | Batched-WAL Group-Commit & Ephemeral high-TPS modes, O(1) table-driven online `Monitor × Reactor` (`Log \| FailFast`) |
| **6. `Kubernetes` Controllers & `Temporal` Server (`Shard` / `MutableState`)** | `StaleRead` Informer fault injection, `resourceVersion`/`RangeID` CAS (`Conflict`), `Finalizer` & Anvil ESR Liveness, `map<Id, SubState>` + `forall` composition, multi-DB TCK |

### C. Explicit Negative Controls (Where ILVM Must NOT Over-Claim)

Regularly sanity-check scope discipline against three negative controls where ILVM is **not** the primary lever:
- **`PyTorch` Autograd / CUDA / TorchInductor kernels** (95% numerical computing & compiler optimization);
- **`ClickHouse` SIMD vectorized execution & `MinIO` AVX-512 erasure math** (data-plane microarchitecture);
- **`Linux` RCU weak memory barriers, DMA/IRQ handlers & hardware driver quirks** (belongs to Rust-for-Linux, LKMM/Herd7, seL4, and Verus).

---

## 5. Explicit Non-Goals

- **Never become a general-purpose systems language**: OS syscalls, `ext4`/block I/O, SIMD, CUDA, and VMM drivers stay in native Rust/C/C++.
- **Never build a custom SMT solver or rewrite `rustc` / CodeQL**: Always bridge to mature solvers and whole-program analyzers.
- **Never force P1/P2 ephemeral local state into `.ilvm`**: Only P0 persistent, cross-node, or security-critical cores belong in `.ilvm`.
- **Never compromise `ilvm-core` purity**: `crates/ilvm-core` stays zero-I/O, zero-external-dependency, deterministic, and `#![forbid(unsafe_code)]`, dogfooding every invariant in [`spec/invariants.md`](../spec/invariants.md).
