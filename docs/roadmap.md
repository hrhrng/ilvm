# ILVM Roadmap — From Zero-Intrusion FVDD Small Tools to a Verifiable Intent Language

> **Core Strategy**: Start with standalone, zero-dependency small tools that catch real state-machine bugs in existing codebases **today** (zero production code rewrite) — then progressively assemble into an executable, model-checked intent language whose generated cores are **correct by construction**.

---

## 1. Guiding Principles & Ecosystem Boundaries

1. **Small Tools First → Language Later (Zero-Friction Funnel)**  
   No engineering team adopts a brand-new programming language on day one. Teams *will* run a 0.1-second CLI (`ilvm fsm-scan`, `ilvm ledger-check`, `ilvm trace-check`) that surfaces hidden state-machine bugs in their existing Rust/TS/Go repo immediately — and naturally migrate their highest-risk P0 cores into `.ilvm` over time.
2. **Two-Zone Security Architecture (`Sanctuary` vs. `Host I/O Shell`)**
   - **Inside the `.ilvm` Sanctuary (~5–10% of LOC, P0 cores)**: Persistent, cross-node, security/isolation-critical state machines. Verified at compile time by construction (types, capability whitelist, mandatory Fail-Closed `Ambiguous`, CALM monotonicity, exhaustive fault/cancel model checking, rolling-upgrade lenses). Retrofitting linters are unnecessary inside generated code.
   - **Outside in the Host I/O Shell (~90–95% of LOC, plus legacy repos)**: Database drivers, VMM/container runtimes, FUSE, HTTP proxies, CLI. Never rewritten in `.ilvm`, **permanently guarded by ILVM's small tools** so AI agents and engineers cannot quietly grow rogue multi-`bool` state machines, leak handles across `.await`, or drift from the verified core.
3. **Control-Plane FSM × Native Data-Plane (Works for Low-Level Systems Too)**  
   ILVM is **not** limited to CRUD web apps. In OS/storage/AI-infra engines (e.g., `ext4`/`ublk`/`uffd` block & page lifecycles, microVM slot pools, `vLLM` KV-cache block allocation), ILVM governs the **control-plane & resource-lifecycle FSM**, while native Rust/C/CUDA executes the hot data path through explicit `Effect` and typed token contracts.
4. **Two-Ended Convergence (`fvdd-skill` + `ilvm` + Companion Ecosystem)**
   - [`hrhrng/fvdd-skill`](https://github.com/hrhrng/fvdd-skill): Soft architectural methodology & AI coding discipline (works on any repo immediately).
   - [`hrhrng/ilvm`](https://github.com/hrhrng/ilvm): Hard executable & CI enforcement toolsuite converging with `fvdd-skill` (e.g., `ilvm init` scaffolding the 5-ring FVDD layout).
   - Companion repos (kept strictly decoupled): protocol attack corpora (`fvdd-corpus`: HTTP CL.TE, WS MSB63, S3 XML, zip-slip seeds) and host-side runtime harnesses (`Shuttle`, `Miri`, `CancelAfterPolls`, `cargo-mutants` in host `*-verify` crates).
5. **Never Reinvent `rustc`, CodeQL, or Z3**  
   Build only what tightly leverages `FlowIR` (native Rust model checking, CPS checkpoints, upgrade lenses, trace validation/mining, lightweight AST/intra-procedural CFG radar). Bridge to or export for mature external engines for unbounded theorem proving (Lean 4), SMT solving (Z3 / cvc5), and whole-program taint (CodeQL / Semgrep).
6. **Honest Modeling Boundary (Refinement Gap)**  
   Humans (assisted by AI) remain responsible for the irreducible 20%: choosing the abstraction boundary and defining business/security invariants. ILVM eliminates the other 80%: exhaustive fault/concurrency exploration, rolling-upgrade preservation, and long-term spec-vs-code drift.

---

## 2. Analysis & Verification Stack (What Belongs Where)

| Layer | Capability | Role in ILVM |
| :--- | :--- | :--- |
| **L1 — Lexer / Structural Scan** | Zero-dep purity gate (`--purity-check`), explicit FSM enum inventory, mutated `bool`/`Option` radar | **Shipped (v0.1)** in `ilvm-core::fsm_scan` |
| **L2 — Real AST (`syn` / `tree-sitter`)** | Exact `impl` method-to-field read/write matrix, **asymmetric init/teardown leak detection**, `.ilvm` starter scaffolding | **Planned (v0.2)** in separate `crates/ilvm-scan` (`ilvm-core` stays zero-dep) |
| **L3 — Intra-Procedural CFG** | **Async `.await` cancel-safety** (state mutated / resource held across `.await`), `?` early-return cleanup leaks | **Planned (v0.2)** in `crates/ilvm-scan`; whole-program semantics bridged if needed |
| **L4 — Dataflow / Dominator / Taint** | Checking storage ports never bypass `validate_fence` or `tenant_id` | **Planned (v0.4)** via rule export from `.ilvm` contracts to Semgrep / CodeQL |
| **L5 — Dynamic Trace Mining** | Language-agnostic clustering of runtime JSONL logs into observed Mermaid graphs & candidate `.ilvm` specs | **Planned (v0.2)** in `ilvm-core` (`ilvm trace-mine`) |
| **L6 — Exhaustive, Symbolic & Unbounded Verification** | Native Rust TLC/Stateright-class BFS + Symmetry + Tarjan SCC Liveness + DST; SMT (Z3) & Lean 4 for unbounded proofs | **Partial (v0.1 BFS + Quint/Lean emit)** → **v0.3–v1.0** |

### Equivalence Mapping to the TLA+ Ecosystem

| TLA+ Ecosystem Component | ILVM Equivalent | Roadmap Milestone |
| :--- | :--- | :--- |
| `.tla` specification language | `.ilvm` + `FlowIR` (and v1.0 Rust/TS subset frontends) | v0.1 prototype → v0.3 full types → v1.0 host subsets |
| **TLC** (explicit-state BFS + concurrency + Liveness) | **`ilvm-core` built-in pure-Rust model checker** (parallel BFS + symmetry/POR + multi-actor network + Tarjan SCC Liveness) | v0.1 single-flow Safety → v0.3 optional TLC bridge → **v0.4 native full replacement** |
| **Apalache** (symbolic model checker) | `FlowIR → SMT-LIB` (Z3 / cvc5) | **v1.0 (L6)** |
| **TLAPS** (unbounded theorem prover) | `FlowIR → Lean 4` | v0.1 emitter stub → **v0.3 / v1.0 (L6)** |

---

## 3. Phased Milestones

### Phase 1 — v0.1: Zero-Intrusion FVDD Small Tools & `FlowIR` Core *(Shipped ✅)*

Implemented, dogfooded on `ilvm` itself (`INV-ILVM-1..12`), and verified read-only against a 279k-LOC Rust systems codebase (`mabox`):

- **Stage-1 Zero-Intrusion Small Tools**:
  - `ilvm ledger-check`: Audits Markdown invariant ledgers for duplicate IDs, required prefixes, missing anti-vacuity cases, and broken file path references.
  - `ilvm fsm-scan`: Comment/raw-string/`#[cfg(test)]`-safe Rust radar (explicit FSM enums, confirmed-mutated `bool`/`AtomicBool`/`Option<T>` implicit state machines, `#[allow(clippy::struct_excessive_bools)]` detection, JSON output, and 19-rule Sans-I/O `--purity-check`).
  - `ilvm trace-check`: Zero-intrusion JSONL runtime log validator (`start`, `effect_ok`, `effect_rejected`, `effect_ambiguous`, `effect_cancel`) catching skipped effects, state drift, and monotonic regressions.
  - `ilvm trace-coverage`: Defeats happy-path-only trace vacuity by measuring checkpoint & `(checkpoint, outcome)` fault-branch coverage against the BFS reachable universe with CI threshold gates.
- **Stage-2 `FlowIR` Proof-of-Concept**:
  - `.ilvm` frontend + CPS lowering to named versioned `@checkpoint` frames (`Clone + Eq + Ord + Hash`).
  - Compile-time Fail-Closed `Ambiguous` enforcement, CALM `monotonic` checks, Effect capability whitelist.
  - Built-in Multi-shot BFS (`Ok`, `Rejected`, `Ambiguous(applied=false|true)`, `Cancel(applied=true)`) with shortest business-language counterexamples.
  - `ilvm diff` (`v1 → v2` rolling-upgrade lens & invariant preservation across all reachable `v1` states).
  - `ilvm graph` (Mermaid + red counterexample highlighting), `ilvm traces` (cross-language JSON DRT verified across `rustc` + `node`), and `ilvm build` (Rust, TypeScript, Quint, Lean 4, Mermaid).

---

### Phase 2 — v0.2: Deep Shell Radar (`ilvm-scan`), Trace Mining & AI/Business Ergonomics

**Goal**: Make ILVM the highest-ROI standalone audit & onboarding toolkit for existing distributed/async repositories, eliminate blank-page spec friction, and make AI agents first-class users.

- **New crate `crates/ilvm-scan` (Real AST + Lightweight CFG, `ilvm-core` remains zero-dep)**:
  - Parse Rust cleanly with `syn` (keeping L1 zero-dep fallback intact):
    - Bind every field read/write to its exact `struct` and `impl` method (eliminating same-file field-name collisions).
    - **Asymmetric Init/Teardown & `?`-Early-Return Detector**: Flag structs where setup methods populate $k$ flags or `Option<Handle>` fields while cleanup / abort / `Drop` / error-return paths clear fewer than $k$.
    - **Async `.await` Cancel-Safety Radar**: Build intra-procedural CFG over `async fn` bodies and flag mutations or acquired handles/slots held across `.await` suspension points without RAII `Drop` guards.
    - **Method-Level Transition Table & `--scaffold`**: Emit observed method transitions and auto-generate a starter `.ilvm` spec for human/AI review.
- **Dynamic Trace Mining (`ilvm trace-mine <trace1.jsonl> [trace2.jsonl ...]`)**:
  - Zero-dependency, language-agnostic clustering of real runtime JSONL logs into observed Mermaid state graphs, spec-vs-reality diffs, and candidate `.ilvm` skeletons.
- **AI-Native Cold-Start, CEGIS Counterexample Bank & Dual-View Visuals**:
  - `ilvm init`: Scaffold the 5-ring `fvdd-skill` directory structure (`spec/invariants.md`, layered pure core, CI gate hooks).
  - `ilvm grammar` / compact `llms.txt` (< 400 tokens) so any LLM writes valid `.ilvm` on the first shot.
  - Structured `--format json` diagnostics & Fix-It hints across `check`, `diff`, and `trace-check` for automated AI CEGIS repair loops.
  - **Permanent CEGIS Counterexample Bank (`--counterexamples-dir`)**: Automatically persist every discovered minimal counterexample and replay the entire historical bank in `<1ms` *before* running full BFS, guaranteeing monotonic non-regression (zero AI whack-a-mole).
  - `ilvm graph --view business|engineering` (plus zero-dep standalone HTML export) so non-technical PMs and engineers audit the exact same `FlowIR` and counterexample redlines.
- **Anti-Vacuity Spec Hygiene**:
  - Built-in unreachable-checkpoint / dead-flow warnings in `ilvm check`;
  - `ilvm mutate`: Automated spec mutation testing (dropping `@checkpoints`, weakening `requires`, breaking `Ambiguous` arms) to prove declared invariants are non-vacuous.

---

### Phase 3 — v0.3: Production `.ilvm` Language, Stateless `policy`, Capabilities, Timers & Host SDK

**Goal**: Make `.ilvm` expressive and ergonomic enough to replace real hand-written P0 cores (control-plane lifecycles, security policies, upload queues, VFS staging, slot pools) with Temporal-like developer experience.

- **`FlowIR` & Language Expressiveness**:
  - Composite value types: `struct`, `map<K, V>`, `Option<T>`, `Result<T, E>`, bounded `list<T>`.
  - **Stateless `policy` Declarations (Cedar-Style Security Core)**: Pure stateless decision functions (RBAC, tenant authorization, isolation tier matching, egress SSRF, quota evaluation) sharing the exact same typed domain with stateful `flow`s — directly targeting SMT (Z3) & Lean 4 unbounded proofs.
  - **5-Class `IoOutcome` & Idempotent vs. Non-Idempotent Dual-Track Fallback**:
    - Distinguish `Ok`, `Conflict` (CAS version conflict → safe re-read/retry), `Retryable` (guaranteed not applied), `Rejected` (permanent rejection), and `Ambiguous` (unknown).
    - Distinguish `mutating idempotent(op_id)` effects (may replay with the same `op_id` after `Ambiguous`) from non-idempotent `mutating` effects (compile-time forbidden to blindly retry or fail over without `Fence` or `Reconcile`).
  - **Explicit `ProviderCapabilities` (`requires_cap(...)`)**: Declare required Port capabilities (e.g., `ConditionalWrite`, `SerializableTx`) directly on `effects` so adapters can never silently downgrade semantics across backends.
  - Re-entrant / external interrupts while parked at checkpoints (e.g., `on cancel_requested while @copy_snapshot => ...`, operator abort).
  - **`secret<T>` Non-Leak Type**: Compile-time taint boundary forbidding credentials/tokens from entering error strings, logs, JSONL traces, or non-allowlisted effects.
  - **Deterministic Timers, Leases & Clock Skew** *(grounded in Gray-Cheriton Leases, Lamport's Real-Time TLA+, and TrueTime uncertainty intervals)*:
    - First-class logical `after(ttl)` timers and interval-typed lease checks (`Valid | Expired | Uncertain(clock_skew)`), mirroring ILVM's Fail-Closed `Ambiguous` model.
    - Safety model checking allows adversarial early/late timer firing (proving safety relies on `monotonic` fencing tokens, never lucky wall clocks), using discrete event-boundary clock jumping (`deadline - ε`, `deadline`, `deadline + ε`) to avoid state explosion.
- **Canary Coexistence & Bidirectional Upgrade Safety**:
  - Extend `ilvm diff` beyond forward `v1 → v2` to verify **bidirectional canary coexistence & rollback (`v1 ↔ v2`)** while old and new nodes share one persistent store.
- **Production Hardening, Temporal-Like Host SDK & Multi-Port TCK**:
  - **`ilvm build --prod-invariants fail-fast`**: Weave TigerBeetle-style O(1) release-active safety assertions directly into generated Rust/TS `step()` functions so impossible states fail fast rather than corrupting tenant data.
  - Thin `ilvm-runtime` adapters (Rust & TypeScript) implementing the **Persist-Before-Effect Outbox** pattern directly over generated pure FSMs.
  - **`ilvm test-harness`**: Auto-generate a **Reference In-Memory Port + Multi-Backend Differential Oracle TCK**, a **Persist-Before-Effect Outbox crash-point simulator** (verifying zero emitted effects on pre-commit crash and idempotent replay on post-commit crash), and one-click export of any counterexample into a host `#[test]` / `vitest` regression test.
- **Transitional External Verifier Runner (`ilvm verify --backend quint|tlc|lean`)**:
  - Invoke installed `quint` / `tlc` / `lake` in CI for multi-actor concurrency & temporal liveness before the native engine lands, translating counterexamples back to `.ilvm` lines.

---

### Phase 4 — v0.4: Native Distributed/Liveness Engine, Cross-Service Contracts & Hyperproperties

**Goal**: Embed TLC / Stateright-class algorithms natively inside `ilvm-core` on typed `FlowIR` (retiring JVM/TLC from the main path) and scale verification across service boundaries.

- **Native Pure-Rust Distributed Model Checker (TLC Replacement)**:
  - First-class `actor` / `cluster` topology declarations over an adversarial network (reorder, duplicate, drop, partition, node crash & durable restart).
  - Parallel BFS + canonical state fingerprinting + **Symmetry Reduction** + **Partial-Order Reduction (POR)**.
  - **Native Liveness & Fairness (`eventually` / `leads_to`)**: Tarjan Strongly Connected Components (SCC) with Weak (`WF`) and Strong (`SF`) fairness directly on `FlowIR` — 10–100x faster than JVM TLC with zero external dependencies.
  - **Deterministic Simulation Testing (DST) Fallback**: When massive state spaces hit `max_states`, seamlessly run seed-reproducible (`--seed N`) FoundationDB/TigerBeetle-style fault-injected simulation for 100k+ steps.
- **Cross-Service Assume-Guarantee Verification**:
  - Compositional `contract` imports so Service A's `effect` binds to Service B's `.ilvm` postconditions/invariants ($S_A + S_B$ complexity instead of $S_A \times S_B$ explosion), plus bounded joint composition for tightly coupled pairs (e.g., `control-plane × worker-node`).
- **Dual-Trace Hyperproperties (Non-Interference, Transparency & Optimization Equivalence)**:
  - **Multi-tenant non-interference**: `tenant A`'s actions can never alter `tenant B`'s observable projection or error codes across paired traces;
  - **Crash / Sleep Transparency**: Normal trace vs. trace with injected sleep/wake or crash/restore yields identical observable outputs;
  - **Reference-vs-Optimized Equivalence**: Verify an aggressively cached, batched, or compacted core remains observationally equivalent to its simple reference `.ilvm` specification.
- **L4 Host-Boundary Contract Exporters**:
  - Export Semgrep / CodeQL dominator & taint rules from `.ilvm` `tenant_scoped` and `requires fenced` declarations to catch host ports bypassing the generated core.
- **Pragmatic Self-Hosting Milestone**:
  - Dogfood `.ilvm` to write ILVM's own stateful orchestration pipelines (multi-backend verification coordinator & CI job workflows), while keeping low-level lexer/BFS hot loops in zero-dep native Rust.

---

### Phase 5 — v1.0: Host-Language Subset Frontends, L6 Unbounded Backends & IDE Loop

**Goal**: Erase the remaining ergonomics gap between everyday host languages and formal verification.

- **Host-Language Subset Frontends (Multi-Frontend → Single `FlowIR`)**:
  - Compile a restricted, pure subset of **TypeScript** and **Rust** directly into `FlowIR` (eliminating new-syntax friction for humans and LLMs alike).
- **L6 Symbolic, Timed-Zone & Unbounded Proof Backends**:
  - Direct `FlowIR → SMT-LIB` export (Z3 / cvc5 bounded symbolic checks, `k-induction` / IC3-PDR, and **Alur & Dill / UPPAAL-style DBM clock-zone constraints** for exact real-time bounded-skew proofs);
  - Complete **Lean 4** unbounded induction proof obligation export (e.g., arbitrary-depth DAG GC, non-interference);
  - Keep `--emit quint/tla` permanently as an **independent third-party cross-auditor** against bugs in ILVM's own checker.
- **Multi-Language AST Radar (`tree-sitter`)**:
  - Extend `crates/ilvm-scan` beyond Rust to TypeScript and Go.
- **Real-Time Editor & AI Feedback (`ilvm-lsp`)**:
  - Live inline counterexamples, live dual-view Mermaid flow graphs, and instant `Ambiguous` / `monotonic` / upgrade-break diagnostics on save.

---

## 4. Explicit Non-Goals

To stay strictly focused and prevent complexity bloat, ILVM will **never**:

- **Become a general-purpose systems programming language**: OS syscalls, `ext4`/block storage, SIMD, CUDA, FUSE, and VMM drivers belong in Rust/C/Zig.
- **Build a custom SMT solver or rewrite `rustc` / CodeQL**: Always bridge to or emit for established solvers and whole-program static analyzers.
- **Force P1/P2 ephemeral local state into `.ilvm`**: Connection backoff, parser buffers, and one-shot CLI state stay in ordinary host code; only P0 persistent, cross-node, or security-critical cores belong in `.ilvm`.
- **Compromise `ilvm-core` purity**: `crates/ilvm-core` remains zero-I/O, zero-external-dependency, deterministic, and `#![forbid(unsafe_code)]`, dogfooding every invariant in [`spec/invariants.md`](../spec/invariants.md) with paired positive and negative anti-vacuity tests.
