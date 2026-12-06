# ILVM Roadmap — From Zero-Intrusion FVDD Small Tools to a Verifiable Intent Language

> **Core Strategy**: Start with standalone, zero-dependency small tools that catch real state-machine bugs in existing codebases **today** (zero production code rewrite) — then progressively build up to an executable, model-checked intent language whose generated cores are **correct by construction**.

---

## 1. Guiding Principles & Boundaries

1. **Small Tools First → Language Later (Zero-Friction Funnel)**  
   No engineering team adopts a brand-new programming language on day one. Teams *will* run a 0.1-second CLI (`ilvm fsm-scan`, `ilvm ledger-check`, `ilvm trace-check`) that surfaces hidden state-machine bugs in their existing Rust/TS/Go repo immediately — and naturally migrate their highest-risk P0 cores into `.ilvm` over time.
2. **Two-Zone Security Architecture (`Sanctuary` vs. `Host I/O Shell`)**
   - **Inside the `.ilvm` Sanctuary (~5–10% of LOC, P0 cores)**: Persistent, cross-node, security/isolation-critical state machines. Verified at compile time by construction (types, capability whitelist, mandatory Fail-Closed `Ambiguous`, CALM monotonicity, exhaustive fault/cancel model checking, rolling-upgrade lenses). Retrofitting linters are unnecessary inside generated code.
   - **Outside in the Host I/O Shell (~90–95% of LOC, plus legacy repos)**: Database drivers, VMM/container runtimes, FUSE, HTTP proxies, CLI. Never rewritten in `.ilvm`, **permanently guarded by ILVM's small tools** so AI agents and engineers cannot quietly grow rogue multi-`bool` state machines, leak handles across `.await`, or drift from the verified core.
3. **Never Reinvent `rustc`, CodeQL, or Z3**  
   Build only what tightly leverages `FlowIR` (native Rust model checking, CPS checkpoints, upgrade lenses, trace validation/mining, lightweight AST/intra-procedural CFG radar). Bridge to or export for mature external engines for unbounded theorem proving (Lean 4), SMT solving (Z3 / cvc5), and whole-program taint (CodeQL / Semgrep).
4. **Honest Modeling Boundary (Refinement Gap)**  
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
| **L6 — Exhaustive, Symbolic & Unbounded Verification** | Native Rust TLC/Stateright-class BFS + Symmetry + Tarjan SCC Liveness; SMT (Z3) & Lean 4 for unbounded proofs | **Partial (v0.1 BFS + Quint/Lean emit)** → **v0.3–v1.0** |

---

## 3. Phased Milestones

### Phase 1 — v0.1: Zero-Intrusion FVDD Small Tools & `FlowIR` Core *(Shipped ✅)*

Everything below is implemented, dogfooded on `ilvm` itself (`INV-ILVM-1..12`), and verified read-only against a 279k-LOC Rust systems codebase (`mabox`):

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

### Phase 2 — v0.2: Deep Shell Radar (`ilvm-scan`) & Dynamic Trace Mining (`trace-mine`)

**Goal**: Make ILVM the highest-ROI standalone audit & onboarding toolkit for existing distributed/async repositories, and eliminate the blank-page friction of writing `.ilvm` specs.

- **New crate `crates/ilvm-scan` (Real AST + Lightweight CFG, `ilvm-core` remains zero-dep)**:
  - Parse Rust cleanly with `syn` (keeping L1 zero-dep fallback intact):
    - Bind every field read/write to its exact `struct` and `impl` method (eliminating same-file field-name collisions).
    - **Asymmetric Init/Teardown & `?`-Early-Return Detector**: Flag structs where setup methods mutate/populate $k$ flags or `Option<Handle>` fields while cleanup / abort / `Drop` / error-return paths clear fewer than $k$.
    - **Async `.await` Cancel-Safety Radar**: Build intra-procedural CFG over `async fn` bodies and flag mutations or acquired handles/slots held across `.await` suspension points without RAII `Drop` guards.
    - **Method-Level Transition Table & `--scaffold`**: Emit a Markdown/Mermaid table of observed method transitions and auto-generate a starter `.ilvm` file for human/AI review.
- **Dynamic Trace Mining (`ilvm trace-mine <trace1.jsonl> [trace2.jsonl ...]`)**:
  - Zero-dependency, language-agnostic analysis of real runtime JSONL logs:
    - Infer observed states, transitions, and effect sequences into a Mermaid diagram;
    - Diff observed behavior against an existing `.ilvm` spec (surfacing undocumented transitions);
    - Propose candidate invariants (e.g., monotonicity, mutual exclusion) and emit a starter `.ilvm` skeleton.

---

### Phase 3 — v0.3: Production-Grade `.ilvm` Language & Transitional External Verifiers

**Goal**: Make `.ilvm` expressive enough to replace real hand-written P0 state machines (such as control-plane lifecycles, upload queues, VFS staging, and resource slot pools) without hacks.

- **`FlowIR` & Language Extensions**:
  - Composite value types: `struct`, `map<K, V>`, `Option<T>`, `Result<T, E>`, bounded `list<T>`.
  - Re-entrant / external event handlers while parked at checkpoints (e.g., `on cancel_requested while @copy_snapshot => ...`, lease expiration, operator abort).
  - Production-ready codegen upgrades: optional `serde` derives, generated `migrate_v1_to_v2(old: V1Checkpoint) -> V2Checkpoint` functions, and generated trace-emitter hooks so `ilvm trace-check` works automatically.
- **Transitional Multi-Backend Verification Runner (`ilvm verify --backend quint|tlc|lean`)**:
  - Optionally invoke installed `quint` / `tlc` / `lake` in CI directly from `ilvm`, failing the build if any external proof or temporal check fails and translating counterexamples back to `.ilvm` steps.
  - Serves as a bridge for multi-actor interleaving and Liveness while the native Rust engine is built in Phase 4.

---

### Phase 4 — v0.4: Native Rust Distributed Model Checker (Retiring JVM/TLC from the Main Path)

**Goal**: Embed TLC / Stateright-class model-checking algorithms natively inside `ilvm-core` on typed `FlowIR` — single static binary, zero JVM dependency, 10–100x faster than TLC, exact `.ilvm` source diagnostics.

- **Native Multi-Actor & Network Fault Model**:
  - First-class `actor` / `cluster` topology declarations over a deterministic adversarial network (message reorder, duplication, drop, partition, node crash & restart with durable checkpoint recovery).
- **Scalable Pure-Rust State Exploration**:
  - Parallel BFS worker pool + compact canonical state fingerprinting;
  - Symmetry Reduction (collapsing isomorphic node/tenant ID permutations);
  - Partial-Order Reduction (POR) for independent local transitions.
- **Native Liveness & Fairness (`eventually` / `leads_to`)**:
  - Tarjan Strongly Connected Components (SCC) cycle detection with Weak Fairness (`WF`) and Strong Fairness (`SF`) directly on `FlowIR` — verifying convergence (e.g., stuck migrations always resolve once the network heals) without launching TLC.
- **L4 Host-Boundary Contract Exporters**:
  - Export Semgrep / CodeQL query packs from `.ilvm` `tenant_scoped` and `requires fenced` declarations to detect host storage ports that bypass the generated core.

---

### Phase 5 — v1.0: Progressive Host-Language Frontends, L6 Unbounded Backends & IDE Loop

**Goal**: Erase the ergonomics gap between everyday programming languages and formal verification.

- **Host-Language Subset Frontends (Multi-Frontend → Single `FlowIR`)**:
  - Compile a restricted, pure subset of **TypeScript** and **Rust** directly into `FlowIR` (using the exact same verifier, upgrade lens, and trace suite), removing the need for teams to learn a new surface syntax.
- **L6 Symbolic & Unbounded Proof Backends**:
  - Direct `FlowIR → SMT-LIB` export (Z3 / cvc5 bounded symbolic checking and `k-induction` / IC3-PDR for large/unbounded integer domains);
  - Complete Lean 4 theorem & induction proof obligation export for arbitrary-depth structures (e.g., DAG garbage collection, multi-tenant non-interference);
  - Keep `--emit quint/tla` as an **independent third-party cross-auditor** to guard against bugs in ILVM's own checker.
- **Multi-Language AST Radar (`tree-sitter`)**:
  - Extend `crates/ilvm-scan` beyond Rust to TypeScript and Go.
- **Real-Time Editor & AI Feedback (`ilvm-lsp`)**:
  - Live inline counterexample traces, live Mermaid flow graphs, and instant `Ambiguous` / `monotonic` / upgrade-break diagnostics on save.

---

## 4. Explicit Non-Goals

To stay strictly focused and prevent complexity bloat, ILVM will **never**:

- **Become a general-purpose systems programming language**: OS syscalls, `ext4`/block storage, SIMD, custom allocators, FUSE, and VMM drivers belong in Rust/C/Zig.
- **Build a custom SMT solver or rewrite `rustc` / CodeQL**: Always bridge to or emit for established solvers and whole-program static analyzers.
- **Force P1/P2 ephemeral local state into `.ilvm`**: Connection backoff, parser buffers, and one-shot CLI state stay in ordinary host code; only P0 persistent, cross-node, or security-critical cores belong in `.ilvm`.
- **Compromise `ilvm-core` purity**: `crates/ilvm-core` remains zero-I/O, zero-external-dependency, deterministic, and `#![forbid(unsafe_code)]`, dogfooding every invariant in [`spec/invariants.md`](../spec/invariants.md) with paired positive and negative anti-vacuity tests.
