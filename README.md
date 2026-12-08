# ILVM — Intent-Level Virtual Machine

> **Zero-TLA+, zero-JVM formal state-machine verification — from zero-intrusion code linting to concrete CEGAR replay and verifiable intent compilation.**  
> Drop a single native Rust binary into an existing **Rust, TypeScript/JS, Python, Go, or Java** repository today with zero rewrite (`fsm-scan`, `fsm-extract`, `fsm-check --concurrency 2 --verify-repro --emit-replay`, `ledger-check`, `trace-check`), then progressively adopt `.ilvm` specs (`check` with multi-frame concurrency, Tarjan SCC `eventually` Liveness & seeded DST, `mutate`, `diff`, `build`) for critical P0 cores.

---

## Documentation Index

| Document | Audience & Contents |
| :--- | :--- |
| **[`docs/cli-reference.md`](docs/cli-reference.md)** | Complete reference for the **6 canonical CLI verbs** (`check`, `diff`, `trace`, `extract`, `build`, `inspect`), v0.5 formal gates, and all **20 backward-compatible legacy aliases** |
| **[`docs/code-first-and-cegar.md`](docs/code-first-and-cegar.md)** | Tiers 1 → 2 → 2.8 deep dive: AST+CFG radar, impure `.ilvm` extraction, implicit-state discovery, `--verify-repro` CEGAR, Zero-`Clone` Stateless Replay/DST, and honest comparison vs. TLA+/Stateright/CodeQL/Turmoil/Loom |
| **[`docs/language-guide.md`](docs/language-guide.md)** | `.ilvm` syntax, CPS `@checkpoint` lowering, Fail-Closed `Ambiguous`, CALM `monotonic`, `--concurrency K` symmetry reduction, Tarjan SCC Liveness (`eventually`), `--seed` DST & rolling-upgrade lenses |
| **[`docs/roadmap.md`](docs/roadmap.md)** | Phased architecture, 6 irreducible core primitives, self-verification ladder & v0.1–v1.0 milestones |
| **[`spec/invariants.md`](spec/invariants.md)** & **[`spec/ledger.ilvm`](spec/ledger.ilvm)** | Self-dogfooded compiler & verifier invariant ledger (`INV-ILVM-1..38`), compiled `.ilvm` obligation ledger & self-hosted [`spec/cegar_verifier.ilvm`](spec/cegar_verifier.ilvm) |
| **[`benchmarks/oss_eval/README.md`](benchmarks/oss_eval/README.md)** | 3-split 54-PR OSS benchmark, blind Hold-Out-2, 4 live zero-mock 0-days & [CodeQL 2.27.6 head-to-head + `fsm-check` benchmark](benchmarks/oss_eval/CODEQL_AND_FSM_CHECK_BENCHMARK.md) |
| **[`integrations/codeql/README.md`](integrations/codeql/README.md)** | Companion `ilvm-ql` CodeQL state-lifecycle query packs (26 queries across Rust / TS / Python / Go / Java) |

---

## Adoption Ladder: Zero-Intrusion 4-Tier Verification

Every subcommand runs standalone from one zero-dependency Rust binary:

### Tier 1 — Zero-Build Structural Radar & FVDD Small Tools

| Tool | What It Solves Immediately | Code Intrusion |
| :--- | :--- | :--- |
| **`ilvm fsm-scan --ast`** | **Workspace Multi-File AST + Path-Sensitive CFG radar** (`syn`, `oxc_parser`, `rustpython-parser`, `tree-sitter-go`, `tree-sitter-java`; zero wordlists, alpha-invariant): resolves split-file Rust `impl`/`Drop`/`Arc<Mutex<Inner>>`, Go split-file methods/embedded structs/`defer`, and cross-file TS/Python/Java inheritance & `super.*`; catches implicit multi-flag FSMs, asymmetric/missing cleanups, `?`/`throw`/`raise`/`error`-return tears, async `.await` / Python `CancelledError` / Go `select`/`ctx.Done()` / Java `InterruptedException` leaks, enforces `--purity-check` | **Zero** |
| **`ilvm-ql` (`integrations/codeql/`)** | Companion **CodeQL state-lifecycle packs** (26 compiled queries across Rust, TS/JS, Python, Go, Java) for compiler-backed whole-program CI alongside `ilvm-scan` (`413×` faster local radar) | **Zero (CI)** |
| **`ilvm ledger-check`** | Audits Markdown invariant ledgers (`formal/invariants.md`, `spec/invariants.md`) for duplicate IDs, required prefixes, missing anti-vacuity tests, and broken file links | **Zero** |
| **`ilvm trace-check` / `trace-coverage` / `trace-mine`** | Replays runtime JSONL logs (`start`, `effect_ok/rejected/ambiguous/cancel`) against `.ilvm` specs, gates fault/cancel branch coverage, and mines observed Mermaid graphs + candidate `monotonic` fields | **Zero (log-only)** |

### Tier 2 — Zero-TLA+ Code-First Semantic Model Checking (Pure & Impure Code)

| Tool | What It Solves Immediately | Code Intrusion |
| :--- | :--- | :--- |
| **`ilvm fsm-extract`** | Projects existing **pure-core or impure I/O** Rust / TS / Python / Go / Java structs & classes directly into valid `.ilvm` (lowers `?`/`throw`/`raise`/`error`-return/`.await`/`select`/`InterruptedException` into `@io_* perform` checkpoints) | **Zero** |
| **`ilvm fsm-check`** | Runs native pure-Rust BFS + Tarjan SCC in milliseconds: discovers **hidden reachable implicit states**, **mutually exclusive flag cliques (`enum` folding)**, **`STATE_SPACE_EXPLOSION` / `GHOST_STATE_RATIO`**, **deadlocks**, **multi-state `LIVELOCK_TRAP` SCCs**, **terminal resurrections**, **concurrent `.await` close races (`--concurrency 2`)**, **dual-class composition (`--pair TypeA,TypeB`)**, **Daikon-on-BFS Invariant Gap Radar (`--suggest-invariants`)**, and **Code ⇄ `.ilvm` contract sync (`--sync`)** | **Zero** |

### Tier 2.8 — Zero-Production-Intrusion Concrete Verification Layer

| Tool | What It Solves Immediately | Code Intrusion |
| :--- | :--- | :--- |
| **`ilvm fsm-check --emit-repro` / `--verify-repro`** | Concretizes BFS counterexamples into directly runnable Rust (`rustc`), Node (`.mjs`), Python (`asyncio`), Go (`go test`), and Java (`javac`/`java`) tests — `--verify-repro` executes them live for one-command **`CONFIRMED_REAL_BUG` vs. `[CEGAR-REFUTED]`** verdicts (eliminating `SYMBOLIC` false alarms with 0 abstraction loss) | **Zero (tests-only)** |
| **`ilvm fsm-check --emit-replay`** | Emits **Zero-`Clone`, Zero-`Hash` Coverage-Guided Stateless Replay + SplitMix64 Seeded DST** explorers across Rust, TS/JS, Python, Go, and Java — catches pure data-plane arithmetic/assertion bugs without forcing `Clone + Hash + Eq` or `impl Model/Actor` on production types | **Zero (tests-only)** |

### Tier 3 — Spec-First `.ilvm` Sanctuary, Concurrency, Liveness & Codegen

| Tool | Role in FVDD |
| :--- | :--- |
| **`ilvm validate`** | Fast `<1ms` static check (syntax, types, `secret<T>` non-leakage, `requires_cap`, Fail-Closed `Ambiguous`, CALM `monotonic`, TrueTime `lease`) |
| **`ilvm check`** | Multi-shot BFS (`Ok`, `StaleRead`, typed `Rejected(code)`, `idempotent(key)`, `Ambiguous(applied=false\|true)`, `Cancel`, TrueTime `@clock` drift, `on <sig> while @cp` interrupts), **`quorum(k of n)`**, **`struct`/`map`/`secret<T>`/pure `fn`/`forall`/`exists`**, **multi-frame concurrency (`--concurrency K --por`)**, **Emerson-Lei `WF`/`SF`/`None` Liveness (`--fairness`)**, **Swarm Testing DST (`--seed N --swarm`)**, **`--suggest-invariants`**, and `<1ms` CEGIS bank |
| **`ilvm cluster-check`** | Multi-node distributed `cluster` verifier over adversarial network (drop, duplicate, reorder, partition, crash-restart) with exact $S_N$ node symmetry reduction, cluster `WF`/`SF` liveness, and Swarm DST |
| **`ilvm compose`** | Cross-service Assume-Guarantee compositional verifier (`--link`, `--joint-invariant`, `--strict-ag`) |
| **`ilvm hyper-check`** | Dual-trace hyperproperties: Multi-Tenant Non-Interference, Crash/Sleep Transparency, and Reference-vs-Optimized Core Equivalence |
| **`ilvm mutate`** | Anti-vacuity spec mutation testing on `FlowIR` proving declared invariants catch real protocol faults |
| **`ilvm diff`** | Rolling-upgrade & **bidirectional canary rollback (`--bidirectional` `v1 ↔ v2`)** lens verifier across all reachable states |
| **`ilvm test-harness`** | Generates & optionally `--run`s standalone Rust (`#[test]`), TypeScript (`node`), Go (`go test`), or Java (`javac`/`java`) Differential TCK + Outbox Crash-Point Simulator + Counterexample regression tests |
| **`ilvm graph` / `traces` / `inspect` / `grammar`** | Mermaid visualization with red counterexample highlighting, language-agnostic JSON DRT vectors, IR inspection, and `<400`-token LLM grammar card |
| **`ilvm build`** | Fail-closed zero-alloc codegen into **Rust** (`u64` bitmask sets, `step_into`/`step_batch`, Linux `rv`-style `observe()` monitor, thin `Port`/`InMemoryPort` TCK, `--layout fvdd` 5-file emission, `--no-std`), **TypeScript**, **Go** (zero-dependency Go 1.21+ package), **Java** (zero-dependency Java 11+/17+/21+ class), **Quint**, **TLA+ (`.tla` + `.cfg`)**, **Lean 4**, and **Mermaid** |

---

## Quickstart (Try Every Tier Right Now)

```bash
# Build single binary
cargo build --release -p ilvm-cli
ILVM=target/release/ilvm

# Tier 1 & v0.5: Compiled ledger + tamper-resistant diff + zero-PII shadow RV + 6-verb CLI
$ILVM check spec/ledger.ilvm --root .
$ILVM check spec/invariants.md --root . --require-prefix INV-ILVM
$ILVM check crates/ilvm-core/src --purity-check
$ILVM diff path/to/service.rs --base origin/main --format seam
$ILVM diff old.py:OldClient new.rs:NewClient --mode bisim --emit-parity-replay out/parity/
$ILVM trace diff shadow_old.jsonl shadow_new.jsonl --export-cex out/work_orders.jsonl
$ILVM trace check examples/sandbox_migrate_v1.ilvm examples/runtime_trace_valid.jsonl
$ILVM trace cov examples/sandbox_migrate_v1.ilvm \
  examples/runtime_trace_valid.jsonl examples/runtime_trace_ambiguous_abort.jsonl

# Tier 2 & 2.8: Code-first extraction, BFS semantic lint, concurrency, CEGAR & stateless replay
$ILVM fsm-extract path/to/service.rs --type MySession --out contracts/my_session.ilvm
$ILVM fsm-check path/to/service.rs --type MySession --concurrency 2 --sync contracts/my_session.ilvm
$ILVM fsm-check path/to/service.rs --type MySession --verify-repro --emit-replay tests/replay/

# Tier 3: Safety, quorum(k of n), StaleRead, Agent Harness, concurrency, Tarjan SCC Liveness, TCK & self-hosting
$ILVM validate examples/codex_agent_harness.ilvm
$ILVM check examples/codex_agent_harness.ilvm
$ILVM test-harness examples/codex_agent_harness.ilvm --lang ts --out out/harness_ts --run
$ILVM test-harness examples/sandbox_migrate_v1.ilvm --lang rust --out out/harness_rs --run
$ILVM check examples/quorum_ec_write.ilvm && $ILVM mutate examples/quorum_ec_write.ilvm --min-score 100
$ILVM check examples/stale_read_buggy.ilvm
$ILVM check examples/async_close_race.ilvm --concurrency 2
$ILVM check examples/liveness_retry_ok.ilvm
$ILVM check examples/liveness_livelock_buggy.ilvm
$ILVM check spec/cegar_verifier.ilvm && $ILVM mutate spec/cegar_verifier.ilvm --min-score 100
$ILVM diff examples/sandbox_migrate_v1.ilvm examples/sandbox_migrate_v2.ilvm
$ILVM build examples/sandbox_migrate_v1.ilvm --emit rust,ts,go,java --out out/
$ILVM build examples/sandbox_migrate_v1.ilvm --emit rust --layout fvdd --out out/
$ILVM build examples/quorum_ec_write.ilvm --emit rust --no-std --out out/
```

---

## Architecture (`FlowIR`)

```text
  Existing Rust / TS / Python / Go / Java Code              Hand-Written .ilvm Spec
             │  Tier 1: fsm-scan --ast (Workspace AST+CFG)             │
             │  Tier 2: fsm-extract / fsm-check (SLAM Projection)      │
             └──────────────────────────┬──────────────────────────────┘
                                        ▼
                            FlowIR (Zero-I/O Pure Core)
        ┌───────────────────┬───────────┴───────────┬──────────────────┐
        ▼                   ▼                       ▼                  ▼
  Multi-Shot BFS       Tarjan SCC Liveness    Tier 2.8 Concrete    v1 -> v2 Lens
  + --concurrency K    + eventually (P ~> Q)  CEGAR & Zero-Clone   + Multi-Target
  + --seed DST         + LIVELOCK_TRAP SCC    Stateless Replay     Rust/TS/Go/Java/TLA/Lean
```

## Workspace Structure (Dogfooding FVDD)

- [`spec/invariants.md`](spec/invariants.md) & [`spec/ledger.ilvm`](spec/ledger.ilvm) — ILVM's own compiler & verifier invariants (`INV-ILVM-1..38`) + self-dogfooded compiled `.ilvm` obligation ledger
- [`examples/minio_ec_quorum_heal.ilvm`](examples/minio_ec_quorum_heal.ilvm) & [`examples/ray_plasma_lifecycle.ilvm`](examples/ray_plasma_lifecycle.ilvm) & [`examples/distributed_leader_lease.ilvm`](examples/distributed_leader_lease.ilvm) — Authoritative v0.4 exit-criterion benchmarks (MinIO EC Quorum+Heal 100% mutation, Ray Plasma `#![no_std]` zero-alloc lifecycle, 3-node Raft §5.2 cluster symmetry)
- [`spec/cegar_verifier.ilvm`](spec/cegar_verifier.ilvm) — **Pragmatic Self-Hosting**: formal spec for `ilvm-cli --verify-repro`'s CEGAR decision core, verified with 100% mutation score and compiled into `crates/ilvm-cli/src/cegar_verifier_v1/` (zero-drift CI gated)
- [`examples/codex_agent_harness.ilvm`](examples/codex_agent_harness.ilvm) — End-to-end v0.3 TypeScript & Rust Agent Harness reference (`secret<T>`, `struct`, `map`, pure `fn`, `forall`, `requires_cap`, `idempotent`, `Rejected(code)`, `quorum(2 of 2)`, `on user_stop while @run_tools`)
- [`docs/`](docs/roadmap.md) — [`roadmap.md`](docs/roadmap.md), [`cli-reference.md`](docs/cli-reference.md), [`language-guide.md`](docs/language-guide.md), [`code-first-and-cegar.md`](docs/code-first-and-cegar.md)
- `crates/ilvm-core/` — 100% pure, zero-I/O, zero-external-dependency compiler, multi-frame BFS verifier, iterative Tarjan SCC liveness engine, seeded DST, state-graph linter, spec mutator, ledger checker, trace validator/coverage & L5 trace miner (`#![forbid(unsafe_code)]`)
- `crates/ilvm-scan/` — Workspace multi-file AST + CFG radar, code-first `.ilvm` extractor, and Tier 2.8 concrete CEGAR / Zero-`Clone` Stateless Replay harness emitter for Rust (`syn`), TypeScript/JS (`oxc_parser`), Python (`rustpython-parser`), Go (`tree-sitter-go`), and Java (`tree-sitter-java`) (`#![forbid(unsafe_code)]`)
- `integrations/codeql/` — Companion state-machine lifecycle CodeQL Query Packs (`ilvm-ql`) for Rust, TypeScript/JS, Python, Go, and Java (26 queries)
- `crates/ilvm-cli/` — Thin CLI shell exposing the **6 canonical verbs** (`check`, `diff`, `trace`, `extract`, `build`, `inspect`) + all 20 legacy aliases (with self-hosted `cegar_verifier_v1` FVDD pure core)
- `examples/` — Runnable safety, anti-vacuity buggy, concurrency race, Tarjan SCC liveness, rolling-upgrade `.ilvm` specs, and runtime JSONL traces

## License

MIT — see [`LICENSE`](LICENSE).
