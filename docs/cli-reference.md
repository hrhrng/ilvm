# ILVM CLI Reference

Every `ilvm` subcommand runs from a single zero-dependency Rust binary (no JVM, no TLA+/TLC, no compiler build required for Tiers 1–2).

```bash
cargo build --release -p ilvm-cli
# binary: target/release/ilvm
```

---

## Command Overview (17 Subcommands)

| Tier | Subcommand | Purpose | Exit Non-Zero On |
| :--- | :--- | :--- | :--- |
| **Tier 1** | [`fsm-scan`](#ilvm-fsm-scan) | Zero-build cross-file AST + CFG radar & pure-core gate (Rust / TS / Python) | Purity violations, `--max-suspects` exceeded, parse/IO error |
| **Tier 1** | [`ledger-check`](#ilvm-ledger-check) | Audit Markdown invariant ledgers (`formal/invariants.md`) for IDs, anti-vacuity & file links | Duplicate IDs, missing prefixes/cells, broken file paths |
| **Tier 1** | [`trace-check`](#ilvm-trace-check) | Replay actual runtime JSONL logs against a `.ilvm` spec | Skipped fences, state drift, monotonic regression, precondition failure |
| **Tier 1** | [`trace-coverage`](#ilvm-trace-coverage) | Measure checkpoint & fault/cancel branch coverage of JSONL logs vs. BFS universe | Invalid trace or coverage below `--min-checkpoint-pct` / `--min-outcome-pct` |
| **Tier 1** | [`trace-mine`](#ilvm-trace-mine) | Cluster runtime JSONL logs into Mermaid graph, monotonic hints & starter `.ilvm` | Invalid JSONL / spec error |
| **Tier 2** | [`fsm-extract`](#ilvm-fsm-extract) | Project pure or impure Rust / TS / Python class directly into valid `.ilvm` | Type not found, unextractable state, validation failure |
| **Tier 2 & 2.8** | [`fsm-check`](#ilvm-fsm-check) | Native BFS semantic lint, implicit-state discovery, complexity gates, `--audit`, `--invariant`, `--diff-base`, `--sync`, `--concurrency`, `--emit-repro`, `--verify-repro`, `--emit-replay` | Blocking violation (or new regression under `--diff-base`) |
| **Tier 3** | [`validate`](#ilvm-validate) | Fast `<1ms` static parse, typecheck, Fail-Closed, CALM, `secret<T>` & `requires_cap` gate (no BFS) | Any static syntax, type, capability, or secret-leak diagnostic |
| **Tier 3** | [`check`](#ilvm-check) | Multi-shot BFS + `--concurrency K` + Tarjan SCC Liveness + `--seed` DST + CEGIS bank | Invariant, monotonic, or liveness counterexample |
| **Tier 3** | [`mutate`](#ilvm-mutate) | Anti-vacuity spec mutation testing on `FlowIR` | Mutation score below `--min-score` |
| **Tier 3** | [`diff`](#ilvm-diff) | Rolling-upgrade & bidirectional canary rollback verifier (`v1 -> v2`, `--bidirectional` `v1 ↔ v2`) | Unmapped reachable checkpoint, dropped non-ghost field, or migrated invariant failure |
| **Tier 3** | [`inspect`](#ilvm-inspect) | Print lowered `FlowIR` fields, invariants, and CPS checkpoints | Compile error |
| **Tier 3** | [`graph`](#ilvm-graph) | Emit Mermaid state diagram with counterexample highlighting | Compile error |
| **Tier 3** | [`traces`](#ilvm-traces) | Emit language-agnostic JSON differential replay trace vectors | Compile error |
| **Tier 3** | [`test-harness`](#ilvm-test-harness) | Emit & optionally `--run` Differential TCK + Outbox Crash-Point Simulator + Counterexample regression tests (Rust / TypeScript) | Compile error or `--run` test failure |
| **Tier 3** | [`grammar`](#ilvm-grammar) | Print compact (< 400-token) `.ilvm` grammar card for LLM agents | Never |
| **Tier 3** | [`build`](#ilvm-build) | Fail-closed zero-alloc codegen into Rust (`u64` bitmasks, `step_into`, `observe()`, thin `Port`, `--layout fvdd`, `--no-std`), TypeScript, Quint, Lean 4, Mermaid | Refuses to emit if any invariant/liveness check fails |

---

## Tier 1 — Zero-Intrusion Small Tools

### `ilvm fsm-scan`

```bash
ilvm fsm-scan <file_or_dir> [--ast] [--core <pure_dir>] [--purity-check] \
  [--scaffold <Type>] [--max-suspects N] [--format text|json]
```

- `--ast`: Use the 2-pass workspace multi-file AST + path-sensitive CFG radar (`syn`, `oxc_parser`, `rustpython-parser`). Resolves split-file Rust `impl`/`Drop`/`Arc<Mutex<Inner>>` and cross-file TS/Python inheritance & `super.*` cleanups.
- `--core <dir>`: Designates your pure functional-core directory; also audits outer stateful enums outside `--core`.
- `--purity-check`: Fails CI if forbidden I/O, locks, clocks, RNG, or `HashMap` iteration appear inside the scanned pure core.
- `--scaffold <Type>`: Emits a starter `.ilvm` skeleton for `<Type>` from its AST state matrix.
- `--max-suspects N`: CI gate failing if HIGH implicit-FSM suspects exceed `N`.
- `--format text|json`: Human-readable report or machine-readable JSON.

### `ilvm ledger-check`

```bash
ilvm ledger-check <invariants.md> [--root <dir>] [--require-prefix INV-S,INV-L] [--no-path-check]
```

Audits a Markdown invariant table for duplicate IDs, required ID prefixes, non-empty anti-vacuity test columns (rejects `TBD`/`TODO`/blank), and broken relative file references under `--root`.

### `ilvm trace-check`

```bash
ilvm trace-check <spec.ilvm> <actual.jsonl>
```

Replays newline-delimited JSON runtime events (`start`, `effect_ok`, `effect_rejected`, `effect_ambiguous`, `effect_cancel`) against `<spec.ilvm>` to catch out-of-order effects, skipped fences, state drift, and `monotonic` regressions.

### `ilvm trace-coverage`

```bash
ilvm trace-coverage <spec.ilvm> <trace1.jsonl> [trace2.jsonl ...] \
  [--min-checkpoint-pct N] [--min-outcome-pct N]
```

Measures checkpoint coverage and `(checkpoint, outcome)` fault/cancel branch coverage across 1..N JSONL traces against the exact BFS-reachable universe.

### `ilvm trace-mine`

```bash
ilvm trace-mine <trace1.jsonl> [trace2.jsonl ...] \
  [--spec <file.ilvm>] [--out-graph <file.mmd>] [--emit-ilvm <file.ilvm>]
```

Clusters observed runtime JSONL logs into a Mermaid transition graph, infers candidate `monotonic` numeric fields, diffs against an optional `--spec`, and scaffolds a starter `.ilvm` model.

---

## Tier 2 & 2.8 — Zero-TLA+ Code-First Model Checking & Concrete Verification

### `ilvm fsm-extract`

```bash
ilvm fsm-extract <file_or_dir> --type <Type> [--audit] [--invariant <expr>] [--out <file.ilvm>]
```

Projects an existing **pure-core or impure I/O** Rust struct, TypeScript/JS class, or Python class directly into valid, validated `.ilvm` (zero TLA+, zero JVM). Automatically extracts `@ilvm-invariant` comment annotations and sound relational `assert!`/`debug_assert!`/`assert` invariants into `.ilvm` `invariant` blocks, and accepts repeatable `--invariant <expr>` flags. Verifies internally with `ilvm-core::compile_source` before writing. Pass `--audit` to enable Stage-1 heuristic candidate/field localization (Rust ecosystem collections & async poll drivers, TS reactive `Subject`/`WeakMap`/`this[k*]`, Python single-resource teardowns).

### `ilvm fsm-check`

```bash
ilvm fsm-check <file_or_dir> \
  [--type <Type>] \
  [--audit] \
  [--invariant <expr>] \
  [--diff-base <git-ref|path>] \
  [--concurrency K] \
  [--max-reachable-states N] \
  [--max-ghost-ratio P] \
  [--max-states N] \
  [--sync <contract.ilvm>] [--update-sync] \
  [--emit-repro <dir>] \
  [--verify-repro] \
  [--emit-replay <dir>] [--replay-seed N] [--replay-depth N] \
  [--format text|json]
```

Runs `fsm-extract` in-memory and feeds directly into `ilvm-core`'s pure-Rust BFS + Tarjan SCC analyzer:

- **Lightweight Target Invariants (`@ilvm-invariant`, `assert!`/`debug_assert!`, `--invariant <expr>`)**:
  - **In-code annotations**: Attach `// @ilvm-invariant [ID ["desc"]]: <expr>` (Rust/TS/JS) or `# @ilvm-invariant [ID]: <expr>` (Python) above or inside a type/impl block. Accepts either extracted `.ilvm` names (`has_timer`, `pending_nonempty`) or source field names (`self.timer`, `this.pending`, `not`/`and`/`or`, `Enum::Variant`). Annotated types are auto-discovered even in whole-repo directory scans.
  - **Sound relational assertion mining**: Automatically mines pure tracked-field relational invariants from `assert!`/`debug_assert!` (Rust), `assert`/`console.assert`/`invariant` (TS), and `assert` (Python) — including `if cond_a { debug_assert!(cond_b); }` (`cond_a => cond_b`) and `*_invariant*` helper methods — while rejecting single-field or precondition assertions that do not hold in `Init`.
  - **CLI `--invariant <expr>`** *(repeatable, requires `--type <Type>`)*: Inject custom business state-machine invariants directly on the command line without editing source code (fail-closed with available field names on typos).
- **Incremental Brownfield CI Gate (`--diff-base <git-ref|path>`)**:
  - Compares `base` (either a filesystem file/directory path or a Git ref such as `HEAD` / `origin/main`, overlaid in-memory without temp checkouts) against the current target using canonical renumbering-invariant violation keys.
  - Classifies findings into **`NEW`** (absent in base, or upgraded `SYMBOLIC -> EXACT`), **`FIXED`** (cleared in head, or downgraded `EXACT -> SYMBOLIC`), and **`PRE-EXISTING`** (non-blocking legacy debt).
  - Exits non-zero **only** when `NEW` contains a blocking regression — enabling day-1 CI adoption on legacy repositories.

- **Two-Stage Heuristic Locator → Strict Formal Judge (`--audit`, default off)**:
  - **Stage 1 (Locator ONLY, 0 raw heuristic alerts)**: widens candidate discovery to Rust ecosystem collections (`IndexMap`/`FuturesUnordered`/`TimeCache`/`Slab`/`SlotMap`) & async `Future`/`Stream`/`Service` poll drivers, TS/JS reactive `Subject`/`EventEmitter`/`WeakMap`/`this[k*]` classes, and single-resource teardown classes.
  - **Stage 2 (Strict Formal Judge)**: extracts every located candidate into `.ilvm` and applies exact BFS / Tarjan SCC / POR judgment — candidates proven clean by BFS pass silently with zero false alarms, while genuine defects are reported with formal multi-step counterexamples.

- **Implicit-State Discovery & Folding**: Enumerates every reachable `Idle` state combination (`INIT`, `TERMINAL`, `DEADLOCK`, `FAULT-ONLY`), discovers **mutually exclusive boolean flag cliques** (direct `enum` folding candidates), and infers observed implication invariants (`a => b`).
- **State-Complexity Lints**:
  - `--max-reachable-states N` *(default `256`)* → triggers `STATE_SPACE_EXPLOSION` on God FSMs.
  - `--max-ghost-ratio P` *(default `0.90` or `90`)* → triggers `GHOST_STATE_RATIO` when Cartesian states ≥ 16 and illegal ghost-state ratio ≥ `P`.
- **Multi-Step Semantic & Concurrency Lints**:
  - `--concurrency K` *(default `1`)* → set `--concurrency 2` to run targeted `@checkpoint × teardown/conflict` race probing + sound conflict-based Partial-Order Reduction (POR) across `.await`/`@io` checkpoints, catching post-`.await` TOCTOU and mid-flight teardown races (`CONCURRENT_TERMINAL_RESURRECTION`, `CONCURRENT_INV_*`) on untouched source code.
  - Detects `INVARIANT_VIOLATION` (`INV_TEARDOWN_CLEAN`, `INV_CANCEL_SAFE_*`), `DEADLOCK`, `LIVELOCK_TRAP` (Tarjan SCC inescapable in-flight loops, fault-induced traps, and lifecycle-class multi-state cycles), `TERMINAL_RESURRECTION`, `UNREACHABLE_FLOW`, and `UNREACHABLE_CHECKPOINT`.
  - Grades every trace as **`EXACT`** (100% tracked-state guards) or **`SYMBOLIC`** (traversed ≥ 1 abstract external condition `cond_k`).
- **Code ⇄ `.ilvm` Contract Sync**:
  - `--sync <contract.ilvm>`: Compares current code's extracted state/flows/transitions against a checked-in `.ilvm` contract (`CONTRACT_DRIFT` on mismatch).
  - `--update-sync`: Refreshes `<contract.ilvm>` after reviewing intentional changes.
- **Tier 2.8 Concrete Verification Layer (Zero Production Intrusion)**:
  - `--emit-repro <dir>`: Emits runnable host-language CEGAR repro tests (`repro_<mod>.{rs,mjs,py}`) requiring zero `Clone + Hash + Eq` or production edits (with automatic Python package-qualified imports for relative imports).
  - `--verify-repro`: **One-command live CEGAR** — auto-discovers repo `.venv`/`VIRTUAL_ENV`/`PYTHONPATH` (override: `ILVM_CEGAR_PYTHON`), `node_modules`/local `tsx`/`node --experimental-strip-types` (override: `ILVM_CEGAR_NODE`), and `rustc` / `Cargo.toml` context; runs emitted repro harnesses via the self-hosted `cegar_verifier_v1` core to refute infeasible `SYMBOLIC` alarms (`[CEGAR-REFUTED]`), confirm real bugs (`[CEGAR-CONFIRMED ON REAL CODE]`), or fail-closed with explicit `[CEGAR-INCONCLUSIVE: ...]` diagnostics when external repo dependencies are absent.
  - `--emit-replay <dir>`: Emits a zero-`Clone`, zero-`Hash` **Coverage-Guided Stateless Replay + SplitMix64 Seeded DST** explorer (`replay_<mod>.{rs,mjs,py}`) that catches pure data-plane arithmetic/assertion bugs invisible to boolean abstraction.

---

## Tier 3 — Spec-First Model Checking, Lenses & Codegen

### `ilvm validate`

```bash
ilvm validate <file.ilvm>
```

Fast `<1ms` static-only validation (no BFS): checks syntax, types (`struct`, `map<K, V>`, `secret<T>`, pure `fn`, `forall`/`exists`), Fail-Closed `Ambiguous`, CALM `monotonic`, `secret<T>` non-leakage (`E_SECRET_LEAK`), `requires_cap(...)` propagation (`E_MISSING_CAPABILITY`), TrueTime 3-state `lease` enums (`E_LEASE_TYPE`), and CPS lowering.

### `ilvm test-harness`

```bash
ilvm test-harness <file.ilvm> [--lang rust|ts] [--out <dir>] [--run]
```

Emits a runnable Rust (`rustc` / `#[test]`) or TypeScript (`node` / Vitest) test suite combining:
1. **Differential Oracle TCK** replaying happy, `Rejected`, and `Ambiguous` paths with FailFast RV invariant checks;
2. **Outbox Crash-Point Simulator** persisting & restoring `CheckpointFrame` across simulated crashes at every `@checkpoint` (verifying CALM monotonicity and invariant preservation);
3. **Counterexample Regression Exporter** automatically generating a host regression test whenever BFS detects a violation. Pass `--run` to compile/execute immediately via `rustc` or `node`.

### `ilvm check`

```bash
ilvm check <file.ilvm> \
  [--max-states N] \
  [--concurrency K] \
  [--seed N] [--dst-trials M] \
  [--format text|json] \
  [--counterexamples-dir <dir>]
```

- `--max-states N` *(default `50000`)*: Bounded BFS exploration cap.
- `--concurrency K` *(default `1`)*: Concurrent active frames with canonical task-ID symmetry reduction.
- `--seed N`: Enables deterministic SplitMix64 native DST (`--dst-trials M`, default `128`, 32 steps/trial) for deep exploration when BFS truncates or for stress testing.
- `--counterexamples-dir <dir>`: CEGIS regression bank — replays saved `.jsonl` counterexamples in `<1ms` before BFS, and saves any new violation automatically.
- Automatically runs iterative **Tarjan SCC Liveness** on every declared `eventually` property whenever BFS completes without truncation.

### `ilvm mutate`

```bash
ilvm mutate <file.ilvm> [--min-score N]
```

Injects targeted protocol mutants directly into `FlowIR` (drops `requires`, skips mutating checkpoints, downgrades `Ambiguous` to `Ok`) to prove declared invariants are non-vacuous.

### `ilvm diff`

```bash
ilvm diff <v1.ilvm> <v2.ilvm> [--bidirectional]
```

Verifies rolling-upgrade compatibility: every BFS-reachable `v1` `@checkpoint` maps to `v2` (same name or explicit `migrate v1 -> v2`), quorum shapes match, and every migrated `v1` state satisfies all `v2` invariants. With `--bidirectional`, also proves safe canary rollback (`v2 -> v1`) using `migrate v2 -> v1` rules declared in `v2.ilvm` and rejects irreversible non-`ghost` schema additions.

### `ilvm inspect` / `ilvm graph` / `ilvm traces` / `ilvm grammar` / `ilvm build`

```bash
ilvm inspect examples/sandbox_migrate_v1.ilvm
ilvm graph examples/sandbox_migrate_v1_buggy.ilvm --out out/migrate.mmd
ilvm traces examples/sandbox_migrate_v1.ilvm --out out/traces.json
ilvm grammar
ilvm build examples/sandbox_migrate_v1.ilvm --emit rust,ts,quint,lean,mermaid --out out/
ilvm build examples/sandbox_migrate_v1.ilvm --emit rust --layout fvdd --out out/
ilvm build examples/sandbox_migrate_v1.ilvm --emit rust --no-std --out out/
```

`ilvm build` is **fail-closed**: it runs `check_source` first and refuses to emit code if any safety invariant or liveness property fails.
- `--layout single|fvdd`: `single` emits `<name>_v<ver>.rs`; `fvdd` emits the canonical 5-file FVDD pure-core module (`mod.rs`, `state.rs`, `input.rs`, `invariants.rs`, `transition.rs`, `effect.rs`).
- `--no-std`: emits strict `#![no_std]` zero-heap Rust (`u64` bitmask sets, `&'static str`, callback `step_into`/`step_batch`/`observe`, and fixed-stack `InMemoryPort<N>`).
