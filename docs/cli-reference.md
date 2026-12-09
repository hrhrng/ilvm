# ILVM CLI Reference

Every `ilvm` subcommand runs from a single zero-dependency Rust binary (no JVM, no TLA+/TLC, no compiler build required for Tiers 1–2).

```bash
cargo build --release -p ilvm-cli
# binary: target/release/ilvm
```

---

## Canonical 6-Verb CLI (v0.5 — Occam's Razor Consolidation)

Starting in v0.5 (`INV-ILVM-38`), all verification, diff/parity, runtime trace, extraction, codegen, and inspection workflows are unified under **6 orthogonal canonical verbs**. All **20 legacy subcommands** remain 100% supported as backward-compatible aliases.

| Canonical Verb | Responsibility | Subsumed Legacy Aliases | Key v0.5 Capabilities |
| :--- | :--- | :--- | :--- |
| **`ilvm check`** | Single-target formal verification (auto-dispatches `.ilvm` specs, `cluster`, compiled `ledger.ilvm`, source dirs/files, middleware presets, or legacy `.md` ledgers) | `check`, `validate` (`--static`), `cluster-check` (`--cluster`), `mutate` (`--mutate`), `compose` (`--compose`/`--pair`), `hyper-check` (`--hyper`), `fsm-check`, `fsm-scan` (`--fast`/`--purity-check`), `ledger-check` | Compiled `ledger.ilvm` & Liskov-Wing subtyping (`E_VACUOUS_CONTRACT_SCOPE`), `--shadow-safe`, Iterative CEGAR (`--verify-repro --cegar-max-iters N`), `--middleware <preset>`, Pillar 8–9 Lean 4 proof export (`--emit-lean*`), `tv-check`, `attest-lean --paranoid` |
| **`ilvm diff`** | Relational two-system / two-version verification: upgrade lenses (`v1 ↔ v2`), tamper-resistant `--base` PR gates, stutter-invariant bisimulation/refinement parity (`--mode bisim\|refine`), and `--parity-manifest` dual-change CI | `diff`, `fsm-check --diff-base`, `fsm-check --sync`, `hyper-check --mode equivalence` | Semantic entailment `CONTRACT_WEAKENED`, `VERIFICATION_COVERAGE_REGRESSED`, `--format seam`, `EquivLens` (`--map`/`--proj`), `--emit-parity-replay` |
| **`ilvm trace`** | Runtime verification & trace lifecycle (`check \| cov \| mine \| diff \| consistency`) | `trace-check`, `trace-coverage`, `trace-mine` | `ilvm trace diff` zero-PII equivalence-class quotienting + A/B clearance; `ilvm trace consistency` (Adya DSG `G0`/`G1a–c`/`G-SI`/`G2-item` + Viotti-Vukolić `RYW`/`MR`/`MW`/`WFR`/`Causal`/`Sequential`/`Linearizable`) |
| **`ilvm extract`** | Project source code (5 languages) or runtime JSONL logs into `.ilvm` | `fsm-extract`, `fsm-scan --scaffold`, `trace-mine --emit-ilvm` | Unified single extraction entry point |
| **`ilvm build`** | Fail-closed codegen, concrete harnesses, middleware ports, Mermaid graphs, DRT traces, rendered ledger Markdown & monitors | `build`, `graph` (`--emit mermaid`), `traces` (`--emit traces`), `test-harness` (`--emit harness`) | `--shadow-probe`, `--emit middleware-port` (`GuardedPort<P>` + conformance TCK), `ilvm build <ledger.ilvm> --emit markdown` |
| **`ilvm inspect`** | Read-only IR, ledger summary, LLM grammar introspection & real-time LSP server | `inspect`, `grammar` (`--grammar`), `lsp` (`--lsp`) | Unified read-only introspection & zero-dependency stdio `ilvm lsp` |

---

## v0.5 Canonical Commands Quick Reference

### `ilvm diff` — Tamper-Resistant PR Gate, Stutter-Invariant Parity & Moving-Target Manifest

```bash
# 1. Tamper-resistant semantic contract diff + Human-at-the-Seam PR review card
ilvm diff <path> --base <git-ref|path> [--type <Type>] [--ledger <ledger.ilvm>] \
  [--verify-repro] [--format text|json|seam]

# 2. Same-language refactor/ADT-folding or cross-language Parallel-Ship parity
ilvm diff <left_path[:Type]> <right_path[:Type]> --mode bisim|refine \
  [--map left_field=right_field] [--map flow:old=new] [--map variant:Old=New] \
  [--proj left_field="<right_expr>"] [--no-stutter] \
  [--emit-parity-replay <dir>] [--format text|json]

# 3. Moving-target dual-change CI gate (JSON manifest of paired legacy/new implementations)
ilvm diff --parity-manifest <parity.json> [--base <git-ref>] [--format text|json]
```

### `ilvm trace diff` — Formal RV Shadowing, Zero-PII Quotienting & Stratified A/B Clearance

```bash
# Static Type-and-Effect shadow side-effect non-interference check
ilvm check <spec.ilvm> --shadow-safe <flow1,flow2> [--allow-shadow-cap <Cap1,Cap2>]

# Zero-PII equivalence-class quotienting + causal prefix-masking + feature-stratified A/B clearance
ilvm trace diff <old.jsonl> <new.jsonl> \
  [--baseline-old <base_old.jsonl> --baseline-new <base_new.jsonl>] \
  [--export-cex <work_orders.jsonl>] [--format text|json]
```

### Compiled `.ilvm` Ledger & Liskov-Wing Behavioral Subtyping

```bash
# Verify compiled ledger obligations + paths + specs + 5-language trait/interface behavioral subtyping + zero-drift Markdown view (Fail-Closed on 0 targets)
ilvm check spec/ledger.ilvm --root . [--require-prefix INV-ILVM] [--verify-markdown spec/invariants.md] [--format text|json]

# Render or zero-drift check the read-only Markdown view from compiled ledger.ilvm
ilvm build spec/ledger.ilvm --emit markdown --out spec/invariants.md [--check]
```

---

## Complete Legacy Alias Matrix (All 20 Subcommands Preserved)

| Tier | Subcommand | Purpose | Exit Non-Zero On |
| :--- | :--- | :--- | :--- |
| **Tier 1** | [`fsm-scan`](#ilvm-fsm-scan) | Zero-build cross-file AST + CFG radar & pure-core gate (Rust / TS / Python / Go / Java) | Purity violations, `--max-suspects` exceeded, parse/IO error |
| **Tier 1** | [`ledger-check`](#ilvm-ledger-check) | Audit Markdown invariant ledgers (`formal/invariants.md`) for IDs, anti-vacuity & file links | Duplicate IDs, missing prefixes/cells, broken file paths |
| **Tier 1** | [`trace-check`](#ilvm-trace-check) | Replay actual runtime JSONL logs against a `.ilvm` spec | Skipped fences, state drift, monotonic regression, precondition failure |
| **Tier 1** | [`trace-coverage`](#ilvm-trace-coverage) | Measure checkpoint & fault/cancel branch coverage of JSONL logs vs. BFS universe | Invalid trace or coverage below `--min-checkpoint-pct` / `--min-outcome-pct` |
| **Tier 1** | [`trace-mine`](#ilvm-trace-mine) | Cluster runtime JSONL logs into Mermaid graph, monotonic hints & starter `.ilvm` | Invalid JSONL / spec error |
| **Tier 2** | [`fsm-extract`](#ilvm-fsm-extract) | Project pure or impure Rust / TS / Python / Go / Java struct/class directly into valid `.ilvm` | Type not found, unextractable state, validation failure |
| **Tier 2 & 2.8** | [`fsm-check`](#ilvm-fsm-check) | Native BFS semantic lint, implicit-state discovery, complexity gates, `--audit`, `--invariant`, `--suggest-invariants`, `--pair TypeA,TypeB`, `--diff-base`, `--sync`, `--concurrency`, `--emit-repro`, `--verify-repro`, `--emit-replay` | Blocking violation (or new regression under `--diff-base`) |
| **Tier 3** | [`validate`](#ilvm-validate) | Fast `<1ms` static parse, typecheck, Fail-Closed, CALM, `secret<T>` & `requires_cap` gate (no BFS) | Any static syntax, type, capability, or secret-leak diagnostic |
| **Tier 3** | [`check`](#ilvm-check) | Multi-shot BFS + `--concurrency K` + `--por` + Tarjan/Emerson-Lei `WF`/`SF` Liveness (`--fairness`) + `--seed` / `--swarm` DST + `--suggest-invariants` + CEGIS bank | Invariant, monotonic, or liveness counterexample |
| **Tier 3** | [`cluster-check`](#ilvm-cluster-check) | Multi-node distributed `cluster` verifier over adversarial network (drop/dup/reorder/partition/crash-restart) + exact $S_N$ symmetry reduction + cluster `WF`/`SF` liveness + Swarm DST | Cluster safety, monotonic, or liveness counterexample |
| **Tier 3** | [`compose`](#ilvm-compose) | Cross-service Assume-Guarantee composition (`--link a:eff=flow`, `--joint-invariant`, `--strict-ag`) | Local safety, `AG_ASSUMPTION_VIOLATED`, or joint invariant violation |
| **Tier 3** | [`hyper-check`](#ilvm-hyper-check) | Dual-trace hyperproperties: Multi-Tenant Non-Interference, Crash/Sleep Transparency, and Reference-vs-Optimized Core Equivalence | Dual-trace divergence or leak counterexample |
| **Tier 3** | [`mutate`](#ilvm-mutate) | Anti-vacuity spec mutation testing on `FlowIR` | Mutation score below `--min-score` |
| **Tier 3** | [`diff`](#ilvm-diff) | Rolling-upgrade & bidirectional canary rollback verifier (`v1 -> v2`, `--bidirectional` `v1 ↔ v2`) | Unmapped reachable checkpoint, dropped non-ghost field, or migrated invariant failure |
| **Tier 3** | [`inspect`](#ilvm-inspect) | Print lowered `FlowIR` fields, invariants, and CPS checkpoints | Compile error |
| **Tier 3** | [`graph`](#ilvm-graph) | Emit Mermaid state diagram with counterexample highlighting | Compile error |
| **Tier 3** | [`traces`](#ilvm-traces) | Emit language-agnostic JSON differential replay trace vectors | Compile error |
| **Tier 3** | [`test-harness`](#ilvm-test-harness) | Emit & optionally `--run` Differential TCK + Outbox Crash-Point Simulator + Counterexample regression tests (Rust / TypeScript / Go / Java) | Compile error or `--run` test failure |
| **Tier 3** | [`grammar`](#ilvm-grammar) | Print compact (< 400-token) `.ilvm` grammar card for LLM agents | Never |
| **Tier 3** | [`build`](#ilvm-build) | Fail-closed zero-alloc codegen into Rust (`u64` bitmasks, `step_into`, `observe()`, thin `Port`, `--layout fvdd`, `--no-std`), TypeScript, Go, Java, Quint, TLA+ (`.tla` + `.cfg`), Lean 4, Mermaid | Refuses to emit if any invariant/liveness check fails |

---

## Tier 1 — Zero-Intrusion Small Tools

### `ilvm fsm-scan`

```bash
ilvm fsm-scan <file_or_dir> [--ast] [--core <pure_dir>] [--purity-check] \
  [--scaffold <Type>] [--max-suspects N] [--format text|json]
```

- `--ast`: Use the 2-pass workspace multi-file AST + path-sensitive CFG radar (`syn`, `oxc_parser`, `rustpython-parser`, `tree-sitter-go`, `tree-sitter-java`). Resolves split-file Rust `impl`/`Drop`/`Arc<Mutex<Inner>>`, split-file Go methods/embedded structs/`defer`, and cross-file TS/Python/Java inheritance & `super.*` cleanups.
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

Projects an existing **pure-core or impure I/O** Rust struct, TypeScript/JS class, Python class, Go struct, or Java class directly into valid, validated `.ilvm` (zero TLA+, zero JVM). Automatically extracts `@ilvm-invariant` / `@ilvm-eventually` comment annotations and sound relational `assert!`/`debug_assert!`/`assert`/`panic` invariants into `.ilvm` `invariant` blocks, and accepts repeatable `--invariant <expr>` flags. Verifies internally with `ilvm-core::compile_source` before writing. Pass `--audit` to enable Stage-1 heuristic candidate/field localization (Rust ecosystem collections & async poll drivers, TS reactive `Subject`/`WeakMap`/`this[k*]`, Python single-resource teardowns).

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
  - **In-code annotations**: Attach `// @ilvm-invariant [ID ["desc"]]: <expr>` (Rust/TS/JS/Go/Java) or `# @ilvm-invariant [ID]: <expr>` (Python) above or inside a type/impl block. Accepts either extracted `.ilvm` names (`has_timer`, `pending_nonempty`) or source field names (`self.timer`, `this.pending`, `not`/`and`/`or`, `Enum::Variant`). Annotated types are auto-discovered even in whole-repo directory scans.
  - **Sound relational assertion mining**: Automatically mines pure tracked-field relational invariants from `assert!`/`debug_assert!` (Rust), `assert`/`console.assert`/`invariant` (TS), `assert` (Python/Java), and guarded `panic(...)` checks (Go) — including `if cond_a { debug_assert!(cond_b); }` (`cond_a => cond_b`) and `*_invariant*` helper methods — while rejecting single-field or precondition assertions that do not hold in `Init`.
  - **CLI `--invariant <expr>`** *(repeatable, requires `--type <Type>`)*: Inject custom business state-machine invariants directly on the command line without editing source code (fail-closed with available field names on typos).
- **Incremental Brownfield CI Gate (`--diff-base <git-ref|path>`)**:
  - Compares `base` (either a filesystem file/directory path or a Git ref such as `HEAD` / `origin/main`, overlaid in-memory without temp checkouts) against the current target using canonical line-independent fingerprints (`fp:<scope>::<kind>::<id>`).
  - Enforces **Semantic Contract Monotonicity (`INV-ILVM-34`)**: verifies $\Phi_{\text{head}} \models \Phi_{\text{base}}$ (concrete witness $s^*$ on `CONTRACT_WEAKENED`), liveness fairness monotonicity (`LIVENESS_CONTRACT_WEAKENED`), mutant kill-set monotonicity (`MUTATION_SCORE_REGRESSED`), and abstraction/effect-alphabet monotonicity (`EXACT -> SYMBOLIC` precision downgrade is **never** rewarded as `FIXED`, dropped tracked fields/unreachable flows/omitted `perform` effects trigger `VERIFICATION_COVERAGE_REGRESSED`), with audited `exempt` entries via `--ledger <ledger.ilvm>` and Markdown+Mermaid review cards via `--format seam`.
  - Classifies findings into **`NEW`** (absent in base, or upgraded `SYMBOLIC -> EXACT`), **`FIXED`** (cleared in head at preserved precision; verified bidirectionally when combined with `--verify-repro`), and **`PRE-EXISTING`** (non-blocking legacy debt).
  - Exits non-zero whenever `NEW` or any unexempted guard regression occurs — enabling tamper-resistant day-1 CI adoption on legacy repositories.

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
  - `--emit-repro <dir>`: Emits runnable host-language CEGAR repro tests (`repro_<mod>.{rs,mjs,py}`, `repro_<mod>_test.go`, `Repro<Type>.java`) requiring zero `Clone + Hash + Eq` or production edits (with automatic Python package-qualified imports for relative imports).
  - `--verify-repro`: **One-command live CEGAR** — auto-discovers repo `.venv`/`VIRTUAL_ENV`/`PYTHONPATH` (override: `ILVM_CEGAR_PYTHON`), `node_modules`/local `tsx`/`node --experimental-strip-types` (override: `ILVM_CEGAR_NODE`), `rustc` / `Cargo.toml`, `go` (override: `ILVM_CEGAR_GO`), and `javac`/`java` (override: `ILVM_CEGAR_JAVAC`, `ILVM_CEGAR_JAVA`); runs emitted repro harnesses via the self-hosted `cegar_verifier_v1` core to refute infeasible `SYMBOLIC` alarms (`[CEGAR-REFUTED]`), confirm real bugs (`[CEGAR-CONFIRMED ON REAL CODE]`), or fail-closed with explicit `[CEGAR-INCONCLUSIVE: ...]` diagnostics when external repo dependencies are absent.
  - `--emit-replay <dir>`: Emits a zero-`Clone`, zero-`Hash` **Coverage-Guided Stateless Replay + SplitMix64 Seeded DST** explorer (`replay_<mod>.{rs,mjs,py}`, `replay_<mod>_test.go`, `Replay<Type>.java`) that catches pure data-plane arithmetic/assertion bugs invisible to boolean abstraction.

---

## Tier 3 — Spec-First Model Checking, Lenses & Codegen

### `ilvm validate`

```bash
ilvm validate <file.ilvm>
```

Fast `<1ms` static-only validation (no BFS): checks syntax, types (`struct`, `map<K, V>`, `secret<T>`, pure `fn`, `forall`/`exists`), Fail-Closed `Ambiguous`, CALM `monotonic`, `secret<T>` non-leakage (`E_SECRET_LEAK`), `requires_cap(...)` propagation (`E_MISSING_CAPABILITY`), TrueTime 3-state `lease` enums (`E_LEASE_TYPE`), and CPS lowering.

### `ilvm test-harness`

```bash
ilvm test-harness <file.ilvm> [--lang rust|ts|go|java] [--out <dir>] [--run]
```

Emits a runnable Rust (`rustc` / `#[test]`), TypeScript (`node` / Vitest), Go (`go test`), or Java (`javac` / `java`) test suite combining:
1. **Differential Oracle TCK** replaying happy, `Rejected`, and `Ambiguous` paths with FailFast RV invariant checks;
2. **Outbox Crash-Point Simulator** persisting & restoring `CheckpointFrame` across simulated crashes at every `@checkpoint` (verifying CALM monotonicity and invariant preservation);
3. **Counterexample Regression Exporter** automatically generating a host regression test whenever BFS detects a violation. Pass `--run` to compile/execute immediately via `rustc`, `node`, `go test`, or `javac`/`java`.

### `ilvm check`

```bash
ilvm check <file.ilvm> \
  [--max-states N] [--max-u64 N] \
  [--concurrency K] [--por] \
  [--fairness none|weak|strong] \
  [--seed N] [--swarm] [--dst-trials M] [--dst-steps S] \
  [--suggest-invariants] \
  [--emit-tla <dir>] [--emit-lean <dir>] \
  [--emit-lean-liveness <dir>] [--emit-lean-refinement <dir>] \
  [--format text|json] \
  [--counterexamples-dir <dir>]
```

- `--max-states N` *(default `50000`)* / `--max-u64 N`: Bounded BFS exploration cap and `u64` counter ceiling. If any transition is clipped by `--max-u64`, reports emit `"u64_bound_clipped": true` (JSON) and a warning note directing you to verify unboundedly via `--emit-lean`.
- `--concurrency K` *(default `1`)* + `--por`: Concurrent active frames with canonical task-ID symmetry reduction and optional sound conflict-based Partial-Order Reduction.
- `--fairness none|weak|strong` *(default `strong`)*: Controls Emerson-Lei / Tarjan SCC liveness checking for `eventually` properties (`none` = unfair scheduling, `weak` = Weak Fairness `WF`, `strong` = Strong Fairness `SF` / Anvil ESR; can also be set per-property via `eventually weak_fair|strong_fair|unfair`).
- `--seed N` + `--swarm` + `--dst-trials M` + `--dst-steps S`: Deterministic SplitMix64 native DST with optional Groce-style per-trial Swarm Testing fault/flow diversity.
- `--suggest-invariants`: Runs the Daikon-on-BFS Invariant Gap Radar & Algebraic ADT Folding Engine (identifying `FAULT_BROKEN_CANDIDATE`, mutant-killing safety & SF liveness `@ilvm-eventually` `LOCK_CANDIDATE`s, `LOW_MUTATION_KILL_SCORE` gaps, and ghost-state-eliminating `ADT_BUNDLE` / `ADT_NEST` / `ADT_MUTEX_ENUM` / `ADT_LIFECYCLE_ENUM` refactorings with target-language skeletons; also available on `ilvm fsm-check <path> --suggest-invariants`).
- `--emit-tla <dir>`: Emits a runnable TLA+ model (`.tla` + `.cfg`) configured for Official TLC cross-checking.
- `--emit-lean <dir>`: Emits a standalone, zero-Mathlib Official Lean 4 unbounded safety & CALM monotonicity proof (supports single-frame and `--concurrency K`, verified with `#print axioms` asserting zero `sorryAx`).
- `--emit-lean-liveness <dir>`: Emits a standalone, zero-Mathlib Official Lean 4 infinite-trace (`τ : Nat → Machine`) `WF1`/`SF1`/`rank_leads_to` fair temporal liveness proof.
- `--emit-lean-refinement <dir>`: Emits a standalone, zero-Mathlib CompCert-style `BitVec 64` codegen refinement & strong bisimulation proof (`init_refines`, `execStep_sound`, `execStep_complete`, `compiled_exec_safety`).
- `--emit-lean-lowering <dir>`: Emits a standalone, zero-Mathlib event-labeled certified CPS lowering bisimulation proof (`lowering_init_sim`, `lowering_forward_sim`, `lowering_backward_sim`, `ast_unbounded_safety`), moving `crates/ilvm-core/src/lower.rs` out of the TCB.
- `ilvm tv-check <spec.ilvm> --target-file <emitted.rs|.ts|.go|.java> [--emit-lean <dir>] [--lang rust|ts|go|java] [--format text|json]`: Independently parses the actual emitted target source file (`syn`, `oxc_parser`, `tree-sitter-go`, `tree-sitter-java`) and emits a real-source Lean 4 translation-validation bisimulation proof (`tv_init_refines`, `tv_invariants_exact`, `tv_execStep_sound`, `tv_execStep_complete`, `tv_compiled_exec_safety`), moving all 4 code generators out of the TCB.
- `ilvm attest-lean <proof.lean> --theorems <NS.thm1,...> [--paranoid] [--lean-bin <path>] [--format text|json]`: Exports the minimal transitive proof cone via `leanexport` and independently re-checks it across **6 independent proof kernels** (`Lean paranoid`, `lean4lean`, `nanoda` Rust, `con-leche --verified`, `con-ron --verified`, `Lean default`) via `lake check --from-export=... --paranoid`, enforcing zero forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms).
- `--middleware <preset>`: Verifies 11 standalone abstract middleware environment presets (`storage:rc`, `storage:si-lost-update`, `storage:si`, `storage:ser`, `storage:eventual`, `storage:linearizable`, `cache:lookaside`, `cache:lookaside-fenced`, `queue:at-least-once`, `queue:at-least-once-idempotent`, `queue:partition-fifo`; composable user-app `--env` support tracked in `#10`).
- `--counterexamples-dir <dir>`: CEGIS regression bank — replays saved `.jsonl` counterexamples in `<1ms` before BFS, and saves any new violation automatically.

### `ilvm cluster-check`

```bash
ilvm cluster-check <file.ilvm> \
  [--nodes N] [--no-drop] [--no-dup] [--no-reorder] [--no-partition] [--no-crash] \
  [--no-symmetry] [--fairness none|weak|strong] \
  [--max-states N] [--max-u64 N] [--max-in-flight N] [--max-dup N] \
  [--emit-tla <dir>] [--emit-lean <dir>] [--emit-lean-param <dir>] \
  [--seed N] [--swarm] [--dst-trials M] [--dst-steps S] [--format text|json]
```

Verifies multi-node distributed `cluster N { ... }` protocols over an adversarial network with `broadcast` / `unicast` / `reply` message routes, durable WAL preservation across crash-restart, exact $S_N$ node-ID & bipartition-polarity symmetry reduction, two-phase cluster `WF`/`SF` liveness, and Swarm DST.
- `--emit-tla <dir>`: Emits a distributed multi-node TLA+ specification (`.tla` + `.cfg`) with $S_N$ symmetry and quorum support for Official TLC cross-checking.
- `--emit-lean <dir>`: Emits a standalone, zero-Mathlib Lean 4 unbounded fixed-$N$ distributed cluster proof over an unbounded per-route message soup under all 5 adversarial faults.
- `--emit-lean-param <dir>`: Emits a parameterized `∀ (N : Nat)` distributed cluster proof over `Fin N` (and, for majority-quorum election specs such as `examples/distributed_leader_lease.ilvm`, a constructive `∀ N, ∀ term` Raft majority-quorum election safety proof using only `[propext, Quot.sound]`).

### `ilvm compose`

```bash
ilvm compose <a.ilvm> <b.ilvm> \
  [--link a:effect=callee_flow] [--joint-invariant <expr>] [--strict-ag] \
  [--max-states N] [--format text|json]
```

Runs Assume-Guarantee compositional verification across two `.ilvm` modules (and zero-intrusion dual-class verification on Rust/TS/Python/Go/Java code via `ilvm fsm-check <path> --pair TypeA,TypeB --joint-invariant <expr>`).

### `ilvm hyper-check`

```bash
ilvm hyper-check <file.ilvm> \
  --mode non-interference|crash-transparency|equivalence \
  --obs <f1,f2> [--high <fl1,fl2>] [--volatile <f1,f2>] [--other <opt.ilvm>] \
  [--max-states N] [--format text|json]
```

Self-composition & product-automaton dual-trace hyperproperty verification for Multi-Tenant Non-Interference, Crash/Sleep Transparency, and Reference-vs-Optimized Core Equivalence.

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
ilvm build examples/sandbox_migrate_v1.ilvm --emit rust,ts,go,java,quint,tla,lean,mermaid --out out/
ilvm build --emit middleware-port --out out/ports/
ilvm lsp [--root <dir>] [--debounce-ms <N>] [--single-file]   # (or `ilvm inspect --lsp`) — project-wide multi-file stdio LSP server (see docs/editor-integration.md)
ilvm build examples/sandbox_migrate_v1.ilvm --emit rust --layout fvdd --out out/
ilvm build examples/sandbox_migrate_v1.ilvm --emit rust --no-std --out out/
```

`ilvm build` is **fail-closed**: it runs `check_source` first and refuses to emit code if any safety invariant or liveness property fails.
- `--layout single|fvdd`: `single` emits `<name>_v<ver>.rs`; `fvdd` emits the canonical 5-file FVDD pure-core module (`mod.rs`, `state.rs`, `input.rs`, `invariants.rs`, `transition.rs`, `effect.rs`).
- `--no-std`: emits strict `#![no_std]` zero-heap Rust (`u64` bitmask sets, `&'static str`, callback `step_into`/`step_batch`/`observe`, and fixed-stack `InMemoryPort<N>`).
- `--shadow-probe`: adds an optional zero-PII `observe_shadow_jsonl(...)` shadow telemetry emitter onto generated Rust machines (matching `ilvm trace diff`'s schema).

---

## CI, SARIF 2.1.0 & 1-Step GitHub PR Action

### `--version` / `-V` & `--format sarif`

```bash
ilvm --version
ilvm fsm-scan src/ --ast --format sarif > ilvm-scan.sarif
ilvm fsm-check src/ --format sarif > ilvm-check.sarif
ilvm diff src/ --base origin/main --format sarif > ilvm-diff.sarif
ilvm fsm-scan crates/ilvm-core/src --purity-check --format sarif > ilvm-purity.sarif
```

All `--format sarif` commands emit OASIS **SARIF 2.1.0** (`https://json.schemastore.org/sarif-2.1.0.json`) with canonical `partialFingerprints` and forward-slash relative URIs ready for `github/codeql-action/upload-sarif@v3`.

### Reusable 1-Step GitHub PR Action (`action.yml`)

```yaml
- uses: hrhrng/ilvm@v0.6.0
  with:
    path: src
    base: ${{ github.event.pull_request.base.sha }}
    format: seam
    sarif-file: ilvm.sarif
```

- Automatically resolves or downloads the SHA-256-verified prebuilt single binary for Linux (`x86_64` / `aarch64`), macOS (`arm64` / `x86_64`), or Windows (`x86_64`), runs `ilvm diff --base --format seam`, appends the PR seam review card to `$GITHUB_STEP_SUMMARY`, and optionally emits SARIF 2.1.0.
- Ablation switches for controlled benchmarking: `--no-extract-v06` (`ILVM_EXTRACT_V06=0`), `--no-cegar-v06` (`ILVM_CEGAR_V06=0`), `--no-replay-guided` (`ILVM_REPLAY_GUIDED=0`), `--no-go-java-v06` (`ILVM_GO_JAVA_V06=0`), `--no-frontend-v06` (`ILVM_FRONTEND_V06=0`), and `--no-sync-fsm` (`ILVM_SYNC_FSM=0`).
