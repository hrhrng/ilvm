# ILVM — Intent-Level Virtual Machine

> **From zero-intrusion FVDD small tools to a verifiable intent language.** Start by dropping standalone, zero-dependency CI gates (`ledger-check`, `fsm-scan`, `trace-check`, `trace-coverage`) into an existing Rust/Go/TS repo today — then progressively adopt `check`, `diff`, `graph`, `traces`, and multi-target `build` (**Rust**, **TypeScript**, **Quint**, **Lean 4**) as you write new core workflows.

## Adoption Ladder: Small Tools First → Full Language Later

Every subcommand runs standalone from a single zero-dependency Rust binary:

### Stage 1 — Zero-Intrusion FVDD Small Tools (Use on Existing Rust/TS Repos Today)

| Tool | What It Solves Immediately | Code Intrusion |
| :--- | :--- | :--- |
| **`ilvm fsm-scan --ast`** | **Real AST + Workspace Multi-File Index + Intra-Procedural CFG radar** (`syn` for Rust, `oxc_parser` for TS/JS, `rustpython-parser` for Python): links split-file Rust `impl`/`Drop`, `Arc<Mutex<Inner>>` wrappers, and cross-file TS/Python inheritance & `super.*` cleanups with zero compilation; catches implicit multi-`bool`/`Option`/`Map`/`timer` FSMs, **asymmetric/missing teardowns**, **`?`/`throw`/`raise` early-return state tears**, **async `.await` cancel-safety hazards**, enforces `--purity-check`, and scaffolds `.ilvm` via `--scaffold` | **Zero** |
| **`ilvm fsm-extract` / `fsm-check`** | **Zero-TLA+ Code-First Semantic Model-Checking Linter** (works on **both pure-core and impure I/O** Rust/TS/Python code): projects finite control state + `?`/`throw`/`raise`/`.await` faults directly into valid `.ilvm`, runs native pure-Rust BFS in milliseconds to discover **hidden reachable implicit states**, **mutually exclusive flag cliques (`enum` folding)**, **`STATE_SPACE_EXPLOSION` / `GHOST_STATE_RATIO`**, **deadlocks**, **terminal resurrections**, multi-step cancel/error tears, and enforces Code ⇄ `.ilvm` contract sync via `--sync` | **Zero** |
| **`ilvm-ql` (`integrations/codeql/`)** | Companion **state-machine lifecycle CodeQL Query Packs** (16 queries across Rust, TypeScript/JS, and Python) for teams that want compiler-backed whole-program types & CFG reachability in CodeQL CI without reinventing `rustc`/`tsc` inside `ilvm` | **Zero (CI)** |
| **`ilvm ledger-check`** | Audits Markdown invariant ledgers (`formal/invariants.md`, `spec/invariants.md`) for duplicate IDs, required prefixes, missing anti-vacuity counterexamples, and **broken file links** | **Zero** |
| **`ilvm trace-check`** | Replays real runtime JSONL logs (`start`, `effect_ok`, `effect_rejected`, `effect_ambiguous`, `effect_cancel`) against `.ilvm` specs to catch skipped fences, state drift, and monotonic regressions | **Zero (log-only)** |
| **`ilvm trace-coverage`** | Defeats "happy-path-only" trace validation vacuity by measuring checkpoint & `(checkpoint, outcome)` fault-branch coverage against the BFS universe and gating `--min-checkpoint-pct` / `--min-outcome-pct` | **Zero (log-only)** |
| **`ilvm trace-mine`** | Dynamic L5 trace miner: clusters runtime JSONL logs (any language) into an observed Mermaid flow graph, infers candidate `monotonic` fields, flags undocumented spec divergences, and drafts a starter `.ilvm` spec | **Zero (log-only)** |

### Stage 2 — Spec Verification, Anti-Vacuity, Upgrade Lenses & Progressive Codegen

| Tool | Role in FVDD |
| :--- | :--- |
| **`ilvm check`** | Multi-shot BFS fault explorer (`Ok`, `Rejected`, `Ambiguous(applied=true/false)`, `Cancel`) with shortest counterexample, dead-checkpoint warnings, `--format json` Fix-It hints, and `--counterexamples-dir` CEGIS `<1ms` regression replay bank |
| **`ilvm mutate`** | Anti-vacuity spec mutation testing directly on `FlowIR` (drops `requires`, skips mutating `@checkpoints`, treats `Ambiguous` as `Ok`) to prove declared invariants actually have teeth |
| **`ilvm grammar`** | Prints a compact (< 400-token) `.ilvm` syntax & 6-primitive reference card for LLM coding agents |
| **`ilvm diff`** | Rolling-upgrade lens verifier (`v1 → v2` checkpoint compatibility & invariant preservation over all reachable `v1` states) |
| **`ilvm graph`** | Emits Mermaid flow diagrams with red counterexample highlighting for business & engineering review |
| **`ilvm traces`** | Emits language-agnostic JSON differential replay suites to test multiple backends/languages identically |
| **`ilvm build`** | Progressive fail-closed codegen into zero-dependency Rust, TypeScript, Quint, Lean 4, and Mermaid |

---

## Drop-In Examples (e.g. Existing Rust Workspace Like `mabox`)

```bash
# 1. Verify your invariant ledger has zero broken paths or missing anti-vacuity cases
ilvm ledger-check formal/invariants.md --root . --require-prefix INV-S,INV-L,INV-SEC

# 2. Scan workspace for explicit + implicit multi-flag state machines & enforce pure core boundary
ilvm fsm-scan crates --core crates/mabox-core/src/fsm --purity-check

# 3. Validate live/staging runtime JSONL logs against a shadow `.ilvm` spec
ilvm trace-check examples/sandbox_migrate_v1.ilvm examples/runtime_trace_valid.jsonl

# 4. Measure checkpoint & fault/cancel branch coverage across multiple JSONL logs
ilvm trace-coverage examples/sandbox_migrate_v1.ilvm \
  examples/runtime_trace_valid.jsonl \
  examples/runtime_trace_ambiguous_abort.jsonl \
  --min-checkpoint-pct 100 --min-outcome-pct 30
```

---

## Architecture (`FlowIR`)

```text
  Sequential .ilvm Flow (State + Monotonic Fields + Effect Whitelist + Invariants)
                                    │
                  CPS Lowering (@label -> Versioned Named Checkpoints)
                                    ▼
                        FlowIR (Zero-I/O Core)
        ┌─────────────────┬─────────┴─────────┬──────────────────┐
        ▼                 ▼                   ▼                  ▼
  Multi-shot BFS     v1 -> v2 Lens       Trace Validation   Multi-Target Export
  (Ok/Rejected/      Rolling Upgrade     & Fault Coverage   Rust / TypeScript /
   Ambiguous/Cancel) Compatibility       (JSONL CI Gate)    Quint / Lean / Mermaid
```

## Core Guarantees (Enforced by Construction)

1. **Fail-Closed Effects**: Every `mutating` effect must explicitly handle `Ambiguous` outcomes (network timeout / dropped response where remote side effects *may* have applied). Omitting `Ambiguous` is a **compile error**.
2. **CALM Monotonicity**: Fields marked `monotonic` are statically guarded against decrements and verified non-decreasing across every reachable BFS transition.
3. **Multi-shot Fault Injection**: At every `@label` checkpoint, `ilvm check` forks `Ok`, `Rejected`, `Ambiguous(applied=false)`, `Ambiguous(applied=true)`, and `Cancel(applied=true)` — emitting the **shortest counterexample** paired with the plain-language business invariant description.
4. **Rolling-Upgrade Lenses (`ilvm diff`)**: Verifies every reachable `v1` persisted checkpoint maps cleanly to `v2` and preserves every `v2` invariant after migration.
5. **Fail-Closed Codegen (`ilvm build`)**: Refuses to emit production code if any invariant fails model checking. Emitted Rust derives `Clone + Eq + Ord + Hash` with zero runtime dependencies.

## Quickstart (In This Repo)

```bash
# Dogfood Stage-1 small tools on ILVM itself
cargo run -p ilvm-cli -- ledger-check spec/invariants.md --root . --require-prefix INV-ILVM
cargo run -p ilvm-cli -- fsm-scan crates/ilvm-core/src --purity-check
cargo run -p ilvm-cli -- trace-check examples/sandbox_migrate_v1.ilvm examples/runtime_trace_valid.jsonl
cargo run -p ilvm-cli -- trace-coverage examples/sandbox_migrate_v1.ilvm \
  examples/runtime_trace_valid.jsonl examples/runtime_trace_ambiguous_abort.jsonl

# Stage-2 model checking, upgrade lens, visualization & codegen
cargo run -p ilvm-cli -- check examples/sandbox_migrate_v1.ilvm
cargo run -p ilvm-cli -- check examples/sandbox_migrate_v1_buggy.ilvm
cargo run -p ilvm-cli -- diff examples/sandbox_migrate_v1.ilvm examples/sandbox_migrate_v2.ilvm
cargo run -p ilvm-cli -- graph examples/sandbox_migrate_v1_buggy.ilvm
cargo run -p ilvm-cli -- traces examples/sandbox_migrate_v1.ilvm --out out/traces.json
cargo run -p ilvm-cli -- build examples/sandbox_migrate_v1.ilvm --emit rust,ts,quint,lean,mermaid --out out/
```

## Workspace Structure (Dogfooding FVDD)

- `spec/invariants.md` — ILVM's own compiler & verifier invariants (`INV-ILVM-1..16`)
- `docs/roadmap.md` — Phased roadmap from zero-intrusion FVDD small tools (v0.1) → AST/CFG radar & trace mining (v0.2) → native distributed/liveness model checking & unbounded backends (v1.0)
- `crates/ilvm-core/` — 100% pure, zero-I/O, zero-external-dependency compiler, BFS verifier, spec mutator, ledger checker, L1 scanner, trace validator/coverage & L5 trace miner (`unsafe_code = "forbid"`)
- `crates/ilvm-scan/` — Real AST + workspace-level multi-file symbol index + path-sensitive CFG radar for Rust (`syn`), TypeScript/JS (`oxc_parser`), and Python (`rustpython-parser`), with `.ilvm` scaffolding (`unsafe_code = "forbid"`)
- `integrations/codeql/` — Companion state-machine lifecycle CodeQL Query Packs (`ilvm-ql`) for Rust, TypeScript/JS, and Python
- `crates/ilvm-cli/` — Thin CLI shell (`fsm-scan`, `ledger-check`, `trace-check`, `trace-coverage`, `trace-mine`, `check`, `mutate`, `grammar`, `diff`, `inspect`, `graph`, `traces`, `build`)
- `examples/` — Canonical safe, anti-vacuity buggy, v2 rolling-upgrade `.ilvm` flows, and runtime JSONL traces

## License

MIT — see [`LICENSE`](LICENSE).
