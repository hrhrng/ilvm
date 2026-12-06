# ILVM — Intent-Level Virtual Machine

> **The LLVM for Human Intent.** Write sequential, effect-checked flows once — verify them with built-in Multi-shot BFS & rolling-upgrade lenses, then compile to zero-dependency **Rust**, **TypeScript**, **Quint (TLA+)**, and **Lean 4**.

---

## Why ILVM?

Modern distributed systems split into two disconnected worlds:
- **Formal tools** (TLA+, Quint, Lean 4, Verus) prove invariants, but don't give engineers ergonomic sequential flows, crash-safe durable checkpoints, or `v1 → v2` rolling-upgrade compatibility.
- **Workflow engines** (Temporal, Restate) offer sequential durability, but cannot clone/hash suspended continuations for exhaustive BFS model checking or export mathematical proof obligations.

**ILVM bridges the gap** with a restricted, pure-value **Intent-Level IR (`FlowIR`)**:

```text
  Sequential .ilvm Flow (State + Monotonic Fields + Effect Whitelist + Invariants)
                                    │
                  CPS Lowering (@label -> Versioned Named Checkpoints)
                                    ▼
                        FlowIR (Zero-I/O Core)
        ┌─────────────────┬─────────┴─────────┬──────────────────┐
        ▼                 ▼                   ▼                  ▼
  Multi-shot BFS     v1 -> v2 Lens       Multi-Language     Formal Exporters
  (Ok/Rejected/      Rolling Upgrade     Rust & TypeScript  Quint (.qnt) &
   Ambiguous/Cancel) Compatibility       Pure FSM Cores     Lean 4 (.lean)
```

## Core Guarantees (Enforced by Construction)

1. **Fail-Closed Effects**: Every `mutating` effect must explicitly handle `Ambiguous` outcomes (network timeout / dropped response where remote side effects *may* have applied). Omitting `Ambiguous` is a **compile error**.
2. **CALM Monotonicity**: Fields marked `monotonic` are statically guarded against decrements and verified non-decreasing across every reachable BFS transition.
3. **Multi-shot Fault Injection**: At every `@label` checkpoint, `ilvm check` forks `Ok`, `Rejected`, `Ambiguous(applied=false)`, `Ambiguous(applied=true)`, and `Cancel(applied=true)` — emitting the **shortest counterexample** paired with the plain-language business invariant description.
4. **Rolling-Upgrade Lenses (`ilvm diff`)**: Verifies every reachable `v1` persisted checkpoint maps cleanly to `v2` and preserves every `v2` invariant after migration.
5. **Fail-Closed Codegen (`ilvm build`)**: Refuses to emit production code if any invariant fails model checking. Emitted Rust derives `Clone + Eq + Ord + Hash` with zero runtime dependencies.

## Quickstart

```bash
# 1. Verify the safe cross-node migration flow (passes)
cargo run -p ilvm-cli -- check examples/sandbox_migrate_v1.ilvm

# 2. Verify the buggy flow missing `@fence_old` (catches INV_S1 dual-active in milliseconds!)
cargo run -p ilvm-cli -- check examples/sandbox_migrate_v1_buggy.ilvm

# 3. Verify v1 -> v2 rolling upgrade compatibility
cargo run -p ilvm-cli -- diff examples/sandbox_migrate_v1.ilvm examples/sandbox_migrate_v2.ilvm

# 4. Inspect lowered versioned checkpoints
cargo run -p ilvm-cli -- inspect examples/sandbox_migrate_v1.ilvm

# 5. Export Mermaid state graph (highlights counterexample path in red on violations!)
cargo run -p ilvm-cli -- graph examples/sandbox_migrate_v1_buggy.ilvm

# 6. Export language-agnostic JSON trace suite for cross-language differential replay (Rust / TS / Go / ...)
cargo run -p ilvm-cli -- traces examples/sandbox_migrate_v1.ilvm --out out/traces.json

# 7. Emit Rust, TypeScript, Quint, Lean 4, and Mermaid from a single source of truth
cargo run -p ilvm-cli -- build examples/sandbox_migrate_v1.ilvm --emit rust,ts,quint,lean,mermaid --out out/
```

## Workspace Structure (Dogfooding FVDD)

- `spec/invariants.md` — ILVM's own compiler & verifier invariants
- `crates/ilvm-core/` — 100% pure, zero-I/O, zero-external-dependency compiler & BFS verifier (`unsafe_code = "forbid"`)
- `crates/ilvm-cli/` — Thin CLI shell (`check`, `diff`, `inspect`, `build`)
- `examples/` — Canonical safe, anti-vacuity buggy, and v2 rolling-upgrade `.ilvm` flows

## License

MIT — see [`LICENSE`](LICENSE).
