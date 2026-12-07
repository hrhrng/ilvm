# Zero-TLA+ Code-First Model Checking & Concrete CEGAR Guide (Tiers 1 → 2 → 2.8)

Most teams cannot pause feature work to rewrite legacy services in TLA+ or refactor non-pure I/O classes into `Clone + Hash + Eq` functional cores. ILVM solves this with a **zero-production-intrusion 3-layer code-first pipeline** across **Rust (`syn`), TypeScript/JavaScript (`oxc_parser`), and Python 3 (`rustpython-parser`)** — all compiled into a single native binary with **zero identifier wordlists** and **alpha-invariance**.

---

## 1. Tier 1 — Structural AST + CFG Radar (`ilvm fsm-scan --ast`)

A 2-pass workspace-wide static radar (~50–400 ms per repository, zero build required):
- **Workspace Multi-File Index (`crates/ilvm-scan/src/workspace.rs`)**:
  - Merges split-file Rust `impl` / `impl Drop` / `impl Future` blocks across module families and peels `Arc<Mutex<Inner>>` / `RwLock` wrapper types.
  - Resolves cross-file TypeScript/JS relative `import` + `extends` and Python `from ... import ...` inheritance chains, propagating `super.close()` / `super().close()` cleanups accurately.
- **5 Structural Bug Classes (Zero Wordlists)**:
  1. `IMPLICIT_FSM`: Multi-`bool` / `Option` / `AtomicBool` / coupled-collection / barrier-drain / closure-flag implicit lifecycles.
  2. `ASYMMETRIC_CLEANUP`: Teardown method clears some resources while forgetting sibling handles/collections/timers.
  3. `MISSING_TEARDOWN_CLEANUP`: Resource collection releases items elsewhere yet the owning type lacks any teardown/destructor cleanup.
  4. `EARLY_RETURN_STATE_TEAR`: State mutated before a fallible `?` / `throw` / `raise` exit without rollback.
  5. `ASYNC_AWAIT_CANCEL_UNSAFE`: Resource/flag mutated before `.await` without cancel-safe cleanup (explicitly models **Python 3.8+ `asyncio.CancelledError` (`BaseException`) bypassing `except Exception:`**).

---

## 2. Tier 2 — Code-First `.ilvm` Extraction & Semantic BFS Lint (`fsm-extract` / `fsm-check`)

Instead of stopping at single-function AST patterns (or generating `.tla` requiring Java/TLC), `ilvm fsm-extract` & `ilvm fsm-check` project **both pure-core and impure I/O** classes directly into valid `.ilvm` and run `ilvm-core`'s native pure-Rust BFS + Tarjan SCC verifier in milliseconds.

### 2.1 SLAM-Style Control-Plane Abstraction (`crates/ilvm-scan/src/extract.rs`)

| Source Construct (Rust / TS / Python) | Projected `.ilvm` Representation |
| :--- | :--- |
| Explicit `enum` fields | Preserved as `type E = enum { ... }` |
| `bool` / `AtomicBool` | `bool` |
| `Option<T>`, handles, tasks, timers | Presence `bool` (`has_<field>`) |
| `HashMap`, `VecDeque`, `Map`, `Set`, `dict`, `list` | Occupancy `bool` (`<field>_nonempty`) |
| Data-plane payloads (`Bytes`, `String`, sockets, SQL) | Projected away |
| Exact state guards (`if self.closed`, `match self.state`) | Exact `.ilvm` `if` branches |
| Impure `?`, `throw`, `raise`, `.await` | `@io_* perform io_step() on { Rejected \| Ambiguous }` (explores `Ok`, `Rejected`, `Ambiguous`, and `Cancel`!) |
| Unknown external conditions (`if ext_pred()`) | Bounded `cond_k: bool` flow params with **same-expression predicate binding** inside each method |
| Monotonic latch blocking resource acquisition | Structurally promoted as terminal teardown (`promote_structural_terminal_latches`, zero wordlists) |

### 2.2 What `ilvm fsm-check` Discovers Automatically

```bash
ilvm fsm-check path/to/service.rs --type MySession --concurrency 2
```

1. **Implicit-State Discovery (`discovered_implicit_states`)**: Enumerates every reachable `Idle` state combination (`INIT`, `TERMINAL`, `DEADLOCK`, `FAULT-ONLY`), exposing undocumented combinations reachable only via error/cancel paths.
2. **Mutually Exclusive Flag Cliques (`mutex_enum_candidates`)**: Finds maximal cliques of `bool` fields that are never simultaneously `true` across all reachable states → exact `enum` folding refactoring advice.
3. **Observed Implication Invariants (`observed_implications`)**: Infers `a => b` coupling invariants across reachable states.
4. **State-Space Explosion as a First-Class Lint**:
   - `STATE_SPACE_EXPLOSION`: Reachable states exceed `--max-reachable-states` (default `256`) → God FSM that humans & unit tests cannot cover.
   - `GHOST_STATE_RATIO`: Theoretical Cartesian product vs. reachable states (e.g., `320` vs. `16` = `95.0%` illegal ghost states) → proves representation redundancy.
5. **Multi-Step & Concurrent Protocol Violations**:
   - `INVARIANT_VIOLATION` (`INV_TEARDOWN_CLEAN`, `INV_CANCEL_SAFE_*`);
   - `DEADLOCK` (single bricked non-terminal state) & **`LIVELOCK_TRAP`** (Tarjan SCC inescapable multi-state oscillating cycle);
   - `TERMINAL_RESURRECTION` (post-teardown mutation — including suspended async tasks waking up after a concurrent `close()` when `--concurrency 2` is enabled!);
   - **`EXACT` vs. `SYMBOLIC` Confidence Grading**: Violations whose shortest trace used zero external `cond_k` parameters are marked `EXACT`; traces traversing an abstract external guard are marked `SYMBOLIC`.
6. **Zero-TLA+ Code ⇄ `.ilvm` Contract Sync (`--sync`)**:
   ```bash
   # Save current state-machine contract
   ilvm fsm-check src/conn.rs --type Conn --sync contracts/conn.ilvm --update-sync

   # CI gate: fails immediately if a PR silently changes state transitions or breaks invariants
   ilvm fsm-check src/conn.rs --type Conn --sync contracts/conn.ilvm
   ```

---

## 3. Tier 2.8 — Zero-Production-Intrusion Concrete Verification Layer (`--emit-repro` / `--verify-repro` / `--emit-replay`)

Abstract model checking (`Tier 2`) is ultra-fast and zero-intrusion, but abstracting away the data plane introduces two classic gaps:
1. A **`SYMBOLIC`** violation might be blocked in real execution by a concrete data-plane guard (false alarm);
2. A bug hiding strictly behind **real data-plane arithmetic** (e.g., `ticks == 3` causing a panic or leak) may be invisible to boolean projection.

Tier 2.8 (`crates/ilvm-scan/src/repro.rs`) closes **both gaps** without forcing `Stateright`-style production intrusion (`Clone + Hash + Eq` or `impl Model/Actor`):

### 3.1 Counterexample Concretization & One-Command CEGAR (`--emit-repro` / `--verify-repro`)

```bash
# Option A: Emit standalone runnable Rust / Node (.mjs) / Python repro tests to `tests/`
ilvm fsm-check src/worker.rs --type LiveWorker --emit-repro tests/repro/

# Option B: One-command live CEGAR (auto-emits, runs rustc/node/python3, filters false alarms)
ilvm fsm-check src/pool.rs --type GuardedPool --verify-repro
```

- **Zero production edits & zero derives**:
  - **Rust**: Wraps standalone targets via `mod __ilvm_sut { include!(...); mod __ilvm_repro { use super::*; ... } }` (legal access to private fields/methods with zero `pub` leaks, zero `Clone`/`Hash`/`Debug` derives, and safe `std::task::Wake` mid-`.await` cancellation + `catch_unwind`).
  - **Python**: Dynamically loads the target via `importlib.util.spec_from_file_location`, runs genuine `asyncio.Task.cancel()` mid-`await` (triggering real Python 3.8+ `CancelledError`), and catches `AssertionError`.
  - **TypeScript / JS**: Loads via Node ESM `import()`, projects real fields, and catches `AssertionError`.
- **Explicit CEGAR Verdicts**:
  - `CONFIRMED_REAL_BUG` → Upgraded to `[CEGAR-CONFIRMED ON REAL CODE]` (**0 abstraction loss**).
  - `SPURIOUS_ABSTRACT_PATH` → When paired with `--verify-repro`, concrete-infeasible `SYMBOLIC` alarms are automatically marked `[CEGAR-REFUTED]` and downgraded from blocking CI.

### 3.2 Zero-`Clone` Coverage-Guided Stateless Replay & Seeded DST (`--emit-replay`)

```bash
ilvm fsm-check src/gate.rs --type MeteredGate --emit-replay tests/replay/ --replay-seed 42 --replay-depth 4
```

- **Why zero `Clone + Hash + Eq`?**: Instead of snapshotting heap memory, the harness uses **Stateless Prefix Replay** — constructing a fresh real instance from the real constructor per action prefix and replaying real business methods with real concrete arguments and fault/cancel injection.
- **Phase A (Coverage-Guided Prefix BFS)**: Projects control fields (`project_state(sut)`) to guide exploration toward uncovered control states while allowing bounded same-state extensions so monotonic counters and numeric thresholds (`count == 3`) are systematically hit.
- **Phase B (SplitMix64 Seeded DST)**: Runs deterministic multi-step trajectories beyond BFS depth and prints `ILVM_REPLAY_VERDICT` + `ILVM_REPLAY_JSONL` on any concrete invariant violation, panic, or `AssertionError`.

---

## 4. Honest Positioning Matrix (ILVM vs. Existing Tools)

| Dimension | `ilvm` (Tier 1 + 2 + 2.8 + 3) | TLA+ / TLC | Stateright | CodeQL (`ilvm-ql`) | Turmoil / MadSim | Loom / Miri |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Zero-intrusion impure legacy code** | **Yes** (Rust, TS/JS, Python) | No (hand-write `.tla`) | No (must refactor to `Model`/`Actor`) | Yes (requires compiler DB) | Partial (must swap runtime) | No (unit/test primitives) |
| **Implicit-state discovery & complexity lint** | **Yes** (`GHOST_STATE_RATIO`, mutex `enum` folding) | No | No | Structural only | No | No |
| **Multi-step BFS + Concurrency + Tarjan SCC Liveness** | **Yes** (pure Rust, ms, 0 JVM) | Yes (JVM, minutes) | Yes (Rust only) | No (single-fn CFG) | DST only (no BFS) | Thread-level DPOR |
| **Real concrete business data/arithmetic (0 loss)** | **Yes (single-module)** via Tier 2.8 (`--verify-repro` / `--emit-replay`, 0 `Clone+Hash`) & Tier 3 (`ilvm build`) | No | **Yes** (requires `Clone+Hash` pure core) | No | **Yes** (full async cluster) | **Yes** |
| **Multi-node distributed real-socket simulation** | Spec-level (v0.4 roadmap); complementary on real sockets | Spec-level | **Yes** (`ActorModel`) | No | **Yes** (primary strength) | No |
| **Lock-free memory ordering (`Acquire`/`Release`)** | Non-goal (orthogonal) | No | No | No | No | **Yes** (primary strength) |
