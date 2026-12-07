# ILVM Language & Formal Verification Guide

`.ilvm` is a minimal, deterministic control-plane specification language designed around **6 irreducible primitives** — small enough for both humans and coding agents to master in 5 minutes (see `ilvm grammar`), yet expressive enough to verify distributed fencing, async cancellation, concurrent races, rolling upgrades, and liveness without TLA+ or JVM.

---

## 1. Anatomy of a `.ilvm` Module

```ilvm
module sandbox_migrate version 1

// 1. Finite domain enums
type NodeId = enum { NodeA, NodeB }
type Phase  = enum { Running, Migrating, NeedsReconcile }

// 2. Pure state schema with CALM monotonicity & optional ghost fields
state Sandbox {
  phase: Phase = Running,
  owner: NodeId = NodeA,
  monotonic fence: u64 = 1,
  live_nodes: set<NodeId> = {NodeA},
}

// 3. Whitelisted effect signatures + optional remote side-effect model (`apply`)
effects {
  mutating bump_fence(next: u64) -> u64;
  mutating fence_node(node: NodeId, fence: u64) -> ()
    apply { live_nodes.remove(node); };
  mutating start_on(node: NodeId, fence: u64) -> ()
    apply { live_nodes.insert(node); };
}

// 4. Safety invariants (checked on EVERY reachable state)
invariant INV_S1 "Never run the same sandbox on two nodes simultaneously" {
  live_nodes.len() <= 1
}

invariant INV_S2 "When Running, the owner node must be live" {
  phase == Running => live_nodes.contains(owner)
}

// 5. Liveness properties (checked via native iterative Tarjan SCC)
eventually LIVE_RECOVER "Once Migrating, migration eventually finishes or enters NeedsReconcile" {
  phase == Migrating ~> (phase == Running || phase == NeedsReconcile)
}

// 6. Sequential flows lowered via CPS at named `@checkpoints`
flow migrate(target: NodeId) requires phase == Running && target != owner {
  let old = owner;
  phase = Migrating;

  @bump
  let next_fence = perform bump_fence(fence + 1) on {
    Rejected  => { phase = Running; return Err("bump_rejected"); }
    Ambiguous => { phase = NeedsReconcile; return Err("reconcile_fence"); }
  };
  fence = next_fence;

  @fence_old
  perform fence_node(old, fence) on {
    Rejected | Ambiguous => { phase = NeedsReconcile; return Err("must_fence_first"); }
  };

  @start_target
  perform start_on(target, fence) on {
    Rejected  => { phase = NeedsReconcile; return Err("start_rejected"); }
    Ambiguous => { phase = NeedsReconcile; return Err("reconcile_target"); }
  };

  owner = target;
  phase = Running;
}
```

---

## 2. Formal Semantics & Verification Theory

### 2.1 CPS Lowering at Named `@checkpoints` (`crates/ilvm-core/src/lower.rs`)

Instead of forcing users to manually manage TLA+ program-counter (`pc`) variables and frame stacks, `.ilvm` compiles sequential `flow` blocks via **Continuation-Passing Style (CPS)** into `FlowIR`:
- Every `@label perform effect(...) on { ... }` splits the flow into a versioned persistent checkpoint (`v1_Bump`, `v1_FenceOld`, ...) capturing only the live local variables needed after resuming.
- Early `return Ok(...)` / `return Err(...)` inside nested `if` branches terminate the flow cleanly without falling through to trailing statements.

### 2.2 Fail-Closed Effect Outcomes & Multi-Shot Fault Injection (`checker.rs`)

Networked and async operations do not merely succeed or fail cleanly. At every parked `@checkpoint`, `ilvm check` exhaustively forks **five** outcomes:

1. **`Ok(v)`**: Remote effect applied (`apply { ... }`) and response delivered.
2. **`Rejected`**: Guaranteed not applied remotely; runs the `Rejected` handler.
3. **`Ambiguous(applied=false)`**: Request timed out / dropped before remote execution; runs the `Ambiguous` handler.
4. **`Ambiguous(applied=true)`** *(mutating effects)*: Remote side effect **applied** (`apply { ... }`), then response was lost; runs the `Ambiguous` handler!
5. **`Cancel(applied=true)`** *(mutating effects)*: Remote side effect applied while local task was cancelled/crashed mid-flight; frame remains parked in durable state.

**Compile-time Fail-Closed Rule (`INV-ILVM-2`)**: Performing any `mutating` effect without explicitly handling `Ambiguous` (or `_`) is a static compile error (`E_MISSING_AMBIGUOUS`).

### 2.3 CALM Monotonicity (`monotonic` fields, `INV-ILVM-3`)

Fields marked `monotonic` (e.g., fencing tokens, epochs, logical clocks) are verified both statically and dynamically across every BFS/DST transition to never decrease (`next >= prev`).

### 2.4 Multi-Frame Concurrency & Symmetry Reduction (`--concurrency K`, `INV-ILVM-20`)

By default (`--concurrency 1`), one flow runs to completion or parks at a checkpoint before another starts. With `--concurrency K` (`K >= 2`):
- `MachineState` holds a **canonically sorted** vector `active_frames: Vec<ActiveFrame>` of up to `K` suspended flows.
- Canonical sorting collapses permutations of identical concurrent tasks into a single state (**automatic task-ID symmetry reduction**, cutting state explosion by up to $K!$).
- While one task is suspended at `@checkpoint` (e.g., an async `.await`), any other enabled flow can run concurrently (`concurrent call ...`), exposing async TOCTOU and concurrent teardown races:

```bash
# Passes sequentially (misses the async close race):
ilvm check examples/async_close_race.ilvm

# Fails with exact interleaving `call connect() -> concurrent call close() -> @await_dial Ok`:
ilvm check examples/async_close_race.ilvm --concurrency 2
```

### 2.5 Native Pure-Rust Tarjan SCC Liveness (`eventually`, `INV-ILVM-21`)

`.ilvm` supports two liveness forms verified natively in pure Rust with **zero TLA+/TLC/JVM**:

1. **Unconditional Eventually (`<> Q`)**:
   ```ilvm
   eventually LIVE_CONVERGE "Every execution eventually reaches Done" {
     phase == Done
   }
   ```
2. **Leads-To (`P ~> Q`)**:
   ```ilvm
   eventually LIVE_FINISH "Once Working, the job eventually reaches Done" {
     phase == Working ~> phase == Done
   }
   ```

**Verification Algorithm (`crates/ilvm-core/src/liveness.rs`)**:
- Restricts the complete BFS transition graph to `!Q` states reachable from `Init` (or from `P && !Q`).
- Runs **iterative $O(V + E)$ Tarjan's Strongly Connected Components** (immune to recursion stack overflow).
- Under **Strong Fairness (`SF`)** — matching fault-tolerant distributed protocols and Anvil (OSDI 2024) ESR — a property holds iff **zero inescapable bottom SCCs** exist inside the `!Q`-reachable subgraph:
  - **Legitimate retry loops pass with 0 false positives** (`examples/liveness_retry_ok.ilvm` -> `OK`), because `Ok` escapes the retry cycle toward `Done`.
  - **Deadlock sinks** (`LIVENESS_DEADLOCK`) and **multi-state livelock cycles** (`LIVENESS_LIVELOCK`, `examples/liveness_livelock_buggy.ilvm`) fail with the shortest **stem + `[C0]..[Ck]` cycle lasso counterexample**.

```bash
ilvm check examples/liveness_retry_ok.ilvm          # OK (fair retry passes)
ilvm check examples/liveness_livelock_buggy.ilvm    # FAIL LIVENESS [LIVENESS_LIVELOCK]
```

### 2.6 Native Seed-Reproducible DST Fallback (`--seed N`, `INV-ILVM-20`)

When a spec's state space exceeds `--max-states`, pass `--seed <u64>` (and optionally `--dst-trials M`) to run pure deterministic SplitMix64 trajectories beyond the BFS frontier:

```bash
ilvm check my_large_spec.ilvm --max-states 2000 --seed 42 --dst-trials 256
```

Identical seeds always produce byte-identical counterexample traces across Linux, macOS, and Windows.

### 2.7 Bidirectional Rolling-Upgrade & Canary Rollback Lenses (`migrate v1 <-> v2`, `INV-ILVM-5`, `INV-ILVM-23`)

When evolving a live persistent workflow from `version 1` to `version 2`, declare forward and (for canary rollback) reverse checkpoint mappings inside `v2.ilvm` (deployed `v1` never needs retroactive edits):

```ilvm
migrate v1 -> v2 {
  @fence_old => @quiesce_and_fence
}
migrate v2 -> v1 {
  @quiesce_and_fence => @fence_old,
  @probe_target      => @fence_old,
}
```

- `ilvm diff v1.ilvm v2.ilvm` verifies forward `v1 -> v2` checkpoint compatibility, field preservation, and invariant preservation across every reachable `v1` state.
- `ilvm diff v1.ilvm v2.ilvm --bidirectional` proves **both** forward `v1 -> v2` AND safe canary rollback `v2 -> v1` (catching unmapped new checkpoints and irreversible non-`ghost` schema additions).

### 2.8 Structured Concurrency `quorum(k of n)` (`INV-ILVM-23`)

`quorum(k of n)` unifies `race` (`1 of n`), `parallel`/`join_all` (`n of n`), and distributed majority/erasure-coding quorums (`k of n`) into one IR primitive:

```ilvm
@ec_put
quorum(2 of 3) {
  perform write_shard(DiskA);
  perform write_shard(DiskB);
  perform write_shard(DiskC);
} on {
  QuorumMet => { phase = Committed; return Ok(); }
  QuorumFailed | Ambiguous => { phase = NeedsHeal; return Err("needs_heal"); }
};
```

- **Fail-Closed**: If any branch is `mutating`, handling `Ambiguous` (or `_`) is statically required (`E_MISSING_AMBIGUOUS_HANDLER`).
- **Partial-Write Modeling**: BFS steps pending branches individually (with symmetry deduplication), so `1 Ok + 2 Rejected` reaches `QuorumFailed` *with* the partial write already applied — catching orphan-shard leaks before production.
- **Zero-Alloc Codegen**: Lowers to `Copy` `u64` branch masks (`quorum_ok_mask`, `quorum_rej_mask`, `quorum_amb_mask`) and `Input::ResumeBranch { branch, outcome }` in both `std` and `#![no_std]` Rust.

### 2.9 Adversarial `StaleRead` on `readonly stale_allowed` (`INV-ILVM-23`)

Declare cache/Informer/read-replica effects with `readonly stale_allowed`:

```ilvm
effects {
  readonly stale_allowed read_informer_phase(cur: ObjPhase) -> ObjPhase;
}
```

Whereas plain `readonly` returns fresh linearizable values, `readonly stale_allowed` also injects adversarial `StaleRead(v)` outcomes across the bounded domain — catching Kubernetes Informer / cache stale-read TOCTOU bugs unless guarded by fencing/CAS (`examples/stale_read_buggy.ilvm`).

### 2.10 Value Model (`struct`, `map<K, V>`, `secret<T>`), Pure `fn`, Quantifiers, Typed Effects, Leases & Interrupts (`INV-ILVM-25..26`)

- **Value `struct` & `map<K, V>`**: `type TurnReceipt = struct { mode: ApprovalMode, steps: u64 }` and `map<ToolId, ToolStatus>` (supporting `.insert(k, v)`, `.remove(k)`, `.len()`, `.contains_key(k)`, `.get(k)`).
- **`secret<T>` Non-Leakage**: `secret<string>` values (`secret("...")`) are statically rejected (`E_SECRET_LEAK`) if passed to any non-secret sink, printed as `<REDACTED>` in BFS traces, and emitted as redacted `Secret<T>` wrappers in Rust (`Debug` = `"<REDACTED>"`) and TypeScript.
- **Pure `fn` & Bounded Quantifiers (`forall` / `exists`)**: Pure total helper functions (`fn is_tool_allowed(...) -> bool { if ... { ... } else { ... } }`) and quantifiers (`forall x in map_or_set : P(x)`, `exists e: EnumType : P(e)`) work in invariants, preconditions, and flows across BFS, Rust, TypeScript, Quint, and Lean 4.
- **Fine-Grained Effects & Capabilities**:
  - `mutating idempotent(key_param)`: BFS deduplicates remote `apply` by `(effect, key)` across retries/crashes (contrasting with non-idempotent double-apply bugs);
  - `rejects ErrEnum` + `Rejected(code) => { ... }`: BFS forks every variant of `ErrEnum` and binds `code` in Rust/TS;
  - `requires_cap(CapName)`: Fail-Closed static capability propagation (`E_MISSING_CAPABILITY`) from effects to enclosing flows.
- **TrueTime 3-State `lease` Fields**: Marking a `state` field `lease lease_state: LeaseStatus = Valid` (enum with `Valid`, `Expired`, `Uncertain`) causes BFS to inject adversarial `@clock` drift transitions (`Valid -> Uncertain -> Expired` and `Valid -> Expired`) at every state, including mid-`@checkpoint`.
- **Checkpoint Interrupts (`on <signal> while @<label>`)**: Models mid-flight user cancellations / signals (e.g. `on user_stop while @run_tools { ... }` in `examples/codex_agent_harness.ilvm`) verified by BFS and emitted as `Input::Interrupt<Signal>` in Rust & TypeScript.

---

## 3. Built-In Runnable Examples (`examples/` & `spec/`)

| File | What It Demonstrates | Try It |
| :--- | :--- | :--- |
| [`sandbox_migrate_v1.ilvm`](../examples/sandbox_migrate_v1.ilvm) | Canonical safe cross-node migration with Fail-Closed `Ambiguous` and fencing | `ilvm check examples/sandbox_migrate_v1.ilvm` |
| [`sandbox_migrate_v1_buggy.ilvm`](../examples/sandbox_migrate_v1_buggy.ilvm) | Anti-vacuity dual catching dual-active split-brain (`INV_S1`) | `ilvm check examples/sandbox_migrate_v1_buggy.ilvm` |
| [`sandbox_migrate_v2.ilvm`](../examples/sandbox_migrate_v2.ilvm) | Rolling-upgrade lens `v1 -> v2` | `ilvm diff examples/sandbox_migrate_v1.ilvm examples/sandbox_migrate_v2.ilvm` |
| [`codex_agent_harness.ilvm`](../examples/codex_agent_harness.ilvm) | **End-to-end v0.3 Agent Harness**: `secret<T>`, `struct`, `map`, pure `fn`, `forall`, `requires_cap`, `idempotent`, `Rejected(code)`, `quorum(2 of 2)`, `on user_stop while @run_tools` | `ilvm check examples/codex_agent_harness.ilvm && ilvm test-harness examples/codex_agent_harness.ilvm --lang ts --run` |
| [`quorum_ec_write.ilvm`](../examples/quorum_ec_write.ilvm) | MinIO-style `quorum(2 of 3)` EC write + heal (100% mutation score, `#![no_std]` zero-alloc Rust) | `ilvm check examples/quorum_ec_write.ilvm && ilvm mutate examples/quorum_ec_write.ilvm --min-score 100` |
| [`stale_read_buggy.ilvm`](../examples/stale_read_buggy.ilvm) | Kubernetes Informer `readonly stale_allowed` TOCTOU caught via `StaleRead(Active)` | `ilvm check examples/stale_read_buggy.ilvm` |
| [`async_close_race.ilvm`](../examples/async_close_race.ilvm) | Passes at `--concurrency 1`, catches concurrent `.await` close TOCTOU at `--concurrency 2` | `ilvm check examples/async_close_race.ilvm --concurrency 2` |
| [`liveness_retry_ok.ilvm`](../examples/liveness_retry_ok.ilvm) | Safe fault-retry loop passing Tarjan SCC `P ~> Q` Liveness | `ilvm check examples/liveness_retry_ok.ilvm` |
| [`liveness_livelock_buggy.ilvm`](../examples/liveness_livelock_buggy.ilvm) | Anti-vacuity multi-state livelock cycle (`ErrA <-> ErrB`) caught with lasso witness | `ilvm check examples/liveness_livelock_buggy.ilvm` |
| [`spec/cegar_verifier.ilvm`](../spec/cegar_verifier.ilvm) | **Pragmatic Self-Hosting**: `ilvm-cli`'s own `--verify-repro` CEGAR decision core compiled to FVDD Rust | `ilvm check spec/cegar_verifier.ilvm && ilvm mutate spec/cegar_verifier.ilvm --min-score 100` |
| [`runtime_trace_*.jsonl`](../examples/runtime_trace_valid.jsonl) | Valid, ambiguous-abort, and skipped-fence JSONL traces | `ilvm trace-check` / `ilvm trace-coverage` / `ilvm trace-mine` |
