---
name: ilvm
description: Use ILVM to formally verify Rust, TypeScript/JS, Python, Go, and Java state machines or `.ilvm` protocol specs without TLA+ or a JVM. Supports zero-intrusion AST+CFG scanning, code-first BFS/Tarjan-SCC model checking, live concrete CEGAR reproduction, PR contract diffing, runtime trace verification, Z3 k-induction, Lean 4 proof export, and 5-language verified codegen.
---

# ILVM — Intent-Level Virtual Machine

Use `ilvm` to find state-machine lifecycle bugs in existing codebases (zero rewrite) and to model-check, prove, and compile critical protocol cores in `.ilvm`.

Always prefer progressive, evidence-gated verification: start zero-intrusion on real source code, concretize and execute counterexamples against the real runtime before claiming any bug is confirmed, and escalate to `.ilvm` specs + Z3/Lean 4 proofs for critical P0 cores.

## 0. Check Installation & Grammar Card

Verify `ilvm` is available (single native binary, zero JVM):

```sh
ilvm --version
```

If writing or editing `.ilvm` specs, load the live `<400`-token grammar card instead of relying on memory:

```sh
ilvm inspect --grammar
```

For full CLI flags or docs, read `llms.txt` in the ILVM repository root (or `docs/cli-reference.md` and `docs/code-first-and-cegar.md`).

## 1. Progressive 4-Tier Workflow

Choose the lowest tier that answers the user's question, and escalate only as needed:

### Tier 1 — Zero-Build Structural Radar & PR Seam Gate (Rust / TS / JS / Python / Go / Java)

Scan a workspace or changed paths in milliseconds with zero build setup:

```sh
ilvm check <path> --fast
ilvm diff <path> --base main --format seam
```

What Tier 1 catches structurally (zero identifier wordlists, alpha-invariant):
- `IMPLICIT_FSM`: multi-`bool` / `Option` / `AtomicBool` / coupled-collection lifecycles
- `ASYMMETRIC_CLEANUP` & `MISSING_TEARDOWN_CLEANUP`: teardown/drop paths forgetting sibling resources
- `EARLY_RETURN_STATE_TEAR`: state mutated before `?` / `throw` / `raise` / error-return without rollback
- `ASYNC_AWAIT_CANCEL_UNSAFE`: resource/flag mutated before `.await` without cancel-safe cleanup

**Hard rule:** Tier 1 findings are **suspects (candidates)**, NEVER confirmed bugs. Always proceed to Tier 2 / Tier 2.8 or a real runtime reproducer before declaring a confirmed bug.

### Tier 2 — Zero-TLA+ Code-First Model Checking (`fsm-check` / `extract`)

Extract a class/struct's control plane (pure or impure I/O) and run native Rust BFS + Tarjan SCC:

```sh
ilvm check <file> --type <TypeName>
ilvm check <file> --type <TypeName> --concurrency 2
ilvm check <file> --type <TypeName> --suggest-invariants
ilvm extract <file> --type <TypeName> --out <spec.ilvm>
```

Check:
- `discovered_implicit_states`, `mutex_enum_candidates`, `STATE_SPACE_EXPLOSION`, `GHOST_STATE_RATIO`
- `INVARIANT_VIOLATION`, `DEADLOCK`, `LIVELOCK_TRAP` (Tarjan SCC), `TERMINAL_RESURRECTION`
- Confidence grade: `EXACT` (no abstract external guard `cond_k`) vs `SYMBOLIC` (traversed an abstracted external condition)

### Tier 2.8 — Concrete CEGAR Verification & Zero-`Clone` Stateless Replay

Before reporting ANY finding from Tier 1/2 as a confirmed bug, verify it against the real runtime:

```sh
# Auto-emit and execute a concrete reproducer against real code (Rust/Node/Python/Go/Java)
ilvm check <file> --type <TypeName> --verify-repro

# Or emit standalone repro / coverage-guided stateless replay + SplitMix64 DST harnesses
ilvm fsm-check <file> --type <TypeName> --emit-repro <out_dir>
ilvm fsm-check <file> --type <TypeName> --emit-replay <out_dir> --replay-seed 42 --replay-depth 4
```

Interpret verdicts strictly:
- `CONFIRMED_REAL_BUG` (`[CEGAR-CONFIRMED ON REAL CODE]`) → Real bug reproduced on concrete code.
- `SPURIOUS_ABSTRACT_PATH` (`[CEGAR-REFUTED]`) → False alarm blocked by concrete data-plane logic; do NOT report as a bug.
- For frontend/UI/browser libraries (React, Vue, DOM, WebSocket, timers), also reproduce in a real browser / native test suite via legitimate public APIs.

### Tier 3 — Spec-First `.ilvm` Protocols, Distributed Clusters, Unbounded Proofs & Codegen

Use `.ilvm` when verifying critical protocols, concurrency/fault-injection (`Ambiguous`, `StaleRead`, `Cancel`), distributed `cluster` topologies, rolling upgrades, or generating verified 5-language cores:

```sh
# Static check (<1ms) + exhaustive BFS + WF/SF liveness
ilvm check spec.ilvm --fairness weak

# Unbounded Z3 SMT k-induction proof
ilvm check spec.ilvm --smt --mode kinduction --solver z3

# Anti-vacuity mutation testing (excludes proven-bisimilar equivalent mutants)
ilvm check spec.ilvm --mutate

# 2-safety hidden-state non-interference (hidden fields + reveals(...))
ilvm check spec.ilvm --check-hidden

# Rolling-upgrade / canary rollback verification (v1 <-> v2)
ilvm diff v1.ilvm v2.ilvm --bidirectional

# Verified zero-alloc codegen, proof exports (Lean 4 / TLA+ / SMT), Mermaid graph, TCK harness
ilvm build spec.ilvm --emit rust,ts,python,go,java,lean,tla,mermaid,harness --out out/
```

### Runtime Verification (`ilvm trace`)

Validate production or test JSONL/OTel logs against an `.ilvm` contract or compare shadow rollouts:

```sh
ilvm trace ingest logs.jsonl --format auto --spec spec.ilvm --out normalized.jsonl
ilvm trace check spec.ilvm normalized.jsonl
ilvm trace cov spec.ilvm normalized.jsonl
ilvm trace diff old.jsonl new.jsonl --spec spec.ilvm --export-cex cex/
ilvm trace consistency history.jsonl --model linearizable
```

## 2. Anti-Cheating & Honesty Guardrails

Follow these rules strictly on every run:

1. **Never weaken a specification to make a check pass.** Do not relax invariants, shrink state bounds (`--max-u64`, `--max-states`), drop `Ambiguous` handlers, or add unrealistic fairness assumptions just to turn red into green. Change a property only when the actual requirements justify it.
2. **Never claim an unverified static/abstract finding is a confirmed bug.** Explicitly label static/abstract findings as *Candidate / Unverified* until real-runtime reproduction succeeds through legitimate public APIs.
3. **Never hide skipped scope or truncation.** If BFS hits `--max-states`, `u64_bound_clipped`, or `INDUCTIVE_STEP_SPURIOUS` / `INCONCLUSIVE`, report the exact status and bounds — a truncated or inconclusive run is NOT an unbounded pass.
4. **Always run anti-vacuity checks on new `.ilvm` specs.** Verify `ilvm check spec.ilvm --mutate` kills non-equivalent mutants so invariants are not vacuously true.
5. **Respect external repo contribution rules before filing upstream issues/PRs.** Check `CONTRIBUTING.md` and duplicate issues first; describe real symptoms and minimal reproductions rather than dumping raw tool output.

## 3. Required Output When Reporting Results

When presenting verification results to the user, include:

1. **Exact command(s) run** and target files/types/specs.
2. **Verification scope & status**: tier used, bounds (`--max-u64`, `--concurrency`, `--fairness`), distinct states explored (or SMT/Lean proof status), and whether any truncation occurred.
3. **Evidence-labeled findings**:
   - Confirmed bug (with concrete repro steps / `--verify-repro` or native test output), OR
   - Candidate / Unverified (explicitly noting why concrete reproduction has not yet run), OR
   - Passed within stated bounds (or `PROVED_UNBOUNDED` via Z3/Lean).
4. **Actionable counterexample trace**: numbered state transitions / events leading to the violation mapped back to source lines, and ask before modifying production code if the fix involves a behavioral/contract choice.
