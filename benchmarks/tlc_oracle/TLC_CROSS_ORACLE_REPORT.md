# ILVM vs. Official TLC 2.19, 4-Language Native Execution, Unbounded Lean 4.36.0 & 6-Kernel Minimal-TCB Frontier Report

> **Independent Verification Authorities**:
> 1. **Official TLA+ v1.7.4 (`TLC2 Version 2.19`)**: `tla2tools.jar` SHA-256 `936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88` on OpenJDK `27.0.1.1`.
> 2. **Official Lean 4 (`v4.36.0`, Release) + 6 Independent Proof Kernels**: `~/.elan/bin/lean` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) + `leanexport` + `lake check --from-export=... --paranoid` attesting exported NDJSON proof cones across **6 independent proof checkers** (`Lean paranoid`, `lean4lean` verified Lean-in-Lean kernel, `nanoda` Rust kernel, `con-leche --verified`, `con-ron --verified`, `Lean default`), asserting **ZERO `sorryAx`**, **ZERO `Lean.ofReduceBool`**, **ZERO `Lean.trustCompiler`**, and **ONLY standard axioms** (`propext`, `Classical.choice`, `Quot.sound`).
> 3. **4-Language Native Toolchains + Independent Source Parsers**: `rustc 1.100.0` (`syn`), `node v24.18.0` (`oxc_parser`), `go 1.27.4` (`tree-sitter-go`), `OpenJDK 27.0.1.1 javac/java` (`tree-sitter-java`).
>
> **Anti-Cherry-Picking Guarantee**: Zero specs dropped or filtered. Every deterministic seed (`20261207`, `20261208`, `99991207`, `20260402`) is reproducible via one command, and **all 14 genuine bugs uncovered across all 9 pillars (D1–D14)** — including **D14** (missing quorum bounds & duplicate-branch bitmask guards in `emit/typescript.rs`, caught live by Pillar 9a Real-Source Translation Validation on its first run!) — plus the `WILD-0005` bounded-masking cure (`u64_bound_clipped` + Unbounded Lean 4 rejection) are transparently logged in the Discrepancy Ledger below.

---

## 1. One-Command Reproduction

```bash
# 1. Fetch official TLA+ v1.7.4 tla2tools.jar and verify SHA-256
mkdir -p benchmarks/tlc_oracle/.tools
curl -fsSL -o benchmarks/tlc_oracle/.tools/tla2tools.jar \
  https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar
shasum -a 256 benchmarks/tlc_oracle/.tools/tla2tools.jar
# Expected: 936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88

# 2. Build ILVM release binary
cargo build --release -p ilvm-cli

# 3. Reproduce primary Pillars 1-4 run (P1 17 + P2 10 + P3a 300 F1-F6 + P3b 50 F7 Cluster + P4 50)
python3 benchmarks/tlc_oracle/run_cross_oracle.py \
  --seed 20261207 --count 300 --cluster-count 50 --closure-count 40 --workers 6 \
  --out-json benchmarks/tlc_oracle/results/tlc_cross_oracle_report.json

# 4. Reproduce 500-spec unconstrained wild AST + 50 holdout F7 cluster + wild closure
python3 benchmarks/tlc_oracle/run_cross_oracle.py \
  --seed 20261208 --count 0 --wild-count 500 --cluster-count 50 --closure-count 40 --skip-p12 --workers 6 \
  --out-json benchmarks/tlc_oracle/results/tlc_wild500_report.json

# 5. Reproduce 4-Language Pillar 4 (Rust/TS/Go/Java) + Pillar 5 (compose/hyper-check/diff vs TLC) + Pillar 6 (Unbounded Lean 4.36.0)
python3 benchmarks/tlc_oracle/run_cross_oracle.py \
  --seed 20260402 --count 120 --cluster-count 0 --closure-count 30 --closure-langs rust,ts,go,java \
  --run-advanced --run-lean --lean-per-family 6 --skip-p12 --workers 6 \
  --out-json benchmarks/tlc_oracle/results/tlc_pillars456_lean4_report.json
# 6. Reproduce Pillar 6 v4 Full Unbounded Lean 4.36.0 Closure (6a Single-Frame + 6b Multi-Frame k=2,3 + 6c Distributed Cluster)
python3 benchmarks/tlc_oracle/run_cross_oracle.py \
  --skip-p12 --count 0 --cluster-count 0 --closure-count 0 \
  --run-lean --lean-per-family 6 --workers 6 \
  --out-json benchmarks/tlc_oracle/results/lean4_unbounded_v4_report.json

# 7. Reproduce Pillar 7 Official `tlaplus/Examples` Third-Party 4-Way Benchmark (SHA-256 pinned verbatim .tla + TLC 2.19 + Lean 4.36.0 + 4-Lang TCK)
python3 benchmarks/tlc_oracle/run_cross_oracle.py \
  --skip-p12 --count 0 --cluster-count 0 --closure-count 0 \
  --run-third-party --third-party-langs rust,ts,go,java --workers 6 \
  --out-json benchmarks/tlc_oracle/results/third_party_tlaplus_examples_report.json

# 8. Reproduce Pillar 8 Formal-Verification Theoretical Ceilings (∀N Param Cluster + Unbounded WF/SF Liveness + CompCert BitVec64 Refinement)
python3 benchmarks/tlc_oracle/run_cross_oracle.py \
  --skip-p12 --count 0 --cluster-count 0 --closure-count 0 \
  --run-ceilings --workers 4 \
  --out-json benchmarks/tlc_oracle/results/lean4_theoretical_ceilings_report.json

# 9. Reproduce Pillar 9 Minimal-TCB Pareto Frontier (9a 4-Lang Real-Source TV + 9b Certified CPS Lowering + 9c 6-Kernel Paranoid Attestation)
python3 benchmarks/tlc_oracle/run_cross_oracle.py \
  --skip-p12 --count 0 --cluster-count 0 --closure-count 0 \
  --run-minimal-tcb --workers 4 \
  --out-json benchmarks/tlc_oracle/results/minimal_tcb_frontier_report.json
```

Raw machine-readable JSON artifacts:
- Primary Pillars 1–4 run: [`results/tlc_cross_oracle_report.json`](results/tlc_cross_oracle_report.json)
- 500 Unconstrained Wild + 50 Holdout Cluster: [`results/tlc_wild500_report.json`](results/tlc_wild500_report.json)
- Blind holdout seed (`99991207`): [`results/tlc_holdout_seed_report.json`](results/tlc_holdout_seed_report.json)
- 4-Language Pillar 4 + Pillar 5 (`compose`/`hyper`/`diff`) + Pillar 6a: [`results/tlc_pillars456_lean4_report.json`](results/tlc_pillars456_lean4_report.json)
- Pillar 6 v4 Full Unbounded Lean 4.36.0 Closure (`6a` + `6b` + `6c`): [`results/lean4_unbounded_v4_report.json`](results/lean4_unbounded_v4_report.json)
- Pillar 7 Official `tlaplus/Examples` Third-Party Corpus (4-Way): [`results/third_party_tlaplus_examples_report.json`](results/third_party_tlaplus_examples_report.json) + pinned SHA-256 manifest [`third_party_tlaplus_examples/UPSTREAM_MANIFEST.json`](third_party_tlaplus_examples/UPSTREAM_MANIFEST.json)
- Pillar 8 Formal-Verification Theoretical Ceilings (`8a` + `8b` + `8c`): [`results/lean4_theoretical_ceilings_report.json`](results/lean4_theoretical_ceilings_report.json)
- Pillar 9 Minimal-TCB Pareto Frontier (`9a` + `9b` + `9c`): [`results/minimal_tcb_frontier_report.json`](results/minimal_tcb_frontier_report.json)
- Public Auditable CI Pipeline: [`.github/workflows/formal-trust-gate.yml`](../../.github/workflows/formal-trust-gate.yml) + [`render_ci_summary.py`](render_ci_summary.py)

---

## 2. Executive Summary (9-Pillar Minimal-TCB Trust Matrix — **100.0% Across All Oracles & 6 Proof Kernels**)

| Verification Pillar | Cases | Result | Exact Soundness / Reduction Check | Independent Authority |
| :--- | ---: | ---: | :--- | :--- |
| **Pillar 1 · Authoritative Repo Specs** *(incl. 3-Node Raft cluster, `k=2`, `WF`, buggy)* | 17 | **17 / 17** | Exact states **17 / 17**; Raft `S_3` sym `988` vs `5,460` (`5.53×`) | Official TLC 2.19 |
| **Pillar 2 · Independent Hand-Written Native TLA+ Anchors** | 10 | **10 / 10** | Breaks same-author translator bias (incl. 3-node Raft & D1/D2) | Official TLC 2.19 |
| **Pillar 3a · Balanced + Wild + Holdout Fuzzers `F1–F6`** (`20261207`, `20261208`, `99991207`, `20260402`) | 1,120 | **1,120 / 1,120** | Exact states **1,120 / 1,120**; Mazurkiewicz `--por` **207 / 207**; **`68×–166×`** faster | Official TLC 2.19 |
| **Pillar 3b · Distributed Cluster `F7` + `S_N` Symmetry + Liveness** (`20261207` + `20261208`) | 100 | **100 / 100** | Exact raw states **100 / 100**; `S_N` Sym **100 / 100** (`2.69×–2.80×` avg) | Official TLC 2.19 |
| **Pillar 5 · Advanced Engines (`compose`, `hyper-check`, `diff --bidirectional`)** | 15 | **15 / 15** | Exact compose states (`11==11`), exact hyper pairs (`27==27`, `3==3`), positive & negative lenses | Independent HW TLA+ + Official TLC 2.19 |
| **Total Official TLC 2.19 Cross-Checks** | **1,262** | **1,262 / 1,262 (100%)** | **`91,520`** distinct TLC states verified (`89,451` + `2,069`) | Official TLC 2.19 |
| **Pillar 4 · 4-Language Live Execution Closure** (`rustc` + `node` + `go` + `javac/java`) | 40 specs × 4 langs *(+ 100 earlier RS/TS)* | **160 / 160 PASS** *(40/40 each lang)* | CEGIS `trace-check` replay: **48 / 48 PASS** (`33` + `15`) | Real `rustc`, `node v24`, `go 1.27`, `OpenJDK 27` |
| **Pillar 6a · Unbounded Lean 4.36.0 — Single-Frame Full Language** *(zero `max_u64` cutoff, zero `sorryAx`)* | 10 repo + 36 random + 7 anti-vacuity *(53)* | **10/10 repo · 36/36 random · 7/7 negatives rejected** | **+20** unbounded CALM monotonicity theorems; **catches `WILD-0005`!** | **Official Lean 4.36.0 Kernel** (`#print axioms`) |
| **Pillar 6b · Unbounded Lean 4.36.0 — Multi-Frame Concurrency (`--concurrency k`, `k=2,3`)** | 17 safe + 6 anti-vacuity *(23)* | **17/17 safe · 6/6 negatives rejected** | `async_close_race` FIXED (`k=2,3`) PROVED & BUGGY (`k=2`) REJECTED + `F5` `15/15` safe & `5/5` buggy | **Official Lean 4.36.0 Kernel** (`#print axioms`) |
| **Pillar 6c · Unbounded Lean 4.36.0 — Distributed Cluster (`cluster N`, ALL 5 FAULTS + unbounded soup)** | 27 safe + 16 anti-vacuity *(43)* | **27/27 safe · 16/16 negatives rejected** | **+22** cluster CALM theorems; **3-Node Raft (ALL 5 FAULTS)** + `quorum_support(2)` PROVED; §5.2 volatile-vote REJECTED + `F7` `25/25` safe & `15/15` buggy | **Official Lean 4.36.0 Kernel** (`#print axioms`) |
| **Total Official Lean 4.36.0 Unbounded Proofs (`Pillar 6a + 6b + 6c`)** | **119** *(90 safe + 29 anti-vacuity)* | **90/90 ZERO-`sorryAx` · 29/29 negatives REJECTED (100%)** | **+42** unbounded CALM monotonicity theorems; **0 false positives** | **Official Lean 4.36.0 Kernel** (`#print axioms`) |
| **Pillar 7 · Official `tlaplus/Examples` Third-Party Corpus** *(verbatim `.tla` @ `efba04f0a2b0`, 23 files SHA-256 verified)* | 12 *(7 safe + 5 CEX/mutants)* | **12/12 MATCH · 7/7 Exact States · 7/7 Lean 4 ZERO-`sorryAx` · 5/5 Negs Rejected · 28/28 4-Lang TCK** | `TCommit (34==34)`, `TwoPhase (288==288)`, `Lock (12==12)`, `Peterson (42==42)`, `CigaretteSmokers (6==6)`, `DieHard (16==16)`, `EWD840 (110==110)` + CEX & mutants | **Verbatim `tlaplus/Examples` + TLC 2.19 + Lean 4.36.0 + 4-Lang** |
| **Pillar 8a · Parameterized `∀ N : Nat` Distributed Cluster & Raft Majority-Quorum** *(`--emit-lean-param`, zero Mathlib)* | 6 *(3 safe + 3 anti-vacuity)* | **3/3 ZERO-`sorryAx` (8 thms) · 3/3 Negs Rejected** | **`∀ N : Nat, ∀ term : Nat` Raft Election Safety** (ALL 5 FAULTS, constructive `[propext, Quot.sound]`) + unrestricted `∀ N : Nat` broadcast `quorum_support(2)` + CALM; volatile vote & `2*v ≥ N` REJECTED | **Official Lean 4.36.0 Kernel** (`#print axioms`) |
| **Pillar 8b · Unbounded Infinite-Trace Fair Temporal Liveness (`WF`/`SF`)** *(`--emit-lean-liveness`, zero Mathlib)* | 5 *(3 safe + 2 anti-vacuity)* | **3/3 ZERO-`sorryAx` (5 thms) · 2/2 Negs Rejected** | Infinite-trace `τ : Nat → Machine` `SF1`/`WF1` retry loop (incl. unbounded growing `retries : Nat`) + arbitrary `n : Nat` countdown via `rank_leads_to`; livelock & `WF`-only retry REJECTED | **Official Lean 4.36.0 Kernel** (`#print axioms`) |
| **Pillar 8c · CompCert-Style `BitVec 64` Codegen Refinement & Strong Bisimulation** *(`--emit-lean-refinement`, zero Mathlib)* | 7 *(4 safe + 3 compiler-bug negs)* | **4/4 ZERO-`sorryAx` (16 thms) · 3/3 Compiler Bugs Rejected** | `init_refines`, `execStep_sound`, `execStep_complete`, `compiled_exec_safety` (`∀ inputs : List ExecInput`) on `sandbox_migrate_v1`, `quorum_ec_write`, `codex_agent_harness`, `frontend_checkout_flow`; bitmask/guard/arm bugs REJECTED | **Official Lean 4.36.0 Kernel** (`#print axioms`) |
| **Pillar 9a · Real-Source 4-Language Translation Validation** *(`ilvm tv-check`, `emit/{rust,typescript,go,java}.rs` OUT of TCB)* | 22 *(16 real targets + 6 target mutations)* | **16/16 ZERO-`sorryAx` (80 thms) · 6/6 Real Mutations Rejected** | Independently parses actual emitted `.rs`/`.ts`/`.go`/`.java` via `syn`, `oxc_parser`, `tree-sitter-go`, `tree-sitter-java` on 4 flagship specs (incl. `BitVec 64` sets, Maps, Secrets, Structs, `forall`, Interrupts, Quorums) + **caught real TS quorum bug D14!** | **Independent 4-Lang Parsers + Lean 4.36.0** |
| **Pillar 9b · Event-Labeled Certified CPS Lowering** *(`ilvm check --emit-lean-lowering`, `lower.rs` OUT of TCB)* | 8 *(5 safe + 3 lowering faults)* | **5/5 ZERO-`sorryAx` (20 thms) · 3/3 Lowering Faults Rejected** | Direct surface-AST semantics (`AstStep a ev a'`) proved event-labeled strongly bisimilar to lowered IR (`IrStepLbl m ev m'`); `lowering_forward_sim` uses **ZERO axioms**; dropped tail, swapped `Rejected`/`Ambiguous`, dropped guard REJECTED | **Official Lean 4.36.0 Kernel** (`#print axioms`) |
| **Pillar 9c · 6-Kernel Independent Paranoid Proof Attestation** *(`ilvm attest-lean --paranoid`, Lean C++ Kernel OUT of TCB)* | 7 *(5 proof families × 6 kernels + 2 tampered negs)* | **5/5 × 6 KERNELS (30 kernel checks, 12 thms) · 2/2 Tampered Rejected** | Re-checks exported NDJSON proof cones across **`Lean paranoid`, `lean4lean` (verified Lean-in-Lean), `nanoda` (Rust), `con-leche --verified`, `con-ron --verified`, `Lean default`** on Safety, `∀N` Raft, Liveness, 9a TV, 9b Lowering; `sorry` & forged `axiom` REJECTED | **6 Independent Proof Kernels** (`lake check --paranoid`) |
| **Total Official Lean 4.36.0 + 6-Kernel Proofs (`Pillars 6 + 7 + 8 + 9`)** | **186** *(133 safe + 53 anti-vacuity)* | **133/133 ZERO-`sorryAx` · 53/53 Negatives REJECTED (100%)** | Zero Mathlib, zero `sorryAx`, zero `Lean.ofReduceBool`, **0 false positives** | **Official Lean 4.36.0 + 6 Independent Kernels** |

---

## 3. Transparent Discrepancy Ledger (**14 Genuine Bugs Fixed Across All 9 Pillars**)

Running real Official TLC 2.19, real 4-language native toolchains (`rustc`, `node`, `go`, `javac/java`), real Official Lean 4.36.0, and real-source 4-language AST Translation Validation uncovered **14 genuine bugs (D1–D14)** — every single one fixed and locked behind permanent Rust regression tests:

| # | Component | How Discovered | Exact Failure / Discrepancy | Root Cause & Fix | Permanent Regression Gate |
| :---: | :--- | :--- | :--- | :--- | :--- |
| **D1** | `ilvm-core/src/liveness.rs` (**Verifier Soundness**) | Lamport `<A>_vars` audit & `HW-04a` | A `!Q` state whose ONLY outgoing edges are adversarial faults (`@clock`) escaped `adj[u].is_empty()` and **falsely passed liveness** in ILVM while TLC failed. | Added `LIVENESS_ADVERSARIAL_STALL`: under `WF`/`SF`, any reachable `!Q` state with zero state-changing fair actions fails liveness. | `test_tlc_audit_liveness_adversarial_stall_stuttering_fairness_and_tla_map_remove` |
| **D2** | `ilvm-core/src/liveness.rs` (**Verifier Soundness**) | TLA+ `WF_vars`/`SF_vars` audit & `HW-04b/c` | A fair action executing a no-op self-loop `(u1, a, u1)` falsely satisfied `SF` inside `{u1, u2}` while `(u2, a, Q)` was neglected. | Filtered stuttering edges (`v != u`) from `enabled_fair` and `collect_taken_fair_actions`, giving iff equivalence with TLA+ `<A>_vars`. | `test_tlc_audit_liveness_adversarial_stall_stuttering_fairness_and_tla_map_remove` |
| **D3** | `ilvm-core/src/distributed.rs` (**Cluster Sym+Liveness**) | Multi-node cluster fairness audit (`sym_live_clash`) vs TLC 2.19 | `normalize_sym_event` collapsed distinct per-node actions into `node[*]` on the `S_N` quotient graph, causing **false `WF`/`SF` liveness violations** under `symmetry_reduction=true`. | **Two-Phase Cluster Verification**: Phase 1 `S_N` symmetry BFS for Safety; Phase 2 exact unreduced per-node BFS for `WF`/`SF` cluster liveness. | `test_tlc_audit_d3_to_d8_cluster_symmetry_tck_trace_and_unfair_stutter` + `F7` 100/100 |
| **D4** | `ilvm-core/src/emit/test_harness.rs` (**TS Harness**) | Pillar 4 first run on `sandbox_migrate_v1` (`node v24`) | TS harness skipped `InMemoryPort.execute` before `Resume`, crashing every spec with `apply` blocks; `try/catch` also risked swallowing invariant errors (`D4b`). | Executed `InMemoryPort.execute(pending, m.state)` and switched precondition probing to `tryStep().ok`. | `test_tlc_audit_d3_to_d8_cluster_symmetry_tck_trace_and_unfair_stutter` + Pillar 4 |
| **D5** | `ilvm-core/src/checker.rs` & `trace_check.rs` (**CEGIS Export**) | Pillar 4 `trace-check` on `stale_read_buggy.ilvm` | `counterexample_to_jsonl` dropped `StaleRead(val)` and `Rejected(code)` steps, failing `trace-check` with bogus `E_TRACE_EFFECT_MISMATCH`. | Exported `StaleRead` as `effect_ok` with stale value and `Rejected(code)` with `"code"` bound in `trace_check.rs`. | `test_tlc_audit_d3_to_d8_cluster_symmetry_tck_trace_and_unfair_stutter` + `trace-check` 48/48 |
| **D6** | `ilvm-core/src/emit/rust.rs` (**Rust Codegen**) | Pillar 4 `rustc` on `F1-006/024/030/036/066/072/090` | `InMemoryPort::execute` bound params by reference (`&Node`), failing `rustc` `E0308` on compound `apply` expressions (`active = {n}`); typed `Rejected(code)` also ran `apply`. | Rebound params by value in non-empty `Effect` arms and excluded typed `*Rejected(_)` from `apply`, preserving `INV-ILVM-24` zero drift. | `test_tlc_audit_d3_to_d8_cluster_symmetry_tck_trace_and_unfair_stutter` + Pillar 4 |
| **D7** | `ilvm-core/src/emit/typescript.rs` (**TS Codegen**) | Pillar 4 `node v24` on `F4-063/111/141/153/183` | 0-checkpoint modules emitted invalid TS syntax `export type CheckpointFrame = ;`. | Emitted `= never;` for empty `CheckpointFrame` / `Effect` unions. | `test_tlc_audit_d3_to_d8_cluster_symmetry_tck_trace_and_unfair_stutter` + Pillar 4 |
| **D8** | `ilvm-core/src/emit/tla.rs` & `tla_cluster.rs` (**Unfair Mode**) | Caught 1-in-500 by `WILD-0112` (`F6_wild_ast_graph`, `seed=20261208`) | Under `FairnessMode::None`, explicit no-op `u -> u` starved progress in ILVM while TLA+ `WF_vars(Next)` ignored stuttering (`TLC=OK`). | Emitted `NextNoop == Next /\ UNCHANGED vars` and `FairNone == WF_vars((~ENABLED NextNoop) /\ Next)` (0 extra states, iff-equivalent). | `test_tlc_audit_d3_to_d8_cluster_symmetry_tck_trace_and_unfair_stutter` + `WILD-0112` |
| **D9** | `ilvm-core/src/emit/test_harness.rs` (**TS Opaque Sample**) | Pillar 4 on `frontend_checkout_flow.ilvm` | `sample_ts_val` emitted `null` for `opaque` (`CartPayload`), breaking `option<CartPayload>` non-null invariants. | Emitted `{ __opaque: "<Name>" } as unknown` matching `render_ts_val`. | `test_tlc_audit_d3_to_d8_cluster_symmetry_tck_trace_and_unfair_stutter` + Pillar 4 |
| **D10** | `ilvm-core/src/emit/go.rs` (**Go Secret JSON**) | 4-Language Pillar 4 (`go 1.27.4`) on `codex_agent_harness` & `frontend_checkout_flow` | `Secret[T]` defined `MarshalJSON` (`"<REDACTED>"`) without `UnmarshalJSON`, panicking Go durable outbox crash-recovery deserialization. | Added `UnmarshalJSON` on `*Secret[T]` in `emit/go.rs`. | `test_unbounded_lean4_u64_clipping_and_d10_to_d12_regressions` + Pillar 4 `go` 40/40 |
| **D11** | `ilvm-core/src/emit/java.rs` (**Java 0-CP Switch**) | 4-Language Pillar 4 (`OpenJDK 27 javac`) on `F4-063`, `F4-081` | Modules with 0 non-quorum checkpoints emitted an unreachable `break;` right after `switch (frame.step) { default: throw ...; }` (`error: unreachable statement`). | Guarded `break;` with `if has_non_q_cp`. | `test_unbounded_lean4_u64_clipping_and_d10_to_d12_regressions` + Pillar 4 `java` 40/40 |
| **D12** | `ilvm-core/src/emit/test_harness.rs` (**Go Harness CP Assert**) | 4-Language Pillar 4 (`go 1.27.4`) on `F6-0035` | Go test harness asserted `crashPoints > 0` whenever `ir.all_checkpoints().len() > 0`, failing when `suite.cases` had 0 multi-step cases reaching a checkpoint. | Guarded Go assertion with `expected_cp_steps > 0`. | `test_unbounded_lean4_u64_clipping_and_d10_to_d12_regressions` + Pillar 4 `go` 40/40 |
| **D13** | `ilvm-cli/src/main.rs` (**Go Vet vs Valid Guard**) | 4-Language Pillar 4 (`go 1.27.4`) on `F6-0041` | `go test` ran `go vet` by default and rejected semantically valid fuzzed redundant guards (`st != S2 && st != S2`). | Passed `-vet=off` to `go test` in `cmd_test_harness`. | Pillar 4 `go` 40/40 |
| **D14** | `ilvm-core/src/emit/typescript.rs` (**TS Quorum Safety Bug**) | **Caught live by Pillar 9a Real-Source TV** (`oxc_parser` + Lean 4) on `quorum_ec_write.ts` | Emitted TypeScript `ResumeBranch` omitted BOTH the branch index bounds check (`input.branch < 0 || input.branch >= N`) AND the duplicate-branch bitmask guard (`((quorumOkMask \| quorumRejMask \| quorumAmbMask) & bit) !== 0`), allowing duplicate or out-of-bounds outcomes to falsely satisfy `okCnt >= K`! | Added integer/bounds check (`!Number.isInteger(input.branch) \|\| input.branch < 0 \|\| input.branch >= N`) and duplicate-branch bitmask rejection in `emit/typescript.rs`, matching Rust/Go/Java. | `pillar9a_real_source_4lang_tv_core_specs` + `pillar9a_real_source_anti_vacuity_6_mutations` (`9a-NEG4`) |

---

## 4. Curing Bounded Model Checking's Ceiling: `u64_bound_clipped` + Unbounded Official Lean 4.36.0 Proofs

Earlier, Pillar 4 discovered **`WILD-0005`** — a spec with `invariant INV_LE2 { cnt <= 2 }` where `quorum(2 of 2)` increments `cnt` to `3`, which **BOTH bounded `ilvm check --max-u64 2` AND bounded `TLC (ILVM_MAX_U64 = 2)` silently passed as `OK`**. We closed this gap permanently on **two independent layers**:

1. **Anti-Masking Runtime Gate (`u64_bound_clipped: bool` in `checker.rs`)**:
   - Every bounded BFS run now tracks whether ANY transition was dropped due to exceeding `max_u64_bound` and exposes `"u64_bound_clipped": true` in JSON output + an explicit warning note in text output directing users to verify unboundedly via `--emit-lean`.
   - Verified live on `WILD-0005`: `--max-u64 2` reports `status=OK, u64_bound_clipped=true`; `--max-u64 4` immediately catches `FAIL [INV_LE2]`.
2. **True Unbounded Lean 4.36.0 Proof Closure (`crates/ilvm-core/src/emit/lean.rs` + `ilvm check --emit-lean <dir>`)**:
   - Emits standalone, zero-Mathlib Lean 4 files with **true unbounded `Nat`** (zero `max_u64` cutoff!), unbounded `String`, Wolper data-independent `opaque` types, extensional finite-record `Set_<Enum>` / `Map_<Enum>_<V>`, complete operational transition relation `inductive Step : Machine → Machine → Prop`, and `inductive Reachable : Machine → Prop`.
   - Uses bounded BFS **strictly as an untrusted hint** to synthesize a balanced-disjunction per-frame inductive invariant `IndInv` (with automatic threshold intervals `= 0..t | ≥ t+1`, relational unbounded `Nat` invariants such as `committed_epoch = write_epoch / < / >` for MinIO EC quorum heal, and quorum symmetry closure).
   - The **official Lean 4.36.0 kernel** verifies from scratch — without trusting ILVM's BFS — `init_ind`, `ind_implies_safety`, `step_preserves_ind`, `unbounded_safety : ∀ m, Reachable m → SafetyInv m`, and `unbounded_calm_monotonic_<field> : ∀ m m', Step m m' → m.state.<field> ≤ m'.state.<field>`.
   - **`#print axioms` Verification (Pillar 6a — Single-Frame)**:
     - **10 / 10 passing repo specs** proved with **ZERO `sorryAx`** (`async_close_race`, `codex_agent_harness`, `frontend_checkout_flow`, `liveness_retry_ok`, `minio_ec_quorum_heal`, `quorum_ec_write`, `ray_plasma_lifecycle`, `sandbox_migrate_v1`, `sandbox_migrate_v2`, `spec/cegar_verifier`) + **6** unbounded CALM monotonicity theorems (`turn_epoch`, `attempt_seq`, `write_epoch`, `write_epoch`, `obj_gen`, `run_epoch`).
     - **36 / 36 passing random `F1–F6` specs** (`seed=20261207`, `N=300`) + **33 / 33** (`seed=20260402`, `N=120`) proved with **ZERO `sorryAx`** + **14** unbounded CALM monotonicity theorems.
     - **7 / 7 anti-vacuity negatives REJECTED by the Lean 4.36.0 kernel**: `examples/sandbox_migrate_v1_buggy.ilvm`, 5 random safety-failing specs, **AND `WILD-0005` (even when fed `--max-u64 2` hints!)** — proving the Lean 4 kernel refuses to certify unboundedly buggy specs that bounded model checking missed.
3. **Unbounded Multi-Frame Interleaving Concurrency in Lean 4 (`crates/ilvm-core/src/emit/lean.rs` + `ilvm check --concurrency k --emit-lean <dir>`)**:
   - Emits a true unbounded `k`-slot interleaving Lean 4 model (`frame_0 .. frame_{k-1}`, symmetric-closed multi-slot `IndInv`, zero `max_u64` cutoff) verified independently by the Lean 4.36.0 kernel.
   - **Pillar 6b (`23 / 23`, 100%)**:
     - `examples/async_close_race.ilvm` FIXED (`if !closed { has_conn = true }`) proved with **ZERO `sorryAx`** at BOTH **`--concurrency 2`** and **`--concurrency 3`** (`1.74s`, axioms `[propext]`).
     - `examples/async_close_race.ilvm` BUGGY (`--concurrency 2`) **REJECTED** by the Lean 4.36.0 kernel.
     - Random `F5_concurrency_por` (`k=2`): **15 / 15** safe specs proved **ZERO `sorryAx`** and **5 / 5** buggy specs **REJECTED**.
4. **Unbounded Distributed Multi-Node Cluster Proofs in Lean 4 (`crates/ilvm-core/src/emit/lean_cluster.rs` + `ilvm cluster-check --emit-lean <dir>`)**:
   - Models true unbounded distributed semantics: `N` nodes (`NodeId`), unbounded `Nat`/`String`/`opaque` state, **unbounded per-route monotonic message soup** (`sent_<target_flow> : NodeId → NodeId → Args → Prop`, zero `max_in_flight` / zero `max_dup`, soundly capturing unbounded drop, infinite duplication, arbitrary reordering, arbitrary network partitions/heals, and arbitrary crash-restarts preserving `durable` + `monotonic` fields).
   - Automatically mines factorized distributed inductive invariants (`NodeInv` frame-indexed, per-route `MsgInv_<flow>`, `SenderUnique_<flow>`, `PendingExcl_<flow>_<cp>`, peer-message `BackingInv_<k>`, plus pure `pigeonhole2`/`node2_other`/`pigeonhole3` lemmas) with **zero protocol hardcoding**.
   - **Pillar 6c (`43 / 43`, 100%)**:
     - **`examples/distributed_leader_lease.ilvm` (3-node Raft election, ALL 5 ADVERSARIAL FAULTS + infinite message soup — where bounded BFS/TLC hits `max_states=25,000` truncation!)**: PROVED **ZERO `sorryAx`** (`2.23s`) for ALL safety invariants (`INV_LEADER_HAS_TERM`, `INV_ONE_LEADER_T1`, `INV_LEADER_TERM_AGREE`) + **`unbounded_calm_monotonic_term`** (`[propext, Classical.choice, Quot.sound]`).
     - **3-node Raft + `quorum_support(2)` (ALL 5 FAULTS)**: PROVED **ZERO `sorryAx`** (`2.18s`).
     - **Buggy 3-node Raft §5.2 (`durable term;` volatile `voted_in_term` split-brain)**: **REJECTED** (`1.92s`) by the Lean 4.36.0 kernel.
     - **40 Random `F7_cluster_symmetry` specs** (`seed=20261207 + 555555`, plus 40-spec holdout `seed=20260711`): **25 / 25** safe specs PROVED **ZERO `sorryAx`** (+20 CALM theorems) and **15 / 15** safety-failing specs **REJECTED** (and `23/23` safe + `17/17` buggy on holdout `20260711`, **0 false positives**).

---

## 5. Pillar 5 — Advanced Engines Cross-Oracle (`compose`, `hyper-check`, `diff --bidirectional` vs. Official TLC 2.19)

Three new independent hand-written native TLA+ specifications (`handwritten/hw_compose.tla`, `handwritten/hw_hyper.tla`, `handwritten/hw_diff_migrate.tla`) cross-checked **15 / 15** cases against Official TLC 2.19:

| Case | Engine | ILVM Result | Independent HW-TLA+ / TLC 2.19 Result | Match |
| :--- | :--- | :--- | :--- | :---: |
| `ADV-C1` Safe client + store (`JointInv`) | `ilvm compose` | `OK` (**11 states**) | `OK` (**11 states**) | **EXACT** |
| `ADV-C2` Retry after `Ambiguous` (`--strict-ag`) | `ilvm compose` | `FAIL` (`AG_ASSUMPTION_VIOLATED`) | `INV:StrictAGInv` | **MATCH** |
| `ADV-C3` Client skips lock (`--strict-ag`) | `ilvm compose` | `FAIL` (`AG_ASSUMPTION_VIOLATED`) | `INV:StrictAGInv` | **MATCH** |
| `ADV-C4` Client commits on `Ambiguous(applied=false)` | `ilvm compose` | `FAIL` (`INV_JOINT_COMMIT_PERSISTED`) | `INV:JointInv` | **MATCH** |
| `ADV-H1` Multi-tenant Non-Interference (clean) | `ilvm hyper-check` | `OK` (**27 pairs**) | `OK` (**27 pairs**) | **EXACT** |
| `ADV-H2` Multi-tenant Non-Interference (value leak) | `ilvm hyper-check` | `FAIL` (`NON_INTERFERENCE_VIOLATION`) | `INV:HyperInv` | **MATCH** |
| `ADV-H3` Multi-tenant Non-Interference (guard leak) | `ilvm hyper-check` | `FAIL` (`NON_INTERFERENCE_VIOLATION`) | `INV:HyperInv` | **MATCH** |
| `ADV-H4` Crash / Sleep Transparency (advisory volatile) | `ilvm hyper-check` | `OK` (8 pairs) | `OK` (18 symmetric pairs) | **MATCH** |
| `ADV-H5` Crash / Sleep Transparency (decision-altering) | `ilvm hyper-check` | `FAIL` (`CRASH_TRANSPARENCY_VIOLATION`) | `INV:HyperInv` | **MATCH** |
| `ADV-H6` Reference vs Optimized Core Equivalence (clean) | `ilvm hyper-check` | `OK` (**3 pairs**) | `OK` (**3 pairs**) | **EXACT** |
| `ADV-H7` Reference vs Optimized Core Equivalence (divergent) | `ilvm hyper-check` | `FAIL` (`REFINEMENT_EQUIVALENCE_VIOLATION`) | `INV:HyperInv` | **MATCH** |
| `ADV-D1` Bidirectional `sandbox_migrate` v1 ↔ v2 OK | `ilvm diff --bidirectional` | `OK` | `OK` (72 states) | **MATCH** |
| `ADV-D2` Forward upgrade breaks v2 invariant (`fence >= 2`) | `ilvm diff --bidirectional` | `FAIL` | `INV:BidirLensInv` | **MATCH** |
| `ADV-D3` Forward OK, rollback breaks v1 invariant (`INV_S2`) | `ilvm diff --bidirectional` | `fwd=OK, bidir=FAIL` | `INV:BidirLensInv` | **MATCH** |
| `ADV-D4` Unmapped live checkpoint (`@bump`) | `ilvm diff --bidirectional` | `FAIL` | `INV:BidirLensInv` | **MATCH** |

---

## 6. Pillar 1–4 Reference Summaries

### Pillar 1 — Authoritative Repository Suite (**17 / 17 Exact Match**)
- Single-node + `k=2` + `WF` + buggy: **15 / 15** exact verdict & distinct state match (incl. `minio_ec_quorum_heal` `1,411 == 1,411`, `quorum_ec_write` `549 == 549`, `codex_agent_harness` `299 == 299`, `ray_plasma_lifecycle` `77 == 77`, `cegar_verifier` `16 == 16`).
- 3-Node Distributed Raft (`distributed_leader_lease.ilvm`): safe **`5,460 == 5,460`** (`S_3` sym: **`988`**, `5.53×`), volatile-vote split-brain **`INV:INV_ONE_LEADER_T1`** caught by both.

### Pillar 2 — Independent Hand-Written Native TLA+ Anchors (**10 / 10 Match**)
- [`handwritten/hw_sandbox_migrate.tla`](handwritten/hw_sandbox_migrate.tla), [`handwritten/hw_async_close_race.tla`](handwritten/hw_async_close_race.tla), [`handwritten/hw_raft_3node_election.tla`](handwritten/hw_raft_3node_election.tla), [`handwritten/hw_liveness_subtleties.tla`](handwritten/hw_liveness_subtleties.tla).

### Pillar 3 — Random Differential Fuzzing Coverage (`F1–F7`, **1,220 / 1,220 Exact Match**)
- `F1–F6` balanced + holdout (`20261207` 300 + `99991207` 200 + `20260402` 120): **620 / 620** exact state & verdict match (`POR` **121 / 121**).
- `F6` unconstrained wild AST (`20261208` 500): **500 / 500** exact state & verdict match (`POR` **86 / 86**).
- `F7` distributed cluster + `S_N` symmetry + cluster liveness (`20261207` 50 + `20261208` 50): **100 / 100** exact raw state & verdict match (`S_N` Sym **100 / 100**).

### Pillar 4 — 4-Language Live Execution Closure (`rustc` + `node v24` + `go 1.27` + `OpenJDK 27`)
- **40 / 40** specs (all 10 passing single-node repo specs + 30 diverse `F1–F6` specs) compiled and executed live across **ALL 4 languages** (**160 / 160** live runs: `rust=40/40`, `ts=40/40`, `go=40/40`, `java=40/40`), plus **100 / 100** earlier Rust+TS runs and **48 / 48** deterministic CEGIS `trace-check` replays.

---

## 7. Pillar 7 — Verbatim Official `tlaplus/Examples` Third-Party Benchmark Corpus (4-Way Closure)

To eliminate self-authored specification bias, all 23 upstream `.tla`/`.cfg` files (plus official `TLAPS.tla`) are vendored **byte-for-byte unmodified** from [`github.com/tlaplus/Examples`](https://github.com/tlaplus/Examples) at pinned commit `efba04f0a2b0bafea3959d7564c0a3d4019b1cea` and SHA-256 verified against [`UPSTREAM_MANIFEST.json`](third_party_tlaplus_examples/UPSTREAM_MANIFEST.json) before every run (`0` mismatches):

| Case | Upstream Author | Verbatim `.tla` in TLC 2.19 | `ilvm check` | Exact States | Official Lean 4.36.0 (`#print axioms`) | 4-Lang TCK |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| `TP-01` `TCommit` (`RM=3`) | Leslie Lamport | `OK` (`34`) | `OK` (`34`) | **`34 == 34`** | **ZERO-`sorryAx`** (`2.83s`) | **4/4 PASS** |
| `TP-02` `TwoPhase` (`RM=3`) | Leslie Lamport | `OK` (`288`) | `OK` (`288`) | **`288 == 288`** | **ZERO-`sorryAx`** (`22.28s`) | **4/4 PASS** |
| `TP-03` `Lock` (2-proc mutex) | `tlaplus/Examples` | `OK` (`12`) | `OK` (`12`) | **`12 == 12`** | **ZERO-`sorryAx`** (`1.83s`) | **4/4 PASS** |
| `TP-04` `Peterson` (2-proc mutex) | `tlaplus/Examples` | `OK` (`42`) | `OK` (`42`) | **`42 == 42`** | **ZERO-`sorryAx`** (`2.94s`) | **4/4 PASS** |
| `TP-05` `CigaretteSmokers` (`N=3`) | Suhas Patil | `OK` (`6`) | `OK` (`6`) | **`6 == 6`** | **ZERO-`sorryAx`** (`1.76s`) | **4/4 PASS** |
| `TP-06` `DieHard` (`TypeOK`) | Leslie Lamport | `OK` (`16`) | `OK` (`16`) | **`16 == 16`** | **ZERO-`sorryAx`** (`1.91s`) | **4/4 PASS** |
| `TP-07` `EWD840` (`N=3`, Ring TD) | Edsger Dijkstra | `OK` (`110`) | `OK` (`110`) | **`110 == 110`** | **ZERO-`sorryAx`** (`8.54s`, `[propext]`) | **4/4 PASS** |
| `TP-08` `DieHard` (`NotSolved` CEX) | Leslie Lamport | `INV:NotSolved` (`14`) | `INV:INV_NOT_SOLVED` (`13`) | CEX Match | **REJECTED** (`2.36s`) | — |
| `TP-09` `MissionariesAndCannibals` | Leslie Lamport | `INV:Solution` (`61`) | `INV:INV_SOLUTION` (`14`) | CEX Match | **REJECTED** (`3.60s`) | — |
| `TP-10` `TwoPhase` mutant (no `tmPrepared`) | Lamport (mutant) | — | `INV:INV_TC_CONSISTENT` | Mutant Caught | **REJECTED** (`6.01s`) | — |
| `TP-11` `Peterson` mutant (no `turn`) | `tlaplus` (mutant) | — | `INV:INV_PETERSON` | Mutant Caught | **REJECTED** (`2.72s`) | — |
| `TP-12` `EWD840` mutant (no black stain) | Dijkstra (mutant) | — | `INV:INV_TERMINATION_DETECTION` | Mutant Caught | **REJECTED** (`3.83s`) | — |

---

## 8. Pillar 8 — Formal-Verification Theoretical Ceilings (`crates/ilvm-core/src/emit/lean_{cluster_param,liveness,refinement}.rs`)

All three theoretical ceiling emitters are strictly pure (`crates/ilvm-core`, `#![forbid(unsafe_code)]`, zero I/O, zero external deps), emit zero-Mathlib / zero-`Lean.ofReduceBool` standalone Lean 4 files, and are gated in both `cargo test --workspace` and public GitHub Actions CI (`18 / 18` in `18.9s`):

1. **Pillar 8a · Parameterized `∀ N : Nat` Distributed Cluster & Multi-Term Raft Majority-Quorum (`ilvm cluster-check --emit-lean-param <dir>`)**:
   - Symbolic `Fin N` cluster parameterization (`NodeState N`, `ClusterState N`, unbounded per-route message soup, ALL 5 adversarial faults) with automatic unrestricted `∀ (N : Nat)` proofs for `AllNodes` / `LocalInv` / `QuorumSupport` / `Agreement` / `CALM` and tight `N ≤ 2` / `N ≤ 3` pigeonhole bounds for 1-peer-vote `AtMostOne`.
   - For majority-quorum election specs (e.g., `examples/distributed_leader_lease.ilvm`), emits a constructive zero-Mathlib `countFin` + `quorum_intersection` proof establishing **`∀ (N : Nat) (term : Nat)` Raft Election Safety, Quorum Support, and Term Monotonicity** under ALL 5 adversarial faults using **ONLY `[propext, Quot.sound]`** (`3.75s`).
   - **Anti-Vacuity (`3 / 3` REJECTED)**: Volatile `voted_in_term` Raft §5.2 (`param` + `param_quorum`) and weak even-$N$ quorum (`2 * votes >= N`) are all REJECTED by Lean 4.36.0.
2. **Pillar 8b · Unbounded Infinite-Trace Fair Temporal Liveness (`ilvm check --emit-lean-liveness <dir>`)**:
   - Proves true infinite-trace (`τ : Nat → Machine`) Lamport `WF` / `SF` leads-to (`P ~> Q`) properties via zero-Mathlib meta-theorems (`unfair1_progress`, `wf1_progress`, `sf1_progress`, `rank_leads_to`), supporting BOTH stratified `WF1`/`SF1` synthesis over unbounded `IndInv` buckets (e.g., `examples/liveness_retry_ok.ilvm` & unbounded growing `retries : Nat` retry loop) AND automatic **unbounded `Nat` countdown ranking** (`rank m = m.state.<field> + 1` for arbitrary starting `n : Nat` under `WF`).
   - **Anti-Vacuity (`2 / 2` REJECTED)**: `examples/liveness_livelock_buggy.ilvm` and `liveness_retry_ok.ilvm` under insufficient `--fairness weak` are REJECTED by Lean 4.36.0.
3. **Pillar 8c · CompCert-Style `BitVec 64` Codegen Refinement & Strong Bisimulation (`ilvm check --emit-lean-refinement <dir>`)**:
   - Models the compiled `BitVec 64` bitmask representation (`BitmaskSet_<Enum>`, mirroring `emit/rust.rs`'s `struct <Enum>Set(u64)`) with pure zero-import `BitVec.getLsbD` commutation lemmas, plus the total deterministic fail-closed runtime `execStep` / `runExec`.
   - Proves all 4 refinement & strong-bisimulation theorems (**`init_refines`, `execStep_sound`, `execStep_complete`, `compiled_exec_safety`** transferring `SafetyInv` to every arbitrary `inputs : List ExecInput`) on `sandbox_migrate_v1`, `quorum_ec_write`, `codex_agent_harness`, and `frontend_checkout_flow` (`16 / 16` theorems ZERO-`sorryAx`).
   - **Anti-Vacuity (`3 / 3` REJECTED)**: Deliberate compiler bugs (`WrongBitmaskRemove` `|||` instead of `&&& ~~~`, dropped precondition guard in `execStep`, dropped transition arm breaking completeness) are all REJECTED by Lean 4.36.0.

---

## 9. Pillar 9 — Minimal-TCB Pareto Frontier (`9a` Real-Source 4-Lang TV + `9b` Certified CPS Lowering + `9c` 6-Kernel Attestation)

Pillar 9 systematically eliminates ILVM's three largest remaining internal/kernel TCB components (`37 / 37` verified live in `73.3s`, zero `sorryAx`, 100% gated in `cargo test --workspace` and public GitHub Actions CI):

1. **Pillar 9a · Real-Source 4-Language Translation Validation (`ilvm tv-check`, `crates/ilvm-scan/src/tv_extract/`, `crates/ilvm-core/src/emit/lean_tv.rs`) — `emit/{rust,typescript,go,java}.rs` OUT of TCB**:
   - Independently parses the **actual emitted `.rs`, `.ts`, `.go`, `.java` source files** using real language frontends (`syn` for Rust, `oxc_parser` for TypeScript, `tree-sitter-go` for Go, `tree-sitter-java` for Java) with zero peeking at `IrModule` transition bodies.
   - Lifts real target bitmask sets (`BitVec 64`), `initial()`, `checkInvariants()`, `step_into`/`tryStep`/`Step`/`step`, and `InMemoryPort::execute` into Official Lean 4 and proves all 5 theorems (**`tv_init_refines`, `tv_invariants_exact`, `tv_execStep_sound`, `tv_execStep_complete`, `tv_compiled_exec_safety`**) across **16 / 16** real generated targets (`sandbox_migrate_v1`, `quorum_ec_write`, `codex_agent_harness`, `frontend_checkout_flow` × Rust/TS/Go/Java = **80 theorems ZERO-`sorryAx`**).
   - **Real Bug Caught**: On its very first run against `quorum_ec_write.ts`, Pillar 9a refused to prove `tv_execStep_complete` and uncovered **Bug D14** — `emit/typescript.rs` was missing both the branch bounds check and duplicate-branch bitmask rejection in `ResumeBranch`!
   - **Anti-Vacuity (`6 / 6` REJECTED)**: Mutating real target source across all 4 languages (Rust `NodeIdSet::remove`, Rust flow guard, Rust `InMemoryPort::execute`, TypeScript quorum duplicate-branch guard, Go phase transition, Java quorum threshold) is rejected by Official Lean 4.36.0.
2. **Pillar 9b · Event-Labeled Certified CPS Lowering (`ilvm check --emit-lean-lowering`, `crates/ilvm-core/src/emit/lean_lowering.rs`) — `lower.rs` OUT of TCB**:
   - Directly defines event-labeled small-step surface-AST semantics (`AstKont`, `AstConfig`, `LowerEvent`, `AstStep`) from raw un-lowered `ast::Module` (BEFORE `lower.rs`) and proves an **event-labeled strong bisimulation** (`lowering_init_sim`, `lowering_forward_sim` using **zero axioms**, `lowering_backward_sim`, `ast_unbounded_safety`) against the lowered IR (`IrStepLbl` → `Step`) across **5 / 5** flagship specs (**20 theorems ZERO-`sorryAx`**).
   - **Anti-Vacuity (`3 / 3` REJECTED)**: Injecting lowering compiler bugs (dropping tail continuation after `@bump`, swapping `Rejected` and `Ambiguous` handlers, dropping flow precondition guard) is rejected by Official Lean 4.36.0.
3. **Pillar 9c · 6-Kernel Independent Paranoid Proof Attestation (`ilvm attest-lean --paranoid`, `crates/ilvm-cli/src/pillar9_cli.rs`) — Lean 4 C++ Kernel & Elaborator OUT of TCB**:
   - Compiles emitted `.lean` proofs to `.olean`, exports the minimal transitive proof cone via `leanexport <mod> -- <theorems...>`, and independently re-checks the exported NDJSON proof certificate via `lake check --from-export=... --paranoid` across **6 independent proof kernels**: `Lean paranoid`, **`lean4lean`** (Mario Carneiro's formally verified Lean-in-Lean kernel), **`nanoda`** (independent Rust external kernel), **`con-leche`** (`--verified`), **`con-ron`** (`--verified`), and `Lean default`, strictly enforcing allowed axioms `⊆ {propext, Classical.choice, Quot.sound}`.
   - Verified **5 / 5** proof families × **6 kernels** (`30` kernel checks): Single-Frame Safety (`9.17s`), `∀ N` Majority-Quorum Raft Election Safety (`7.09s`), Unbounded `WF`/`SF` Liveness (`6.30s`), Pillar 9a Real-Source Rust TV (`14.54s`), and Pillar 9b Certified CPS Lowering (`9.35s`).
   - **Anti-Vacuity (`2 / 2` REJECTED)**: Tampered `sorry` proof (`sorryAx`) and forged custom `axiom` proof (`BadAx.forged_backdoor`) are both rejected non-zero by `ilvm attest-lean --paranoid`.

---

## 10. Public Auditable CI Pipeline (`.github/workflows/formal-trust-gate.yml`)

Every push, pull request, manual dispatch, and weekly schedule (`Monday 04:00 UTC`) runs 5 independent jobs on clean GitHub-hosted `ubuntu-latest` runners:
1. **`workspace-gates`**: builds `target/release/ilvm`, runs `cargo test --workspace` (incl. `INV-ILVM-24` zero drift + Pillar 9 structural tests), `ilvm ledger-check`, `ilvm fsm-scan --purity-check`, and SHA-256 hashes the exact release binary shared across all downstream jobs.
2. **`tlc-cross-oracle`**: downloads official TLA+ v1.7.4 `tla2tools.jar`, enforces SHA-256 `936a262061c91469...`, and executes Pillars 1, 2, 3a, 3b, 5, 7 + 200-spec blind holdout (`seed=99991207`).
3. **`four-language-execution`**: installs native `rustc`, `node 24`, `go`, and `JDK 21`, executing Pillar 4 (`160/160` live runs + CEGIS `trace-check`) and Pillar 7 (`28/28` live runs on third-party official protocols).
4. **`lean4-unbounded-proofs`**: installs official `leanprover/lean4:v4.36.0` via `elan`, verifying ALL Pillar 6 (`6a/6b/6c`) + Pillar 7 + Pillar 8 (`8a/8b/8c`) + **Pillar 9 (`9a` 4-Lang Real-Source TV + `9b` Certified CPS Lowering + `9c` 6-Kernel Paranoid Attestation)** proofs with ZERO `sorryAx` and 100% anti-vacuity rejection.
5. **`audit-bundle-and-summary`**: runs [`render_ci_summary.py`](render_ci_summary.py) to compute `SHA256SUMS.txt` over all artifacts + `UPSTREAM_MANIFEST.json`, appends the machine-generated 9-pillar scorecard to `$GITHUB_STEP_SUMMARY`, and archives a 90-day auditable artifact bundle.

---

## 11. Honest Remaining Minimal TCB Boundary

After Pillar 9 (`9a + 9b + 9c`), ILVM's **entire** `lower.rs`, all **4 code generators** (`emit/rust.rs`, `emit/typescript.rs`, `emit/go.rs`, `emit/java.rs`), the **BFS/Tarjan model checker**, and even **Lean 4's C++ elaborator & kernel** are ALL out of the Trusted Computing Base. What remains in the irreducible minimal TCB is strictly:
1. **Surface `.ilvm` Lexer/Parser (`parser.rs`)** + **Target AST Extractors (`ilvm-scan::tv_extract`)** (small, auditable syntax-to-semantics lifts — analogous to CakeML's parser / CompCert's Clight front-end).
2. **Host Compilers / Runtimes (`rustc`/LLVM, Node/V8, `go`, JVM)** and **Hardware** (Pillar 4 + Pillar 7 empirically cross-check `188 / 188` live compiled executions across all 4 runtimes; mechanizing `rustc`/V8/Go/JVM themselves is outside scope).
3. **Kernel Consensus Agreement**: an inconsistency would require a simultaneous soundness bug in **all 6 independent proof checkers** (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`) written across Lean, Rust, and C++.
4. **Arbitrary Non-Linear Liveness Ranking Functions & Bounded BFS Discipline**: arbitrary user-authored non-linear multi-counter termination proofs may require custom ranking hints (with Tarjan SCC cross-checked 100% against Official TLC 2.19), and any bounded `ilvm check` run with `truncated == true` or `u64_bound_clipped == true` must be discharged unboundedly via `--emit-lean*`.
