# ILVM Paper Blueprint — Target Venue: CAV 2027 (Primary) / OOPSLA 2027 R2 (Fallback)

> **Frozen Release Anchor**: `ILVM v1.0.0` (single-commit rollup: [`benchmarks/oss_eval/results/ablation/v1.0.0-rollup.json`](../../benchmarks/oss_eval/results/ablation/v1.0.0-rollup.json)).
> **Primary Target**: **CAV 2027** (Regular Paper, 16 pages LNCS excluding references, submission deadline **`2027-01-20`**; unlocks arXiv preprint in Jan 2027 so downstream `Mabox-Storage` / `Mabox` systems papers can cite `ILVM` cleanly).
> **Fallback / Expanded Track**: **OOPSLA 2027 R2** (`2027-04-07`, 25 pages PACMPL — expands §5 code-first extraction/LSP/plugins and §6.4 5-language OSS case studies by +6 pages without altering the core calculus or theorems).

---

## 1. Core Thesis & Narrative Scope Boundary

### Working Title
> **ILVM: Minimal-TCB Intent-Level Verification from Zero-Intrusion Code Extraction to Six-Kernel Certified Proofs and Zero-Allocation Code Generation**

### Single Unifying Thesis
Existing formal verification tools split along a sharp chasm: *spec-first verifiers* (TLA+/TLC, Quint/Apalache, Coq/Lean) require rewriting production logic in an external modeling language and rarely certify the executable code shipped in production, whereas *code-first static analyzers* (CodeQL, Semgrep, Stateright) either sacrifice semantic soundness or force intrusive production-type rewrites (`Clone + Hash + Eq`).

**ILVM** bridges this chasm through two pure, zero-I/O intermediate kernels:
1. **`FlowIR` (Tier 3 — Spec-to-Proof-to-Code)**: A 6-primitive control-plane language compiled via CPS `@checkpoint` lowering with mandatory fail-closed `Ambiguous` fault semantics, feeding native Rust BFS, Z3 SMT `k-induction`, zero-allocation 5-language codegen, and **zero-`sorryAx` Lean 4 proof certificates independently re-checked by 6 proof kernels** — removing the CPS lowerer (`lower.rs`), all 4 certified emitters (`emit/{rust,typescript,go,java}.rs`), and the Lean C++ kernel itself from the Trusted Computing Base (TCB).
2. **`transition_kernel` (Tiers 1–2.8 — Zero-Intrusion Code-to-Model)**: A frozen, language-agnostic, alpha-invariant pure kernel (`INV-ILVM-50`) proved sound against an explicit 1,000-FSM BFS reference oracle and Lean 4 kernel-extension soundness axioms (`INV-ILVM-47`), driving multi-file AST+CFG analysis, `.ilvm` extraction, tamper-resistant `--base` PR contract diffs, and concrete multi-language CEGAR across existing Rust, TypeScript/JS, Python, Go, and Java repositories with zero code rewrite.

### Explicit Scope Boundary (What Stays OUT of This Paper)
To keep the 16-page CAV narrative laser-focused and avoid "kitchen-sink" criticism:
- **Exclude from main text** (cite as brief 1-paragraph extension or defer to a companion systems/DB paper): Middleware empirical assumption grounding (`ilvm trace consistency` / Jepsen-Elle DSG / Porcupine etcd logs, `issue-10-third-party.json`) and browser-specific Playwright frontend heuristics (`issue-14.json`).
- **Isolate cleanly**: Separate **blind third-party benchmarks** (`tlaplus/Examples`, 54-PR + 48-PR OSS splits, NIST Juliet Java, ASPLOS Go, CodeQL 2.27.6 head-to-head, 4-way TLC/Stateright/Quint baseline, 13 upstream OSS zero-days) from our **Production Case Study / Dogfooding** section (`mabox` + `mabox-lab`, `issue-11.json`).

---

## 2. 16-Page LNCS Section Budget (CAV 2027)

| Section | Pages | Core Purpose & Key Content |
| :--- | :-: | :--- |
| **§1. Introduction** | **1.5** | The Spec-First vs. Code-First verification chasm; 3 real failure modes (missing `Ambiguous` fencing, silent compiler-emitter bug `D14`, and real-world async/teardown state tears across 5 languages); concise 4-bullet contribution list with headline verified numbers. |
| **§2. Overview & Motivating Example** | **1.5** | End-to-end walkthrough on `sandbox_migrate_v1.ilvm` (6 primitives, `@checkpoint` CPS lowering, 5-outcome `Ambiguous` fault fork) + architectural diagram (**Figure 1**) showing the 4-layer DAG (`kernel` → `scan_plugins` → `scan` → `shell`) and exact TCB boundary (**Figure 2**). |
| **§3. Core Calculus & Formal Semantics** | **2.25** | Syntax of Core `.ilvm` and lowered `FlowIR`; small-step operational semantics $\langle \sigma, \kappa \rangle \xrightarrow{e} \langle \sigma', \kappa' \rangle$ with explicit CPS continuation frames and 5-outcome effect handler semantics (`Ok`, `Rejected`, `StaleRead`, `Ambiguous(false\|true)`, `Cancel`); CALM monotonicity & `guarded_by(mu)` lock-set invariant; Fail-Closed static typing judgment ($\Gamma \vdash f : \text{ok}$). |
| **§4. Minimal-TCB Proof-Producing Engine** | **2.5** | Native `CompactStateTable` BFS + $S_N$ symmetry + Emerson-Lei `WF`/`SF` liveness + Z3 SMT `k-induction`; **Pillar 9 Minimal-TCB pipeline**: (a) Event-labeled Certified CPS Lowering (`lower.rs` out of TCB), (b) Real-Source 4-Language Translation Validation (`emit/*.rs` out of TCB via independent parsers `syn`/`oxc_parser`/`tree-sitter`, catching real TS bug `D14`), (c) 6-Kernel Paranoid Proof Attestation (`lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean paranoid/default`) on `bwrap`-sandboxed `.ndjson` proof cones; `∀N` parameterized Raft & infinite-trace `WF1`/`SF1` liveness certificates. |
| **§5. Zero-Intrusion Extraction, Frozen `transition_kernel` & CEGAR** | **2.25** | Language-agnostic `transition_kernel` (`INV-ILVM-50`) + formal `ValidKernelExtension` axioms (conservative, no-weakening, non-vacuous, $\alpha$-invariant — proving single-field append-only exemptions unsound in Lean 4, `INV-ILVM-47`); declarative zero-code `--lib-model` plugins (`INV-ILVM-48`); differential `--base` PR contract-entailment gate ($\Phi_{\text{head}} \models \Phi_{\text{base}}$); concrete predicate-lifting CEGAR (`--verify-repro`) & zero-PII shadow `trace diff` equivalence-class quotienting. |
| **§6. Evaluation (RQ1–RQ5)** | **4.5** | **RQ1 (Soundness & TCB, 1.0p)**: 9-Pillar Minimal-TCB matrix (`1,262/1,262` TLC 2.19, `133/133` Lean 4 zero-`sorryAx` + `53/53` negatives rejected, `185/185` randomized fuzzer + `D1–D27` discrepancy ledger). **RQ2 (Performance vs. Model Checkers, 1.0p)**: 4-way quantitative baseline (`ILVM vs TLC 2.19 vs Stateright 0.31 vs Quint 0.35`) across 9 protocols (`8,832`-state `TwoPhase5RM`, latency, RSS, LOC, Z3 unbounded). **RQ3 (Code-First Precision/Recall & Baselines, 1.0p)**: 3-split 54-PR + 48-PR Go/Java + 30/70 blind NIST Juliet Java (`94.7%` Rec / `100%` Spec) & ASPLOS Go + CodeQL 2.27.6 head-to-head (`413×` faster) + CEGAR & guided-replay ablations. **RQ4 (Real-World 0-Day Discovery, 0.75p)**: 13 upstream 0-days across all 5 languages (3 merged, strict 4-tier attribution, `2.48` alerts/100 files across `7,018` files). **RQ5 (Production Downstream Case Study, 0.75p)**: `mabox` + `mabox-lab` (`10/10` FVDD specs, `1.19 ns/step` zero-alloc, `9.21×` scoped PR seam gate with `0 FP`, `150×` shadow quotienting at `435k ev/s`, `0` PII leaks). |
| **§7. Related Work** | **1.0** | Spec-first model checkers (TLA+/TLC, Quint/Apalache, Ivy, Veil, Stateright); Proof-producing compilers & TV (CompCert, CakeML, Alive2, Vellvm); Static & hybrid bug finders (CodeQL, Infer, Semgrep, Loom, Turmoil). |
| **§8. Threats to Validity & Conclusion** | **0.5** | Honest TCB boundary (parsers + Lean statement-extraction glue), single-module static extraction boundaries, and artifact availability (`v1.0.0` single-commit bundle). |
| **Total (excl. References)** | **16.0** | Matches CAV 2027 LNCS 16-page limit cleanly. |

---

## 3. Formalization Blueprint (Core Calculus & Theorem → Lean 4 Map)

### 3.1 Core Operational Semantics to Formalize in §3 (~1.25 pages)
- **Abstract State & Frames**: $\sigma \in \Sigma = \text{Var} \to \text{Val}$ (finite enums, `u64`, `bool`, bitmask `set<E>`, bounded `map<K,V>`, tainted `secret<T>`, `opaque`, `lease`), frame $\kappa \in \text{Idle} \cup \{ \text{At}(\ell, \rho) \}$ capturing live local environment $\rho$ at persistent checkpoint $\ell$.
- **5-Outcome Fail-Closed Fork at `@l perform eff(v) on { ... }`**:
  - `(E-Ok)`: applies remote `apply` block $\delta_{\text{eff}}(\sigma, v)$ and resumes continuation.
  - `(E-Rejected)`: leaves remote state untouched and jumps to `Rejected` arm.
  - `(E-Stale)` (readonly `stale` effects only): returns stale value without mutating state.
  - `(E-Ambig-Unapplied)` & `(E-Ambig-Applied)` (mutating effects): **nondeterministically forks BOTH** unapplied and remotely-applied states into the mandatory `Ambiguous` arm (static typing rule `T-Perform-Mut` rejects any mutating effect lacking an `Ambiguous` handler with `E_MISSING_AMBIGUOUS_ARM`).
  - `(E-Cancel)`: triggers `Cancel` arm / `on <sig> while @l` interrupt handler.
- **Frozen `transition_kernel` Semantics (§5)**: Abstract machine $M = (F, E, s_0, \to_{\text{ok}}, \to_{\text{err}}, \mathcal{T})$ over field set $F$, defining `CoreViolates(M)` via reachability of torn/leaked states outside happy-path reachable projections.

### 3.2 Main Theorems Mapped 1-to-1 to Verified Lean 4 Theorems (Zero `sorryAx`)

| Paper Theorem | Informal Statement | Exact Verbatim Lean 4 Theorem Name(s) | Source File / Emitter | Attested By |
| :--- | :--- | :--- | :--- | :--- |
| **Theorem 1 (Unbounded Safety & CALM Monotonicity)** | For every single-frame, multi-frame (`--concurrency k`), or fixed-$N$ distributed cluster spec whose inductive invariant closes, every reachable state satisfies all declared invariants and monotonic fields never decrease. | `unbounded_safety`, `step_preserves_ind`, `unbounded_calm_monotonic_<f>`, `unbounded_param_cluster_safety` | `crates/ilvm-core/src/emit/lean.rs`, `lean_cluster.rs` | Lean 4.36.0 + 6 Kernels (`90/90` Pillar 6 + `7/7` Pillar 7) |
| **Theorem 2 ($\forall N, \forall t$ Parameterized Raft Election Safety)** | For *all* cluster sizes $N \in \mathbb{N}$ and *all* terms $t \in \mathbb{N}$ under all 5 adversarial network faults (drop, dup, reorder, partition, crash-restart), at most one leader is elected per term (pure constructive axioms `[propext, Quot.sound]`). | `quorum_intersection`, `unbounded_param_raft_election_safety`, `unbounded_param_raft_quorum_support`, `unbounded_param_calm_monotonic_term` | `crates/ilvm-core/src/emit/lean_cluster_param.rs` | Lean 4.36.0 + 6 Kernels (Pillar 8a, 3/3 negs rejected) |
| **Theorem 3 (Unbounded Infinite-Trace Fair Liveness)** | On every infinite trace $\tau : \mathbb{N} \to \text{Machine}$ satisfying weak (`WF`) or strong (`SF`) fairness, declared leads-to properties $P \leadsto Q$ hold via well-founded ranking functions. | `wf1_progress`, `sf1_progress`, `rank_leads_to`, `unbounded_liveness_<id>` | `crates/ilvm-core/src/emit/lean_liveness.rs` | Lean 4.36.0 + 6 Kernels (Pillar 8b, 2/2 negs rejected) |
| **Theorem 4 (Event-Labeled Certified CPS Lowering — `lower.rs` out of TCB)** | Direct surface-AST small-step semantics (`AstStep`) and lowered `FlowIR` transitions (`IrStepLbl`) are strongly bisimilar preserving observable events, transferring unbounded `FlowIR` safety directly back to surface `.ilvm` syntax (forward sim uses **zero axioms**). | `lowering_init_sim`, `lowering_forward_sim`, `lowering_backward_sim`, `ast_unbounded_safety` | `crates/ilvm-core/src/emit/lean_lowering.rs` | Lean 4.36.0 + 6 Kernels (Pillar 9b, 5/5 safe + 3/3 faults rejected) |
| **Theorem 5 (Real-Source 4-Language Translation Validation — `emit/*.rs` out of TCB)** | For actual emitted Rust/TS/Go/Java source files independently parsed via `syn`/`oxc_parser`/`tree-sitter`, concrete `BitVec 64` execution refines and strongly bisimulates the verified `FlowIR` machine across all finite input traces `List TvInput`. | `tv_init_refines`, `tv_execStep_sound`, `tv_execStep_complete`, `tv_compiled_exec_safety` *(and Pillar 8c `execStep_sound`/`compiled_exec_safety`)* | `crates/ilvm-core/src/emit/lean_tv.rs`, `lean_refinement.rs` | 4 Independent Parsers + Lean 4.36.0 + 6 Kernels (Pillar 9a: `16/16` + `6/6` mutations rejected; caught real TS bug `D14`) |
| **Theorem 6 (Kernel Parametric $\alpha$-Invariance & Extension Soundness)** | The frozen `transition_kernel` is invariant under arbitrary field-name bijections $\pi : F \cong F'$ (including LCF definitional elaboration); CALM `monotonic` satisfies `ValidKernelExtension` (`conservative`, `no_weakening`, `non_vacuous`, `alpha_invariant`), whereas single-field append-only exemptions provably violate `no_weakening`. | `core_alpha_invariant`, `lcf_elaboration_alpha_invariant`, `monotonic_extension_is_valid`, `append_only_exemption_violates_no_weakening`, `exact_kernel_radar_is_sound`, `append_only_radar_is_unsound` | `spec/proofs/kernel_extension_soundness.lean` | All **6 Independent Proof Kernels** (`INV-ILVM-47`, zero `sorryAx`) |

---

## 4. Exact Table & Figure → JSON Source Manifest (Zero Unverified Numbers)

Every table and figure in the paper is populated programmatically from committed JSON artifacts under `benchmarks/`:

| Artifact ID | Paper Placement | Description | Canonical Committed Source File(s) | Reproduction Command |
| :--- | :--- | :--- | :--- | :--- |
| **Figure 1** | §2 | End-to-End ILVM Architecture & 4-Layer Self-Hosted DAG (`kernel`/`scan_plugins`/`scan`/`shell`) | `spec/ledger.ilvm` (lines 481–506) | `ilvm check spec/ledger.ilvm --root .` |
| **Figure 2** | §4 | Minimal-TCB Boundary Diagram (What is IN vs. OUT of TCB across Pillars 9a/9b/9c) | `benchmarks/tlc_oracle/results/minimal_tcb_frontier_report.json` | `python3 benchmarks/tlc_oracle/run_cross_oracle.py --run-minimal-tcb ...` |
| **Table 1** | §6.1 (RQ1) | 9-Pillar Minimal-TCB Trust Matrix (`1,262/1,262` TLC 2.19, `133/133` Lean 4 + `53/53` negs, 6 kernels, `185/185` fuzzer) | `benchmarks/tlc_oracle/results/{tlc_cross_oracle_report,tlc_wild500_report,lean4_unbounded_v4_report,third_party_tlaplus_examples_report,lean4_theoretical_ceilings_report,minimal_tcb_frontier_report}.json` + `benchmarks/oss_eval/results/ablation/issue-2.json` | `benchmarks/tlc_oracle/TLC_CROSS_ORACLE_REPORT.md` §1 |
| **Table 2** | §6.1 (RQ1) | Selected Discrepancy Ledger (`D1–D27`, highlighting `D1`, `D14`, `WILD-0005`, `D27`) | `benchmarks/tlc_oracle/TLC_CROSS_ORACLE_REPORT.md` + `benchmarks/oss_eval/results/ablation/issue-2.json` | Permanent Rust regression tests in `cargo test --workspace` |
| **Table 3** | §6.2 (RQ2) | **4-Way Quantitative Model-Checking Comparison** (`ILVM v1.0.0` vs. `TLC 2.19` vs. `Stateright 0.31.0` [warm & edit+run] vs. `Quint 0.35.0` across 9 protocols incl. `8,832`-state `TwoPhase5RM`: states, ms, RSS MB, LOC, Z3 `k-induction`) | `benchmarks/baseline_comparison/results/baseline_comparison.json` | `python3 benchmarks/baseline_comparison/run_comparison.py --runs 5` |
| **Figure 3** | §6.2 (RQ2) | Log-Scale Latency & Peak RSS Bar Chart across `ILVM` / `Stateright (warm vs edit+run)` / `TLC 2.19` / `Quint 0.35` | `benchmarks/baseline_comparison/results/baseline_comparison.json` | Derived directly from Table 3 JSON |
| **Table 4** | §6.3 (RQ3) | Multi-Language Blind Benchmark & Controlled Ablation Matrix (54-PR `dev`/`val1`/`holdout2_blind`, 48-PR Go/Java, 30/70 blind NIST Juliet Java & ASPLOS Go, CEGAR `#6`, Replay `#7`, Diff-Oracle `#24`, `guarded_by` `#25`, `transition_kernel` zero-drift) | `benchmarks/oss_eval/results/ablation/{v1.0.0-rollup,issue-5,issue-6,issue-7,issue-8,issue-24,issue-25,cf-fp-refinement,lib-model-plugins,transition-kernel-refactor}.json` | `python3 benchmarks/oss_eval/rollup_v1.py` |
| **Table 5** | §6.3 (RQ3) | Head-to-Head Static Analyzer Baseline (`ILVM` vs. `CodeQL 2.27.6` vs. `Semgrep` vs. `Clippy`: `413×` speedup, precision/recall) | `benchmarks/oss_eval/CODEQL_AND_FSM_CHECK_BENCHMARK.md` + `benchmarks/oss_eval/BASELINE_COMPARISON.md` | `python3 benchmarks/oss_eval/baselines.py` |
| **Table 6** | §6.4 (RQ4) | Real-World 5-Language Zero-Day Discovery Ledger (`13` upstream reports across TS/JS/Rust/Go/Py/Java, `3` merged, `7,018` files / `174` high-signal alerts = `2.48` alerts/100 files, strict 4-tier attribution) | `docs/research-notes/real-world-oss-bug-discovery.md` | Real-runtime reproducers & upstream issue/PR URLs |
| **Table 7** | §6.5 (RQ5) | Production Downstream Case Study (`mabox` 9 specs + 15 contiguous commits + `mabox-lab`: `3/10 → 10/10` FVDD specs, `1.19 ns/step` zero-alloc, `7,190 → 781 ms` `9.21×` scoped seam gate with `0 FP`, `150×` shadow `trace diff` quotienting at `435k ev/s`, `0` PII leaks) | `benchmarks/oss_eval/results/ablation/issue-11.json` | Reproducible via `issue11_dogfood_regressions_suite.rs` + `mabox` pinned window `6c70b590..3e634b09` |
| **Figure 4** | §6.5 (RQ5) | Per-Commit PR Seam Gate Latency (`Before` vs `After` across 15 contiguous `mabox` commits) | `benchmarks/oss_eval/results/ablation/issue-11.json` (`per_commit_rows`) | Derived directly from `issue-11.json` |

---

## 5. 5-Week Execution Calendar to CAV 2027 (`2027-01-20`)

1. **Week 1 (Dec 12–18)**: Draft §3 (Core Calculus, 5-outcome CPS operational semantics, Fail-Closed typing) & §4 (Minimal-TCB pipeline + Theorems 1–5) directly in LaTeX (`llncs` template), double-checking every symbol against `crates/ilvm-core/src/emit/lean*.rs`.
2. **Week 2 (Dec 19–25)**: Draft §5 (`transition_kernel`, Theorem 6 from `kernel_extension_soundness.lean`, declarative `--lib-model`, `--base` entailment, CEGAR & shadow quotienting) and §2 (Overview + Figures 1–2 in TikZ/SVG).
3. **Week 3 (Dec 26–Jan 1)**: Auto-generate LaTeX tables T1–T7 and matplotlib/PGFPlots Figures 3–4 straight from committed JSON artifacts (`v1.0.0-rollup.json`, `baseline_comparison.json`, `issue-11.json`, `tlc_oracle/results/*.json`), and write §6 (Evaluation RQ1–RQ5).
4. **Week 4 (Jan 2–10)**: Write §1 (Intro), §7 (Related Work, verifying every BibTeX entry via DBLP), §8 (Threats/Conclusion); run strict double-blind anonymization sweep (`mabox` anonymized as "System-M" if double-blind requires, strip author/repo URLs, verify exact 16-page LNCS fit).
5. **Week 5 (Jan 11–20)**: Package Docker/Zenodo Artifact Evaluation bundle pinned to `v1.0.0` (one-command `rollup_v1.py` + `run_comparison.py` + `verify_proof_bundle.sh`), test end-to-end on clean container, final proofread & submit to **CAV 2027 (`2027-01-20`)**.
