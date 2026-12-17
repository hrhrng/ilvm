# ILVM — Intent-Level Virtual Machine

[![9-Pillar Minimal-TCB Formal Trust Gate](https://github.com/hrhrng/ilvm/actions/workflows/formal-trust-gate.yml/badge.svg)](https://github.com/hrhrng/ilvm/actions/workflows/formal-trust-gate.yml)
[![Cross-Platform CI](https://github.com/hrhrng/ilvm/actions/workflows/ci.yml/badge.svg)](https://github.com/hrhrng/ilvm/actions/workflows/ci.yml)
![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)
![Rust: forbid(unsafe_code)](https://img.shields.io/badge/rust-forbid%28unsafe__code%29-orange.svg)

> **Zero-TLA+, zero-JVM formal state-machine verification & verifiable intent compilation — from zero-intrusion code linting and concrete CEGAR replay to unbounded zero-`sorryAx` Lean 4 proofs.**  
> Drop a single native Rust binary into an existing **Rust, TypeScript/JS, Python, Go, or Java** repository today with zero rewrite (`ilvm check`, `ilvm diff --base --format seam`, `ilvm diff --mode bisim`, `ilvm trace diff`, `fsm-check --concurrency 2 --verify-repro --emit-replay`), then progressively adopt `.ilvm` specs for critical P0 cores — with multi-frame & distributed `S_N`-symmetric BFS, Emerson-Lei `WF`/`SF` liveness, fail-closed Rust/TS/Go/Java codegen, and standalone **Official Lean 4.36.0** unbounded proofs (`∀N` Raft, infinite-trace liveness, CompCert-style `BitVec 64` refinement).

---

## Independent Verification & 9-Pillar Minimal-TCB Formal Trust Gate

Every push, PR, and weekly schedule runs a public 6-job GitHub Actions gate ([`.github/workflows/formal-trust-gate.yml`](.github/workflows/formal-trust-gate.yml)) pinning Official TLA+ v1.7.4 (`TLC 2.19`, SHA-256 verified), Official Lean `v4.36.0` + **6 independent proof kernels** (`Lean paranoid`, `lean4lean`, `nanoda` Rust, `con-leche --verified`, `con-ron --verified`, `Lean default`), **Real Z3 SMT-LIB 2.6 unbounded `k-induction`** + `0-alloc`/`<50ns/step` perf gate, and native Rust / Node 24 / Go / OpenJDK toolchains:

| Verification Pillar | Scope & Cases | Result | Independent Authority |
| :--- | :--- | :---: | :--- |
| **Pillars 1–3b & 5 · TLC Cross-Oracle** | Repo specs (`17`), hand-written native TLA+ anchors (`10`), balanced/wild/holdout fuzzers `F1–F6` (`1,120`), distributed cluster `F7` + `S_N` sym (`100`), `compose`/`hyper-check`/`diff --bidirectional` (`15`) | **1,262 / 1,262** (`91,520` states; `68×–166×` faster; 14 real bugs `D1–D14` fixed) | Official TLC 2.19 |
| **Pillar 4 · 4-Language Live Execution** | 40 specs compiled & executed live across Rust, Node 24 TS, Go, Java + CEGIS `trace-check` | **160 / 160 PASS** + **48 / 48** CEGIS | `rustc`, `node 24`, `go`, `OpenJDK` |
| **Pillar 6 (`6a`/`6b`/`6c`) · Unbounded Lean 4** | Single-frame full language (curing bounded `WILD-0005`), multi-frame `--concurrency k` (`k=2,3`), distributed cluster (3-node Raft under **ALL 5 faults** + unbounded message soup) | **90 / 90** zero-`sorryAx` + **29 / 29** negs rejected (+42 CALM thms) | Official Lean 4.36.0 Kernel |
| **Pillar 7 · Official `tlaplus/Examples` Corpus** | 23 verbatim SHA-256 pinned upstream files (`efba04f0a2b0`: `TCommit`, `TwoPhase`, `Lock`, `Peterson`, `CigaretteSmokers`, `DieHard`, `EWD840`, `MissionariesAndCannibals`) | **12 / 12** TLC match (`7/7` exact states) · **7/7** Lean 4 · **5/5** negs · **28/28** 4-lang TCK | Verbatim `tlaplus/Examples` + TLC + Lean 4 + 4-Lang |
| **Pillar 8 (`8a`/`8b`/`8c`) · Theoretical Ceilings** | **8a**: `∀N, ∀term` parameterized Raft majority-quorum (`[propext, Quot.sound]`); **8b**: infinite-trace `WF1`/`SF1`/`rank_leads_to` liveness; **8c**: CompCert-style `BitVec 64` codegen refinement & strong bisimulation | **10 / 10** zero-`sorryAx` (`29` thms) + **8 / 8** negs & compiler bugs rejected | Official Lean 4.36.0 Kernel |
| **Pillar 9 (`9a`/`9b`/`9c`) · Minimal-TCB Frontier** | **9a**: Real-source 4-lang TV (`emit/{rust,typescript,go,java}.rs` out of TCB via `syn`/`oxc_parser`/`tree-sitter`, caught real TS quorum bug `D14`); **9b**: Event-labeled certified CPS lowering (`lower.rs` out of TCB); **9c**: 6-kernel paranoid proof attestation (`Lean C++ kernel` out of TCB) | **26 / 26** zero-`sorryAx` (`112` thms, **5/5 × 6 kernels**) + **11 / 11** real mutations/faults/tampered proofs rejected | 4-Lang Parsers + **6 Independent Proof Kernels** |

Full reproducible methodology, discrepancy ledger (`D1–D14`), honest minimal-TCB boundary, and one-command scripts: **[`benchmarks/tlc_oracle/TLC_CROSS_ORACLE_REPORT.md`](benchmarks/tlc_oracle/TLC_CROSS_ORACLE_REPORT.md)**.

---

## Documentation Index

| Document | Audience & Contents |
| :--- | :--- |
| **[`benchmarks/tlc_oracle/TLC_CROSS_ORACLE_REPORT.md`](benchmarks/tlc_oracle/TLC_CROSS_ORACLE_REPORT.md)** | 9-Pillar Minimal-TCB Formal Trust Report: Official TLC 2.19 cross-oracle, 4-lang live TCK, Official Lean 4.36.0 unbounded proofs, verbatim `tlaplus/Examples`, Pillar 8 ceilings, Pillar 9 Minimal-TCB Frontier & discrepancy ledger (`D1–D14`) |
| **[`docs/cli-reference.md`](docs/cli-reference.md)** | Complete reference for the **6 canonical CLI verbs** (`check`, `diff`, `trace`, `extract`, `build`, `inspect`), v0.5 formal gates, `--emit-lean*`/`--emit-tla` proof exporters, and all **20 backward-compatible legacy aliases** |
| **[`docs/code-first-and-cegar.md`](docs/code-first-and-cegar.md)** | Tiers 1 → 2 → 2.8 deep dive: AST+CFG radar, impure `.ilvm` extraction, implicit-state discovery, `--verify-repro` CEGAR, Zero-`Clone` Stateless Replay/DST, and honest comparison vs. TLA+/Stateright/CodeQL/Turmoil/Loom |
| **[`docs/language-guide.md`](docs/language-guide.md)** | `.ilvm` syntax, CPS `@checkpoint` lowering, Fail-Closed `Ambiguous`, CALM `monotonic`, `opaque` Wolper types, `--concurrency K` symmetry reduction, Emerson-Lei `WF`/`SF` Liveness (`eventually`), `--seed` DST & rolling-upgrade lenses |
| **[`docs/roadmap.md`](docs/roadmap.md)** | Phased architecture, 6 irreducible core primitives, self-verification ladder & v0.1–v1.0 milestones |
| **[`spec/ledger.ilvm`](spec/ledger.ilvm)** & **[`spec/invariants.md`](spec/invariants.md)** | Compiled `.ilvm` Single Source of Truth (`INV-ILVM-1..50`, 4-layer architecture DAG) + zero-drift read-only Markdown view & 5/5 self-hosted P0 cores |
| **[`docs/v1.0-compatibility.md`](docs/v1.0-compatibility.md)** | **`v1.0.0` Stable Contract Freeze**: frozen 6-primitive `.ilvm` syntax, 6-verb CLI surface, `fp:` diagnostic fingerprints, unified JSONL trace schema & migration notes |
| **[`benchmarks/oss_eval/README.md`](benchmarks/oss_eval/README.md)** | 3-split 54-PR OSS benchmark, blind Hold-Out-2, 4 live zero-mock 0-days & [CodeQL 2.27.6 head-to-head + `fsm-check` benchmark](benchmarks/oss_eval/CODEQL_AND_FSM_CHECK_BENCHMARK.md) |
| **[`integrations/codeql/README.md`](integrations/codeql/README.md)** | Companion `ilvm-ql` CodeQL state-lifecycle query packs (26 queries across Rust / TS / Python / Go / Java) |

---

## Adoption Ladder: Zero-Intrusion 4-Tier Verification

Every workflow is unified under **6 canonical CLI verbs** (`check`, `diff`, `trace`, `extract`, `build`, `inspect`) from one zero-dependency Rust binary, with all **20 legacy subcommands** preserved as 100% compatible aliases:

### Tier 1 — Zero-Build Structural Radar, Compiled Ledgers, Contract Diffs & Shadow RV

| Tool (Canonical / Alias) | What It Solves Immediately | Code Intrusion |
| :--- | :--- | :--- |
| **`ilvm check <path> --fast`** (`fsm-scan --ast`) | **Workspace Multi-File AST + Path-Sensitive CFG radar** (`syn`, `oxc_parser`, `rustpython-parser`, `tree-sitter-go`, `tree-sitter-java`; zero wordlists, alpha-invariant): resolves split-file Rust `impl`/`Drop`/`Arc<Mutex<Inner>>`, Go split-file methods/embedded structs/`defer`, and cross-file TS/Python/Java inheritance & `super.*`; catches implicit multi-flag FSMs, asymmetric/missing cleanups, `?`/`throw`/`raise`/`error`-return tears, async cancellation leaks, and enforces `--purity-check` | **Zero** |
| **`ilvm check <ledger.ilvm \| invariants.md> --root .`** (`ledger-check`) | Verifies **compiled `.ilvm` obligation ledgers** + 5-language **Liskov-Wing behavioral subtyping** (Fail-Closed `E_VACUOUS_CONTRACT_SCOPE` on 0 matched implementations), and audits Markdown ledgers for duplicate IDs, required prefixes, missing anti-vacuity tests, and broken file links | **Zero** |
| **`ilvm diff <path> --base <ref>`** & **`--mode bisim\|refine`** | **Tamper-resistant PR gate**: checks logical contract entailment ($\Phi_{\text{head}} \models \Phi_{\text{base}}$ with concrete witness $s^*$), liveness/mutation/coverage monotonicity (`EXACT -> SYMBOLIC` blocked), `--format seam` review cards; plus **stutter-invariant same/cross-language parity** via typed `EquivLens`, `--emit-parity-replay`, and `--parity-manifest` | **Zero** |
| **`ilvm trace check \| cov \| mine \| diff`** | Replays runtime JSONL logs against `.ilvm` specs, gates fault/cancel branch coverage, mines observed Mermaid graphs + candidate `monotonic` fields, and runs **zero-PII shadow `trace diff`** with equivalence-class quotienting, causal prefix-masking order, feature-stratified A/B clearance, and `--export-cex` | **Zero (log-only)** |
| **`ilvm-ql` (`integrations/codeql/`)** | Companion **CodeQL state-lifecycle packs** (26 compiled queries across Rust, TS/JS, Python, Go, Java) for compiler-backed whole-program CI alongside `ilvm-scan` (`413×` faster local radar) | **Zero (CI)** |

### Tier 2 — Zero-TLA+ Code-First Semantic Model Checking (Pure & Impure Code)

| Tool (Canonical / Alias) | What It Solves Immediately | Code Intrusion |
| :--- | :--- | :--- |
| **`ilvm extract`** (`fsm-extract`) | Projects existing **pure-core or impure I/O** Rust / TS / Python / Go / Java structs & classes directly into valid `.ilvm` (lowers `?`/`throw`/`raise`/`error`-return/`.await`/`select`/`InterruptedException` into `@io_* perform` checkpoints) | **Zero** |
| **`ilvm check <path>`** (`fsm-check`) | Runs native pure-Rust BFS + Tarjan SCC in milliseconds: discovers **hidden reachable implicit states**, **mutually exclusive flag cliques (`enum` folding)**, **`STATE_SPACE_EXPLOSION` / `GHOST_STATE_RATIO`**, **deadlocks**, **multi-state `LIVELOCK_TRAP` SCCs**, **terminal resurrections**, **concurrent `.await` close races (`--concurrency 2`)**, **dual-class composition (`--pair TypeA,TypeB`)**, **Daikon-on-BFS Invariant Gap Radar + Algebraic ADT Folding (`--suggest-invariants`)**, and **Code ⇄ `.ilvm` contract sync (`--sync`)** | **Zero** |

### Tier 2.8 — Zero-Production-Intrusion Concrete Verification Layer

| Tool | What It Solves Immediately | Code Intrusion |
| :--- | :--- | :--- |
| **`ilvm fsm-check --emit-repro` / `--verify-repro`** | Concretizes BFS counterexamples into directly runnable Rust (`rustc`), Node (`.mjs`), Python (`asyncio`), Go (`go test`), and Java (`javac`/`java`) tests — `--verify-repro` executes them live for one-command **`CONFIRMED_REAL_BUG` vs. `[CEGAR-REFUTED]`** verdicts (eliminating `SYMBOLIC` false alarms with 0 abstraction loss) | **Zero (tests-only)** |
| **`ilvm fsm-check --emit-replay`** | Emits **Zero-`Clone`, Zero-`Hash` Coverage-Guided Stateless Replay + SplitMix64 Seeded DST** explorers across Rust, TS/JS, Python, Go, and Java — catches pure data-plane arithmetic/assertion bugs without forcing `Clone + Hash + Eq` or `impl Model/Actor` on production types | **Zero (tests-only)** |

### Tier 3 — Spec-First `.ilvm` Sanctuary, Distributed Checking, Unbounded Lean 4 Proofs & Codegen

| Tool | Role in FVDD |
| :--- | :--- |
| **`ilvm check --static`** (`validate`) & **`--shadow-safe`** | Fast `<1ms` static check (syntax, `struct`/`map`/`secret<T>`/`opaque`/pure `fn`/`forall`/`exists`, `requires_cap`, Fail-Closed `Ambiguous`, CALM `monotonic`, TrueTime `lease`, and static type-and-effect shadow write non-interference) |
| **`ilvm check`** | Multi-shot BFS (`Ok`, `StaleRead`, typed `Rejected(code)`, `idempotent(key)`, `Ambiguous(applied=false\|true)`, `Cancel`, TrueTime `@clock` drift, `on <sig> while @cp` interrupts), **`quorum(k of n)`**, **multi-frame concurrency (`--concurrency K --por`)**, **Emerson-Lei `WF`/`SF`/`None` Liveness (`--fairness`)**, **Swarm DST (`--seed N --swarm`)**, **`u64_bound_clipped` anti-masking guard**, `--suggest-invariants`, `<1ms` CEGIS bank, plus **Official TLA+ (`--emit-tla`)** and **unbounded zero-`sorryAx` Lean 4 proof export**: **`--emit-lean`** (safety + CALM, single & `--concurrency K`), **`--emit-lean-liveness`** (infinite-trace `WF1`/`SF1`/`rank_leads_to`), and **`--emit-lean-refinement`** (CompCert-style `BitVec 64` strong bisimulation) |
| **`ilvm check <cluster.ilvm>`** (`cluster-check`) | Multi-node distributed `cluster` verifier over adversarial network (drop, duplicate, reorder, partition, crash-restart) with exact $S_N$ node symmetry reduction, two-phase cluster `WF`/`SF` liveness, Swarm DST, **`--emit-tla`**, **`--emit-lean`** (unbounded fixed-$N$ cluster + unbounded message soup), and **`--emit-lean-param`** (`∀N : Nat` parameterized cluster & `∀N, ∀term` Raft majority-quorum election safety) |
| **`ilvm check --compose` / `--hyper` / `--check-hidden` / `--mutate`** | Cross-service Assume-Guarantee composition (`--link`, `--joint-invariant`, `--strict-ag`), dual-trace hyperproperties (Multi-Tenant Non-Interference, first-class `hidden` + `reveals(...)` 2-Safety Non-Interference via `--check-hidden`, Crash/Sleep Transparency, Reference-vs-Optimized Equivalence), and anti-vacuity `FlowIR` spec mutation testing with fail-closed bisimilar equivalent-mutant detection |
| **`ilvm diff <v1.ilvm> <v2.ilvm>`** | Rolling-upgrade & **bidirectional canary rollback (`--bidirectional` `v1 ↔ v2`)** lens verifier across all reachable states |
| **`ilvm build`** (`test-harness`, `graph`, `traces`) | Fail-closed zero-alloc codegen into **Rust** (`u64` bitmask sets, `step_into`/`step_batch`, Linux `rv`-style `observe()` monitor, `--shadow-probe`, thin `Port`/`InMemoryPort` TCK, `--layout fvdd` 5-file emission, `--no-std`), **TypeScript**, **Go** (zero-dependency Go 1.21+), **Java** (zero-dependency Java 11+/17+/21+), **Quint**, **TLA+ (`.tla` + `.cfg`)**, **Lean 4**, **Mermaid**, Differential TCK harnesses (`--emit harness` / `test-harness --run`), and JSON DRT trace vectors |
| **`ilvm inspect`** (`grammar`) | Read-only `FlowIR` / compiled-ledger inspection and `<400`-token LLM grammar card (`--grammar`) |

---

## Install & 1-Step GitHub PR Action (`v1.1.0`)

Prebuilt stripped single binaries with verified `SHA256SUMS.txt` and rendered Homebrew formula (`ilvm.rb`) are published automatically on every tagged release for **Linux (`x86_64`, `aarch64`)**, **macOS (`arm64`, `x86_64`)**, and **Windows (`x86_64`)**:

- **GitHub Releases**: Download `ilvm-<target>.{tar.gz,zip}` + `SHA256SUMS.txt` from [Releases](https://github.com/hrhrng/ilvm/releases).
- **Build from source**: `cargo build --release -p ilvm-cli` (`target/release/ilvm --version`).
- **1-Step GitHub PR Diff Gate + SARIF 2.1.0 Code Scanning** ([`action.yml`](action.yml)):

```yaml
- uses: hrhrng/ilvm@v1.1.0
  with:
    path: src
    format: seam
    sarif-file: ilvm.sarif
```

- **What's New in `v1.1.0`** *(100% Backwards-Compatible SemVer Minor — see [`docs/v1.0-compatibility.md`](docs/v1.0-compatibility.md))*:
  - **First-Class `hidden` State Fields, `reveals(...)` Clauses & 2-Safety Non-Interference**: `.ilvm` adds additive epistemic observability primitives (`hidden` state fields + `reveals(...)` on flows and effects, validated with `E_HIDDEN_GHOST`, `E_REVEALS_NOT_HIDDEN`, `E_REVEALS_UNKNOWN_FIELD` and formatted idempotently by `ilvm fmt`), backed by `ilvm_core::hyper::check_hidden_non_interference` and CLI `ilvm check <spec.ilvm> --check-hidden [--high <flows>] [--json]` (also `--hyper hidden-non-interference`).
  - **Fail-Closed Bisimilar Equivalent-Mutant Detection**: `ilvm check --mutate` proves observationally equivalent mutants via bounded strong bisimulation (`MutantStatus::Equivalent`) only when both base and mutant explorations are non-truncated and liveness-clean, excluding proven-equivalent mutants from the mutation-score denominator.
  - **4-Way Quantitative Baseline**: Reproducible benchmark suite comparing ILVM against Official TLC 2.19, Stateright, and Quint across canonical distributed specs ([`benchmarks/baseline_comparison/BASELINE_COMPARISON_REPORT.md`](benchmarks/baseline_comparison/BASELINE_COMPARISON_REPORT.md)).
- **Included from `v1.0.0`** (Frozen Contracts: [`docs/v1.0-compatibility.md`](docs/v1.0-compatibility.md), Single-Commit Rollup: [`benchmarks/oss_eval/results/ablation/v1.0.0-rollup.json`](benchmarks/oss_eval/results/ablation/v1.0.0-rollup.json)):
  - **Hardened Minimal-TCB & Kernel Soundness (`#2`, `INV-ILVM-47..50`)**: Linux `bwrap`-sandboxed `.ndjson` proof bundles + Csmith-style 4-lang compiler TV/lowering fuzzer (`185/185` zero-`sorryAx`, `D15–D27`), Lean 4 kernel-extension soundness proofs attested across all **6 independent proof kernels**, 10-pack declarative `--lib-model` plugins across all 5 languages, compiled 4-layer architecture DAG enforcement in `spec/ledger.ilvm`, and frozen `transition_kernel` verified against a 1,000-FSM BFS oracle.
  - **5-Language Codegen, Ergonomics & Composable Middleware (`#10`, `#16`, `#19`)**: Zero-dependency Python 3 codegen (`--emit python`, `60/60` 5-lang TCK closure), multi-file `.ilvm` imports + canonical `ilvm fmt` + `100%` rich spans/hints (`205/205`), and composable `--env` User-App × Middleware verification + Jepsen/Elle DSG audit.
  - **Production Downstream Dogfooding (`#11`)**: Verified end-to-end on `mabox` (9 Rust specs + 15 contiguous commits) & `mabox-lab` (TS): `10/10` FVDD specs passing (`1.19 ns/step` zero-alloc `quorum_wal`), `9.21×` faster scoped PR seam gate (`781 ms` median, `0 FP`), and `150×` shadow `trace diff` compression at `435k–501k ev/s` with `0` PII leaks.
- **Included from `v0.7.0`**:
  - **Compiled Ledger Takeover & Self-Hosted Diff Gate (`#15`, `INV-ILVM-43`)**: 100% of `INV-ILVM-1..43` compiled from `spec/ledger.ilvm` with zero-drift read-only `spec/invariants.md`, plus self-hosted `diff_gate_v1` (`9/9` mutants killed, live `OnViolation::FailFast` RV).
  - **Real SMT-LIB 2.6 (`z3`/`cvc5`), `CompactStateTable` BFS, `--cache` Monorepo Scan & `0-alloc` Gate (`#18`)**: `ilvm smt` / `ilvm check --smt` (`k-induction` `PROVED_UNBOUNDED`), `2.39×` faster BFS, `10k`-file incremental cache (`0.177s`, `16.3 MB` RSS), and `0` heap allocs / `1.92 ns/step` perf gate.
  - **Zero-PII Production Trace Ingest & Live `--shadow-probe` (`#17`)**: `ilvm trace ingest` for OTel OTLP JSON (`221k ev/s`) & structured logs (`604k ev/s`) with `100%` `secret<T>` redaction.
  - **First-Class Kernel `guarded_by(mu)` Lock-Set Semantics & 5-Language Protocol Parity (`#21`–`#25`)**: Kernel `guarded_by(mu)` checked by BFS & Z3, Differential Base-Contract Regression Oracle (`Suite 2` zero-spec `k=2`: `90%` recall / `100%` spec; `val1`: `30.8%`), and blind `30/70` third-party evaluation (`NIST Juliet Java` 70% blind `94.7%` recall / `100%` spec; `ASPLOS Go` `12 → 18 TP`, `81.8%` prec; `7,010` real OSS files net `-6` alerts, `0` parse errors).
- **Project-Wide Multi-File LSP (`ilvm lsp`)**: Zero-dependency stdio Language Server with cross-file workspace resolution, debounced diagnostics, quick-fixes, and thin VS Code / Zed adapters under [`editors/`](editors/).

---

## Quickstart (Try Every Tier Right Now)

```bash
# Build single binary (or use a prebuilt binary from GitHub Releases)
cargo build --release -p ilvm-cli
ILVM=target/release/ilvm

# Tier 1 & v0.5/v0.6/v0.7: Compiled ledger takeover + self-hosted diff gate + SARIF 2.1.0 + multi-file LSP
$ILVM check spec/ledger.ilvm --root . --require-prefix INV-ILVM --verify-markdown spec/invariants.md
$ILVM build spec/ledger.ilvm --emit markdown --out spec/invariants.md --check
$ILVM check crates/ilvm-core/src --purity-check --format sarif
$ILVM check --middleware storage:si    # catches Write Skew; `storage:ser` passes
$ILVM trace consistency history.jsonl --model ser
$ILVM build --emit middleware-port --out out/ports/
$ILVM lsp                              # project-wide multi-file stdio Language Server (VS Code & Zed in editors/)
$ILVM diff path/to/service.rs --base origin/main --format seam
$ILVM diff path/to/service.rs --base origin/main --format sarif > ilvm.sarif
$ILVM diff old.py:OldClient new.rs:NewClient --mode bisim --emit-parity-replay out/parity/
$ILVM trace diff shadow_old.jsonl shadow_new.jsonl --export-cex out/work_orders.jsonl
$ILVM trace check examples/sandbox_migrate_v1.ilvm examples/runtime_trace_valid.jsonl
$ILVM trace cov examples/sandbox_migrate_v1.ilvm \
  examples/runtime_trace_valid.jsonl examples/runtime_trace_ambiguous_abort.jsonl

# Tier 2 & 2.8: Code-first extraction, BFS semantic lint, concurrency, CEGAR & stateless replay
$ILVM extract path/to/service.rs --type MySession --out contracts/my_session.ilvm
$ILVM fsm-check path/to/service.rs --type MySession --concurrency 2 --sync contracts/my_session.ilvm
$ILVM fsm-check path/to/service.rs --type MySession --verify-repro --emit-replay tests/replay/

# Tier 3: Safety, quorum(k of n), StaleRead, Agent/Frontend Harness, Cluster, Liveness & Codegen
$ILVM check examples/codex_agent_harness.ilvm
$ILVM check examples/frontend_checkout_flow.ilvm
$ILVM check examples/distributed_leader_lease.ilvm
$ILVM check examples/quorum_ec_write.ilvm && $ILVM check examples/quorum_ec_write.ilvm --mutate --min-score 100
$ILVM check examples/async_close_race.ilvm --concurrency 2
$ILVM check examples/liveness_retry_ok.ilvm
$ILVM check spec/cegar_verifier.ilvm && $ILVM check spec/cegar_verifier.ilvm --mutate --min-score 100
$ILVM check spec/diff_gate.ilvm && $ILVM check spec/diff_gate.ilvm --mutate --min-score 100
$ILVM diff examples/sandbox_migrate_v1.ilvm examples/sandbox_migrate_v2.ilvm --bidirectional
$ILVM test-harness examples/codex_agent_harness.ilvm --lang ts --out out/harness_ts --run
$ILVM build examples/sandbox_migrate_v1.ilvm --emit rust,ts,go,java --out out/
$ILVM build examples/sandbox_migrate_v1.ilvm --emit rust --layout fvdd --out out/
$ILVM build examples/quorum_ec_write.ilvm --emit rust --no-std --out out/

# Tier 3+ (Unbounded Official Lean 4.36.0, Pillar 8 Ceilings & Pillar 9 Minimal-TCB Frontier — 6 Independent Proof Kernels)
$ILVM check examples/minio_ec_quorum_heal.ilvm --emit-lean out/lean_safety/
$ILVM check examples/distributed_leader_lease.ilvm --emit-lean-param out/lean_raft_forall_n/
$ILVM check examples/liveness_retry_ok.ilvm --emit-lean-liveness out/lean_liveness/
$ILVM check examples/codex_agent_harness.ilvm --emit-lean-refinement out/lean_refinement/
$ILVM check examples/sandbox_migrate_v1.ilvm --emit-lean-lowering out/lean_lowering/
$ILVM tv-check examples/sandbox_migrate_v1.ilvm --target-file out/sandbox_migrate_v1.rs --emit-lean out/lean_tv/
$ILVM attest-lean out/lean_tv/sandbox_migrate_v1_rust_tv.lean --theorems SandboxMigrateV1.tv_compiled_exec_safety --paranoid
```

---

## Architecture (`FlowIR`)

```text
  Existing Rust / TS / Python / Go / Java Code              Hand-Written .ilvm Spec
             │  Tier 1: check --fast / diff --base / trace diff        │
             │  Tier 2: extract / fsm-check (SLAM Projection)          │
             └──────────────────────────┬──────────────────────────────┘
                                        ▼
                            FlowIR (Zero-I/O Pure Core)
        ┌───────────────────┬───────────┴───────────┬──────────────────┐
        ▼                   ▼                       ▼                  ▼
  Bounded Model Check  Unbounded Formal Proofs  Tier 2.8 & v0.5    Fail-Closed Codegen
  Multi-Shot BFS       Official Lean 4.36.0     Concrete CEGAR     Rust (#![no_std],
  --concurrency K/POR  Safety + ∀N Raft +       Zero-Clone Replay  fvdd, shadow-probe)
  Cluster S_N Sym      WF/SF Liveness +         EquivLens Bisim    TS / Go / Java /
  WF/SF & Swarm DST    BitVec64 Refinement      & Zero-PII RV      Quint / TLA+ / Mermaid
```

## Workspace Structure (Dogfooding FVDD)

- [`.github/workflows/formal-trust-gate.yml`](.github/workflows/formal-trust-gate.yml) — Public 5-job **9-Pillar Minimal-TCB Formal Trust Gate** (workspace gates, SHA-256 pinned TLC 2.19, 4-lang live execution, Official Lean 4.36.0 + 6-kernel paranoid proofs, 90-day SHA-256 audit bundle)
- [`.github/workflows/ci.yml`](.github/workflows/ci.yml) & [`.github/workflows/release.yml`](.github/workflows/release.yml) — Cross-platform Linux/macOS/Windows CI (`clippy -D warnings`, workspace tests, SARIF 2.1.0 & PR Action E2E) and automated 5-target release pipeline (`SHA256SUMS.txt` + [`packaging/homebrew/ilvm.rb`](packaging/homebrew/ilvm.rb))
- [`action.yml`](action.yml) & [`editors/`](editors/) — 1-step reusable GitHub PR Diff Action (`ilvm diff --base --format seam` + SARIF 2.1.0) and thin VS Code / Zed adapters for project-wide `ilvm lsp`
- [`benchmarks/frontend_playwright/`](benchmarks/frontend_playwright/) — Zero-mock live Chromium Playwright suite verifying real React 18 `<StrictMode>`, Vue 3 `effectScope`, DOM timers, `AbortController`, and WHATWG `WebSocket` lifecycle bugs (`6/6` RED → `6/6` GREEN)
- [`benchmarks/tlc_oracle/`](benchmarks/tlc_oracle/TLC_CROSS_ORACLE_REPORT.md) — Reproducible 9-pillar verification harness (`run_cross_oracle.py`, `render_ci_summary.py`), hand-written native TLA+ anchors, verbatim SHA-256 pinned `tlaplus/Examples` corpus, and raw JSON reports
- [`benchmarks/oss_eval/`](benchmarks/oss_eval/README.md) — 3-split 54-PR OSS benchmark, blind Hold-Out-2, 4 live zero-mock 0-days, and CodeQL 2.27.6 head-to-head evaluation
- [`spec/ledger.ilvm`](spec/ledger.ilvm) & [`spec/invariants.md`](spec/invariants.md) — Compiled `.ilvm` Single Source of Truth for all ILVM invariants (`INV-ILVM-1..43`) + auto-rendered zero-drift read-only Markdown view
- [`spec/cegar_verifier.ilvm`](spec/cegar_verifier.ilvm) & [`spec/diff_gate.ilvm`](spec/diff_gate.ilvm) — **Pragmatic Self-Hosting**: formal specs for `ilvm-cli --verify-repro` (`cegar_verifier_v1`, 100% mutation, `INV-ILVM-24`) and the Fail-Closed `ilvm diff --base` PR gate (`diff_gate_v1`, 100% mutation, `INV-ILVM-43`), compiled via `--emit rust --layout fvdd` and CI-gated on byte-for-byte zero drift + `OnViolation::FailFast` online RV
- [`examples/`](examples/) — Runnable specs covering MinIO EC Quorum+Heal (`minio_ec_quorum_heal.ilvm`), Ray Plasma `#![no_std]` (`ray_plasma_lifecycle.ilvm`), 3-node Raft §5.2 (`distributed_leader_lease.ilvm`), Agent Harness (`codex_agent_harness.ilvm`), Frontend Checkout with `opaque` Wolper types (`frontend_checkout_flow.ilvm`), concurrency races, `WF`/`SF` liveness, rolling upgrades, and runtime JSONL traces
- [`docs/`](docs/roadmap.md) — [`roadmap.md`](docs/roadmap.md), [`cli-reference.md`](docs/cli-reference.md), [`language-guide.md`](docs/language-guide.md), [`code-first-and-cegar.md`](docs/code-first-and-cegar.md)
- `crates/ilvm-core/` — 100% pure, zero-I/O, zero-external-dependency compiler, multi-frame & distributed `S_N` BFS verifier, Emerson-Lei/Tarjan `WF`/`SF` liveness engine, Swarm DST, contract diff, shadow RV, compiled ledger, consistency/middleware checkers, multi-target codegen, cluster TLA+ emitter, and unbounded Lean 4 proof emitters (`lean.rs`, `lean_cluster.rs`, `lean_cluster_param.rs`, `lean_liveness.rs`, `lean_refinement.rs`, `lean_lowering.rs`, `lean_tv.rs`) (`#![forbid(unsafe_code)]`)
- `crates/ilvm-scan/` — Workspace multi-file AST + CFG radar, code-first `.ilvm` extractor, Liskov-Wing subtyping resolver, and Tier 2.8 concrete CEGAR / Zero-`Clone` Stateless Replay / Parity Replay harness emitter for Rust (`syn`), TypeScript/JS (`oxc_parser`), Python (`rustpython-parser`), Go (`tree-sitter-go`), and Java (`tree-sitter-java`) (`#![forbid(unsafe_code)]`)
- `integrations/codeql/` — Companion state-machine lifecycle CodeQL Query Packs (`ilvm-ql`) for Rust, TypeScript/JS, Python, Go, and Java (26 queries)
- `crates/ilvm-cli/` — Thin CLI shell exposing the **6 canonical verbs** (`check`, `diff`, `trace`, `extract`, `build`, `inspect`) + all 20 legacy aliases (with self-hosted `cegar_verifier_v1` and `diff_gate_v1` FVDD pure cores)

## License

MIT — see [`LICENSE`](LICENSE).
