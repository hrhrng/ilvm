# Research Note: Empirical Assume-Guarantee Grounding for Middleware-Dependent Applications

> **Purpose**: Structured research material, formal problem framing, empirical results, and reviewer-facing limitations captured from ILVM Issue `#10` (commits [`fcedf13`](../../benchmarks/oss_eval/results/ablation/issue-10.json), [`c4416b4`](../../benchmarks/oss_eval/results/ablation/issue-10-third-party.json), and `b959a94`) for future paper writing (target venues: OSDI / SOSP / VLDB / OOPSLA / CAV).

---

## 1. Motivation & Core Research Thesis ("Closing the Two-Halves Gap")

Modern cloud applications depend critically on the consistency guarantees of external middleware (databases, caches, queues, lease services). Today, formal verification and empirical testing split into two disconnected worlds:

1. **Half A — Black-Box Storage Consistency Checkers (Jepsen, Elle [VLDB '20], Porcupine, Cobra [OSDI '20], PolySI [OSDI '23])**:
   - Check $H \models E$ on an observed execution history $H$ against a storage isolation/consistency level $E$ (e.g., `SI`, `SER`, `Linearizable`).
   - **Blind spot**: Completely agnostic to *application invariants* $\Phi$. When a database exhibits an anomaly (e.g., PostgreSQL/MySQL `REPEATABLE READ` write skew `G2-item` breaking `SER`), black-box checkers cannot distinguish whether the application actually breaks or is already protected by defensive patterns (conflict-row version fencing, CAS, idempotency keys).
2. **Half B — Application Model Checking under Abstract Middleware (TLA+, Ivy, I4, ILVM `--env`)**:
   - Verify Assume-Guarantee obligations $\text{Assume}(E_{\text{decl}}) \vdash M_{\text{app}} \models \Phi$.
   - **Blind spot**: Completely unsound under *silent infrastructure drift* — misconfigured isolation levels, proxy read-splitting, or real database bugs where the deployed storage only delivers $E_{\text{emp}} \prec E_{\text{decl}}$.

### Core Thesis: Empirical Assume-Guarantee Grounding

We close the loop by treating a black-box consistency checker not as a standalone database testing tool, but as an **empirical assumption-grounding sensor** coupled directly into an application model checker:

Given an application state machine $M_{\text{app}}$, an application safety/liveness specification $\Phi$, a declared middleware environment $E_{\text{decl}}$ drawn from a consistency lattice $(\mathcal{L}, \preceq)$, and an **unlabeled** runtime history $H$ captured from the deployed middleware:

1. **Nominal Verification**: Check $M_{\text{app}} \parallel E_{\text{decl}} \models \Phi$.
2. **Empirical Assumption Audit & Lattice Degradation**: Infer the strongest empirically unbroken consistency level $E_{\text{emp}} \in \mathcal{L}$ supported by $H$ (via Adya/Elle DSG cycle inference or CAS-register linearizability search) without requiring any labels in $H$.
3. **Counterfactual Re-Verification**: Whenever $E_{\text{emp}} \prec E_{\text{decl}}$, automatically compose $M_{\text{app}} \parallel E_{\text{emp}}$ in the model checker and check $\Phi$, emitting a **4-way actionable verdict**:

| Verdict | Nominal ($M_{\text{app}} \parallel E_{\text{decl}} \models \Phi$) | Trace Audit ($H \models E_{\text{decl}}$) | Degraded Re-Check ($M_{\text{app}} \parallel E_{\text{emp}} \models \Phi$) | Engineering Meaning |
| :--- | :---: | :---: | :---: | :--- |
| `ASSUMPTION_HELD_APP_SAFE` | Pass | No violation observed | — | Nominal guarantee intact (within observed history $H$). |
| `ASSUMPTION_HELD_APP_ALREADY_BUGGY` | **Fail** | No violation observed | — | Bug is inside the application itself, independent of DB anomalies. |
| `ASSUMPTION_BROKEN_APP_IMMUNE` | Pass | **Violated** ($E_{\text{emp}} \prec E_{\text{decl}}$) | **Pass** | Infrastructure broke SLA, **yet application logic is provably immune** under $E_{\text{emp}}$ (eliminates false panic / proves defensive fix works!). |
| `ASSUMPTION_BROKEN_APP_IMPACTED` | Pass | **Violated** ($E_{\text{emp}} \prec E_{\text{decl}}$) | **Fail** | **Joint dual witness**: concrete DB anomaly cycle $\pi_{\text{db}}$ from $H$ + shortest application counterexample trace $\pi_{\text{app}}$ violating $\Phi$ under $E_{\text{emp}}$. |

> **Why this matters practically**: Application engineers usually *cannot patch MySQL/TiDB/managed cloud DBs* — they can only harden their own application code (e.g., adding a shared conflict-row version counter or CAS guard). Re-running the exact same bad DB trace against the patched application transitions the verdict from `ASSUMPTION_BROKEN_APP_IMPACTED` to `ASSUMPTION_BROKEN_APP_IMMUNE`, providing a mechanized proof that the application-level mitigation closes the exposure.

---

## 2. System Architecture & Algorithmic Details

### 2.1 Zero-Syntax-Bloat Pure IR-to-IR Environment Composition
- **Implementation**: [`compose_module_with_env`](../../crates/ilvm-core/src/middleware.rs) in `crates/ilvm-core` (`#![forbid(unsafe_code)]`, 0 external dependencies, 0 I/O).
- **Design principle**: Adds **0 new core language primitives** and **0 product-specific database models**. Middleware profiles (`storage:rc|si|ser|eventual|linearizable`, `cache:lookaside|lookaside-fenced`, `queue:at_least_once|at_least_once_idempotent|partition_fifo`) compile via pure IR-to-IR overlay directly onto ILVM's existing 6 primitives and standard explicit-state BFS (`checker.rs`).
- **Consistency Lattice Used for Automatic Degradation**:
  - Transactional chain: `SER` $\succ$ `SI` $\succ$ `RC` $\succ$ `RU` (violations `G2-item` degrade `SER → SI`; `G-SI`/`G-nonadjacent`/`INTERNAL(non-repeatable)` degrade `SI → RC`; `G1a/G1b/G1c/INTERNAL(RYW)` degrade `RC → RU`).
  - Register chain: `Linearizable` $\succ$ `Eventual` (`NON_LINEARIZABLE` degrades `Linearizable → Eventual`).

### 2.2 Zero-Dependency Embedded Consistency Sensor (`consistency.rs`)
- **Implementation**: [`crates/ilvm-core/src/consistency.rs`](../../crates/ilvm-core/src/consistency.rs) (2,608 LOC, pure Rust, zero JVM/Clojure/Go runtime dependencies, single static binary).
- **Architectural boundary (Minimal TCB)**: `consistency.rs` is explicitly kept *outside* the core model-checking kernel (`checker.rs`) and treated as a frozen, externally calibrated black-box sensor.
- **Key Algorithmic Upgrades (Commit `c4416b4`)**:
  1. **Elle `list-append` DSG Inference**:
     - Implements the **Unobserved-Write Tail Rule** (Kingsbury & Alvaro, VLDB 2020 §3.2): if transaction $T_w$ appends $v$ to key $k$ and no observed read of $k$ contains $v$, $T_w$ is ordered *after* the final observed append on $k$ via a `ww` edge, catching `G0` / `G-SI` cycles involving un-read writes.
     - Replaces naive $O(N^2)$ list prefix-fork checks with an **$O(\sum |L|)$ linear-time prefix-chain verifier** over sorted list lengths.
  2. **Exact `G-nonadjacent` Snapshot Isolation Detection (Adya 1999; Cerone & Gotsman 2018)**:
     - Upgrades approximate `<= 1 rw` cycle heuristics to exact **non-adjacent anti-dependency cycle detection** on a $2V$ bipartite-state expansion graph: each transaction $v$ splits into $(v, 0)$ ("last edge was `ww`/`wr`") and $(v, 1)$ ("last edge was `rw`"), forbidding consecutive `rw → rw` transitions while permitting `rw` followed by `ww`/`wr` and vice versa.
     - Executes **iterative $O(V + E)$ Tarjan SCC condensation** (stack-safe on graphs with $>350\text{k}$ events) plus bounded shortest-cycle BFS for minimal human-readable counterexamples.
  3. **Intra-Transaction `INTERNAL` & WFR Rules (`rw-register`)**:
     - Enforces read-your-writes (RYW) at `RC+` and repeatable-read / no-stale-intra-tx-overwrite at `SI+`, plus intra-transaction write-follows-read (WFR) `ww` edge inference.
  4. **CAS-Register Linearizability Solver (Wing & Gong 1993; Athayle Porcupine)**:
     - Supports `Read`, `Write`, and atomic `Cas([expected, new])` (`ok`/`fail`) plus unreturned `:info` indeterminate operations (which may either never take effect or linearize at any point after invocation).
     - Combines **per-key partitioning**, **exact Greedy Non-Mutating Reduction** (immediately retiring safe `Read` and failing `Cas` ops that match the current register value without altering state), and **bitset-memoized DFS**.

### 2.3 Assume-Guarantee Grounding Pipeline (`ground_middleware_assumption`)
- **Implementation**: [`ground_middleware_assumption`](../../crates/ilvm-core/src/middleware.rs) + CLI [`ilvm trace consistency <history.jsonl> --spec <app.ilvm> --env <layers> [--strict-assumption]`](../../crates/ilvm-cli/src/v05_cli.rs).
- **Exit-code policy**:
  - Default mode: returns exit code `0` on `ASSUMPTION_HELD_APP_SAFE` and `ASSUMPTION_BROKEN_APP_IMMUNE` (with warning), and non-zero on `ASSUMPTION_BROKEN_APP_IMPACTED` and `ASSUMPTION_HELD_APP_ALREADY_BUGGY`.
  - `--strict-assumption`: additionally fails CI on `ASSUMPTION_BROKEN_APP_IMMUNE` when teams enforce zero SLA drift regardless of current app immunity.

---

## 3. Empirical Evaluation Summary

All numbers below are persisted verbatim in committed JSON ablation snapshots.

### 3.1 Composable User-App × Middleware Checking (`issue-10.json`)
Evaluated on 15 paired application specs (6 injected middleware-dependent bugs + 9 fixed variants covering `storage:rc/si/ser/eventual/linearizable`, `cache:lookaside/lookaside-fenced`, `queue:at_least_once/idempotent`, and 3-layer combined stacks):

| Setting | TP | FP | FN | TN | Recall | Precision | Specificity | Avg Latency | Max Latency |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| Baseline (`--env` OFF) | 0 | 0 | 6 | 9 | `0.0%` | `100.0%` | `100.0%` | — | — |
| Composable `--env` ON | **6** | **0** | **0** | **9** | **`100.0%`** | **`100.0%`** | **`100.0%`** | **`3.25 ms`** | **`8.61 ms`** |

- **GuardedPort Runtime Monitor Overhead** (5 trials × 200k tx = 1,010,000 guarded commits): median `109.25 ns/tx` (raw) vs. `112.28 ns/tx` (`GuardedPort`), **`+3.03 ns/tx` (`+2.77%`)**.

### 3.2 External Calibration of the Consistency Sensor (`issue-10-third-party.json`)
To ensure the embedded sensor has zero divergence from authoritative academic checkers, we evaluated `ilvm trace consistency` black-box against **3 public third-party benchmark suites (180 total cases)**:

| Public Benchmark Suite | Cases | Before (`fcedf13`) | After (`c4416b4`) Recall / Prec / Spec | Exact Counts | Latency |
| :--- | :-: | :--- | :---: | :--- | :--- |
| **`ept/hermitage`** (DDIA 40-cell RU/RC/SI/SER) | 40 | `100% / 100% / 100%` | **`100% / 100% / 100%`** | `21 TP, 19 TN, 0 FP, 0 FN` | ~2 ms/case |
| **`jepsen-io/elle` `list-append`** (official suite) | 21 | `91.7% / 100% / 100%` | **`100% / 100% / 100%`** | `12 TP, 9 TN, 0 FP, 0 FN` | ~2 ms/case |
| **`jepsen-io/elle` `rw-register`** (official suite) | 12 | `75.0% / 100% / 100%` | **`100% / 100% / 100%`** | `8 TP, 4 TN, 0 FP, 0 FN` | ~2 ms/case |
| **`jepsen-io/elle` real `.edn` histories** (SI/SER) | 5 | `2/5` (1 parse err, 1 timeout >10s, 1 FN) | **`5/5` exact (SI/SER)** | `small-slow-scc.edn` (358,276 lines): `>10s → 610.02 ms`; `huge-scc.edn` (20,602 lines): `60.21 ms` | `60–610 ms` |
| **`anishathalye/porcupine` real Jepsen `etcd` logs** | 102 | `0/102` (CAS unsupported) | **`100% / 100% / 100%`** | `79 TP, 23 TN, 0 FP, 0 FN, 0 timeouts` | **`2.46 ms` avg** (`4.94 ms` max) |

### 3.3 End-to-End 4-Way Grounding Validation (`b959a94`)
Verified live in [`crates/ilvm-cli/tests/issue10_middleware_tck_elle_suite.rs`](../../crates/ilvm-cli/tests/issue10_middleware_tck_elle_suite.rs):
1. Serializable trace + on-call spec (`--env storage:ser`) $\Rightarrow$ `ASSUMPTION_HELD_APP_SAFE`
2. Write-skew trace (`G2-item`) + unprotected on-call spec (`--env storage:ser`) $\Rightarrow$ degrades `ser → si` $\Rightarrow$ `ASSUMPTION_BROKEN_APP_IMPACTED` (joint DB cycle + business invariant violation)
3. Same write-skew trace (`G2-item`) + conflict-row-fenced on-call spec (`--env storage:ser`) $\Rightarrow$ degrades `ser → si` $\Rightarrow$ `ASSUMPTION_BROKEN_APP_IMMUNE` (and fails cleanly under `--strict-assumption`)
4. Lost-update trace (`G-SI`) + CAS-protected spec (`--env storage:si`) $\Rightarrow$ degrades `si → rc` $\Rightarrow$ `ASSUMPTION_BROKEN_APP_IMMUNE`
5. Non-linearizable KV trace + read-critical spec (`--env storage:linearizable`) $\Rightarrow$ degrades `linearizable → eventual` $\Rightarrow$ `ASSUMPTION_BROKEN_APP_IMPACTED`

---

## 4. Honest Scope Boundaries, Threats to Validity & Future Paper Extensions

1. **One-Sided Soundness of Black-Box Auditing (Falsification, Not Proof of the DB)**:
   - Like Elle and Porcupine, black-box trace checking is *sound for refutation* ($H \not\models E \implies \text{DB} \not\models E$) and *incomplete for verification* ($H \models E \not\implies \text{DB} \models E$).
   - Consequently, `ASSUMPTION_HELD_APP_SAFE` must always be stated honestly as: *"App is exhaustively verified under $E_{\text{decl}}$, and no counterexample to $E_{\text{decl}}$ was observed in $H$."*
2. **Real-Time (`rt`) Edges & Strict Serializability (`Strict-SER`)**:
   - The current DSG models Adya `ww/wr/rw` data-dependency cycles (`RU/RC/SI/SER`) plus single-key register `Linearizable`/`Eventual`. It does **not** yet incorporate process/real-time (`rt`) edges required for `Strict-SER` (e.g., `huge-scc.edn` is valid `SER` and violates only `Strict-SER` via `rt` edges). Adding `rt` edges for `Strict-SER` is straightforward and well-scoped.
3. **Coarse Lattice Degradation vs. Anomaly-Scoped Refinement (Strong Follow-Up Idea)**:
   - Currently, observing *any* `G2-item` on any key pair degrades the entire storage layer `ser → si`. While conservative (sound against false `IMMUNE`), it may over-report `IMPACTED` if the anomaly occurred only on an unrelated table/key-space.
   - **Future theorem / extension**: *Per-table / per-anomaly-class projection* — lifting only the observed anomaly witness on key-partition $K_{\text{bad}}$ into $M_{\text{app}}$, tightening precision while maintaining soundness.
4. **Target Evaluation Package Needed for a Full Paper Submission**:
   - Pair **real published Jepsen histories** (PostgreSQL, MySQL/Galera, TiDB, CockroachDB, MongoDB, etcd, Redis) with **10–15 realistic multi-invariant cloud applications** (on-call scheduling, double-entry ledger, inventory reservation, distributed rate-limiter, idempotent webhook consumer, feature-flag rollout).
   - **Research Questions (RQs)**:
     - **RQ1 (Precision / Alert-Fatigue Reduction)**: What fraction of real DB SLA violations in Jepsen histories are actually `ASSUMPTION_BROKEN_APP_IMMUNE` for hardened applications, vs. genuinely `IMPACTED`?
     - **RQ2 (Silent Drift Catch Rate)**: How many real application-level consistency bugs missed by nominal Assume-Guarantee verification (`--env storage:ser`) are surfaced once grounded against real DB traces?
     - **RQ3 (Sensor Fidelity & Performance)**: Exact agreement with Elle (Clojure) and Porcupine (Go) + wall-clock / memory footprint comparison (single zero-dep Rust binary vs. JVM/Go).
     - **RQ4 (Developer Fix Verification Loop)**: Measuring red (`IMPACTED`) $\to$ green (`IMMUNE`) turnaround when patching application logic against a fixed broken DB trace.

---

## 5. Key Related Work & Citations to Anchor

- **Adya (1999)**: *Weak Consistency: A Generalized Theory and Optimistic Implementations for Distributed Transactions* (PhD Thesis, MIT) — DSG (`G0`, `G1a/b/c`, `G-SI`, `G2-item`).
- **Kleppmann (2014–2017)**: *Hermitage* & *Designing Data-Intensive Applications (DDIA)* — 40-cell isolation anomaly matrix.
- **Cerone, Bernardi & Gotsman (CONCUR 2015 / JACM 2018)**: *A Framework for Transactional Consistency Models with Atomic Visibility* — exact `G-nonadjacent` characterization of SI.
- **Kingsbury & Alvaro (VLDB 2020)**: *Elle: Inferring Isolation Anomalies from Experimental Observations* — `list-append` / `rw-register` inference & Unobserved-Write Tail Rule.
- **Wing & Gong (TOPLAS 1993)** & **Athalye (2017, Porcupine)**: Linearizability checking for concurrent registers/CAS histories.
- **Tan et al. (OSDI 2020, Cobra)** & **Huang et al. (OSDI 2023, PolySI)** & **Biswas & Enea (OOPSLA 2019)**: Exact / SMT-based transactional consistency checking (contrast: heavier solvers vs. our embedded zero-dep linear-time sensor coupled to app verification).
- **Jones (1983) / Pnueli (1985)**: Rely-Guarantee / Assume-Guarantee compositional verification (contrast: static assumptions vs. our *empirically grounded* assumption checking).

---

## 6. Reproducibility Pointers

- **Commits**: `fcedf13` (composable `--env` + 4-lang Port TCKs + initial Elle), `c4416b4` (Tarjan SCC, `G-nonadjacent` SI, Tail Rule, CAS linearizability), `b959a94` (`ground_middleware_assumption` CLI/core wiring).
- **Ablation Snapshots**:
  - [`benchmarks/oss_eval/results/ablation/issue-10.json`](../../benchmarks/oss_eval/results/ablation/issue-10.json)
  - [`benchmarks/oss_eval/results/ablation/issue-10-third-party.json`](../../benchmarks/oss_eval/results/ablation/issue-10-third-party.json)
- **Live Verification Command**:
  ```bash
  cargo test -p ilvm-cli --test issue10_middleware_tck_elle_suite
  python3 benchmarks/oss_eval/issue10_middleware_eval.py
  ```
