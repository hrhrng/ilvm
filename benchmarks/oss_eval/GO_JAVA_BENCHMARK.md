# ILVM Go & Java Real-OSS Benchmark & Precision Audit (Issue `#8`)

> **Snapshot**: [`benchmarks/oss_eval/results/ablation/issue-8.json`](results/ablation/issue-8.json)  
> **Harness**: [`benchmarks/oss_eval/go_java_eval.py`](go_java_eval.py)  
> **Manifests**: [`go_java_dev_manifest.json`](go_java_dev_manifest.json) (24 Dev PRs) · [`go_java_holdout_manifest.json`](go_java_holdout_manifest.json) (24 Permanently Blind Hold-Out PRs)  
> **Ablation Switch**: `ILVM_GO_JAVA_V06=0` / `--no-go-java-v06` (`OFF` baseline) vs. `ILVM_GO_JAVA_V06=1` (default `ON`)

---

## 1. Anti-Contamination Protocol & Corpus Design

To audit Go (`tree-sitter-go`) and Java (`tree-sitter-java`) precision, recall, throughput, and parse reliability without overfitting heuristics, we partition **12 widely used Go & Java infrastructure repositories (5,037 production source files)** and **48 real merged bug-fix PRs** into two strictly disjoint splits:

| Split | Go Repositories (3) | Java Repositories (3) | Full-Repo Prod Files | Curated PRs | Source Inspection Policy |
|---|---|---|---:|---:|---|
| **Dev** | `nats-io/nats.go`, `hashicorp/raft`, `quic-go/quic-go` | `brettwooldridge/HikariCP`, `lettuce-io/lettuce-core`, `resilience4j/resilience4j` | **2,212** | **24** (12 Go, 12 Java) | Open for FP root-cause audit & real-runtime verification |
| **Blind Hold-Out** | `redis/go-redis`, `grpc/grpc-go`, `hashicorp/yamux` | `redis/jedis`, `apache/httpcomponents-client`, `eclipse-vertx/vert.x` | **2,825** | **24** (12 Go, 12 Java) | **Permanently black-box**: curated mechanically from PR metadata; ZERO Hold-Out source files read, inspected, or tuned against; evaluated ONLY once on the frozen release binary for aggregate integer counts (`details: []`) |
| **Total** | **6 Go repos** | **6 Java repos** | **5,037** | **48** (24 Go, 24 Java) | **0% repo overlap**, **100% alpha-invariant** (zero user-identifier wordlists) |

---

## 2. Single-Commit Ablation Results (`OFF` vs. `ON`)

### 2.1 Full-Repository Production Sweeps (L1 vs. AST+CFG)

> Note: L1 (`ilvm fsm-scan` without `--ast`) is the legacy Rust-only regex/structural scanner (`L1 = 0` on Go/Java), serving as the baseline proving Go & Java coverage comes entirely from the `tree-sitter-go` / `tree-sitter-java` AST+CFG analyzer (`--ast`).

| Split | Mode | Files | Parse Err | Throughput | L1 | AST Total | Alerts / 100f | `IMPLICIT_FSM` | `ASYMMETRIC_CLEANUP` | `EARLY_RETURN_STATE_TEAR` | `ASYNC_AWAIT_CANCEL_UNSAFE` | `MISSING_TEARDOWN_CLEANUP` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Dev (6 repos)** | `OFF` | 2,212 | **0** | 4,205 f/s | 0 | 203 | 9.18 | 126 | 28 | 41 | 7 | 1 |
| **Dev (6 repos)** | **`ON`** | 2,212 | **0** | 4,075 f/s | 0 | **181** | **8.18** (`-10.8%`) | **113** (`-10.3%`) | **20** (`-28.6%`) | **40** | 7 | 1 |
| **Blind Hold-Out (6 repos)** | `OFF` | 2,825 | **0** | 2,945 f/s | 0 | 397 | 14.05 | 238 | 52 | 91 | 14 | 2 |
| **Blind Hold-Out (6 repos)** | **`ON`** | 2,825 | **0** | **2,994 f/s** | 0 | **349** | **12.35** (`-12.1%`) | **218** (`-8.4%`) | **23** (`-55.8%`) | 91 | 14 | 3 |
| **Combined (12 repos)** | **`ON`** | **5,037** | **0** | **3,389 f/s** | 0 | **530** | **10.52** | **331** | **43** (`-46.3%`) | **131** | **21** | **4** |

#### Per-Repository Breakdown (`OFF → ON`)

| Split | Repository | Lang | Files | Parse Err | AST (`OFF → ON`) | `ASYMMETRIC_CLEANUP` (`OFF → ON`) | Density (`ON`) | Speed (`ON`) |
|---|---|---|---:|---:|---:|---:|---:|---:|
| Dev | `nats-io/nats.go` | Go | 43 | **0** | 36 → 36 | 3 → 3 | 83.72 / 100f | 713 f/s |
| Dev | `hashicorp/raft` | Go | 39 | **0** | 8 → 10 | 1 → 2 | 25.64 / 100f | 1,560 f/s |
| Dev | `quic-go/quic-go` | Go | 210 | **0** | 70 → **66** | 17 → **13** | 31.43 / 100f | 2,306 f/s |
| Dev | `brettwooldridge/HikariCP` | Java | 49 | **0** | 8 → **7** | 0 → **0** | 14.29 / 100f | 2,911 f/s |
| Dev | `lettuce-io/lettuce-core` | Java | 1,139 | **0** | 69 → **55** | 5 → **2** | 4.83 / 100f | 4,518 f/s |
| Dev | `resilience4j/resilience4j` | Java | 732 | **0** | 12 → **7** | 2 → **0** | 0.96 / 100f | 7,505 f/s |
| Blind | `redis/go-redis` | Go | 210 | **0** | 106 → **97** | 11 → **5** (`-54.5%`) | 46.19 / 100f | 1,027 f/s |
| Blind | `grpc/grpc-go` | Go | 585 | **0** | 143 → **127** | 27 → **10** (`-63.0%`) | 21.71 / 100f | 2,529 f/s |
| Blind | `hashicorp/yamux` | Go | 6 | **0** | 9 → 9 | 1 → 1 | 150.00 / 100f | 930 f/s |
| Blind | `redis/jedis` | Java | 562 | **0** | 40 → **30** (`-25.0%`) | 3 → **2** | 5.34 / 100f | 3,351 f/s |
| Blind | `apache/httpcomponents-client` | Java | 663 | **0** | 46 → **39** | 5 → **2** (`-60.0%`) | 5.88 / 100f | 4,604 f/s |
| Blind | `eclipse-vertx/vert.x` | Java | 799 | **0** | 53 → **47** | 5 → **3** (`-40.0%`) | 5.88 / 100f | 4,216 f/s |

**Key generalization takeaway**: The 6 Dev-audited zero-wordlist fixes generalized *stronger* on the permanently unseen Blind Hold-Out (`ASYMMETRIC_CLEANUP` dropped **-55.8%** from 52 → 23, total noise dropped **-12.1%** from 397 → 349, throughput improved from 2,945 → 2,994 f/s) with **0 parse errors** across all 5,037 files.

---

### 2.2 Historical PR Benchmark (48 Merged PRs: L1 / AST / BFS k=2 / CEGAR)

Each PR is evaluated symmetrically at `base_sha` vs. `fix_sha` (single changed file):
- **L1 Recall**: `ilvm fsm-scan <base>` hits target type.
- **AST Recall**: `ilvm fsm-scan --ast <base>` hits target type with expected structural kind.
- **BFS k=2 (`--diff-base`)**: `TP` = `base` vs. `fix` flags blocking regression; `FP` = reversed `fix` vs. `base` flags blocking regression; `Sug` = total `--suggest-invariants` candidates emitted on `fix`.
- **CEGAR (`--verify-repro`)**: `confirmed` / `refuted` / `inconclusive` counts under 15s timeout on standalone single-file PR snapshots.

| Split | Mode | PRs | Parse Err | L1 Recall | AST Recall | BFS k=2 Ext | BFS TP | BFS FP | BFS Specificity | `--suggest-invariants` | CEGAR (conf / ref / inc) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Dev (24 PRs)** | `OFF` | 24 | **0** | 0/24 (0.0%) | 10/24 (41.7%) | 17/24 (70.8%) | 1 | 2 | 88.2% | 36 | 0 / 0 / 23 |
| **Dev (24 PRs)** | **`ON`** | 24 | **0** | 0/24 (0.0%) | **10/24 (41.7%)** (`Δ0`) | 17/24 (70.8%) | 0 | **1** (`-50%`) | **94.1%** (`+5.9 pp`) | 35 | 0 / 0 / 22 |
| **Blind Hold-Out (24 PRs)** | `OFF` | 24 | **0** | 0/24 (0.0%) | 10/24 (41.7%) | 17/24 (70.8%) | 1 | **0** | **100.0%** | 12 | 0 / 0 / 20 |
| **Blind Hold-Out (24 PRs)** | **`ON`** | 24 | **0** | 0/24 (0.0%) | **10/24 (41.7%)** (`Δ0`) | 17/24 (70.8%) | **1** | **0** | **100.0%** | 10 | 0 / 0 / **16** (`-20%`) |

#### Per-Language Breakdown (`ON`)

| Split | Language | PRs | AST Recall | BFS Extractable | BFS TP | BFS FP | BFS Specificity |
|---|---|---:|---:|---:|---:|---:|---:|
| Dev | Go | 12 | 7/12 (58.3%) | 9/12 (75.0%) | 0 | 1* | 88.9% |
| Dev | Java | 12 | 3/12 (25.0%) | 8/12 (66.7%) | 0 | **0** | **100.0%** |
| Blind Hold-Out | Go | 12 | 6/12 (50.0%) | 9/12 (75.0%) | 0 | **0** | **100.0%** |
| Blind Hold-Out | Java | 12 | 4/12 (33.3%) | 8/12 (66.7%) | 1 | **0** | **100.0%** |

> *Notes on honest interpretation of BFS & CEGAR metrics*:
> 1. **Dev BFS `resilience4j-2490` (`OFF`: TP=1, FP=1 → `ON`: TP=0, FP=0)**: In `OFF`, `Semaphore` was misclassified as a teardown `"handle"`, causing symmetric noise in both directions (`refreshLimit()` calling `semaphore.release()` flipped `has_semaphore=false`). Removing synchronization primitives from `"handle"` eliminated the symmetric FP cleanly.
> 2. **Dev BFS remaining 1 FP (`quic-go-6345` `SendStream`)**: `new_violations = []` (0 new BFS violations); the blocking flag came solely from the v0.5 anti-verifier-gaming guard `EFFECT_CHECKPOINT_DROPPED` because the fix PR refactored out an await/checkpoint inside `tryWriteAll`.
> 3. **Why standalone single-file CEGAR `--verify-repro` is `inconclusive` (`0/0/22` Dev, `0/0/16` Blind)**: In the PR harness, each PR fetches only the single modified `.go`/`.java` file into `.cache/` without its surrounding Go module (`go.mod` + sibling files) or Maven/Gradle classpath, so `go test` / `javac` cannot compile an isolated file that references sibling package types. When executed inside a real repository checkout with its native toolchain (Section 4), real-runtime reproduction succeeds deterministically.

---

## 3. Dev Precision Audit & The 6 Zero-Wordlist Structural Fixes

Auditing the `DEV/OFF` alerts on the 6 Dev repositories uncovered **6 strictly structural, 100% alpha-invariant** precision gaps in `crates/ilvm-scan/src/java_ast.rs` and `crates/ilvm-scan/src/go_ast.rs` (all gated behind `ScanOptions::disable_v06_go_java_precision` / `--no-go-java-v06` / `ILVM_GO_JAVA_V06=0`):

1. **Java Synchronization Primitives Excluded from Teardown `"handle"` (`java_ast.rs`)**:
   - *Dev FP cause*: `Lock`, `ReentrantLock`, `ReadWriteLock`, `Semaphore`, and `CountDownLatch` were classified as teardown handles (`resilience4j` `SemaphoreBulkhead` + `SemaphoreBasedRateLimiter`), causing `lock.unlock()` / `semaphore.release()` to look like class teardown and triggering both `ASYMMETRIC_CLEANUP` and symmetric BFS FPs.
   - *Fix*: Match Go (`sync.Mutex`/`sync.RWMutex`/`sync.Cond` already excluded) and exclude Java lock/semaphore/latch primitives from `"handle"`.
2. **Java `catch` Rollback Before Re-Throw (`java_ast.rs`)**:
   - *Dev FP cause*: `resilience4j` `InMemoryRegistryStore.java:84` cleared `entryMap` inside `catch (Throwable t) { if (...) entryMap.remove(...); throw t; }`, which triggered `EARLY_RETURN_STATE_TEAR` because the conditional rollback inside `catch` left `entryMap` in the merged `mutated_so_far` set at `throw t`.
   - *Fix*: Track `early_throws_before_try` and `prev_early_throws`; clearing a field in a `catch` block cancels `early_throw_torn_fields` added in that `catch` (or in the `try` body for broad `Throwable`/`Exception`/`RuntimeException` handlers) without masking any earlier unguarded `throw` before `try`.
3. **32-Bit Non-Counter `atomic_encoded` Precision (`java_ast.rs` & `go_ast.rs`)**:
   - *Dev FP cause*: 64-bit `AtomicLong` timestamps (`HikariCP` `PoolStats.reloadAt`), 64-bit `atomic.Int64` connection counters (`quic-go` `Server.connCount`), and monotonic `incrementAndGet()` / `.Add()` counters (`lettuce-core` `SentinelTopologyRefreshConnections.success`) were flagged as `atomic_encoded` implicit FSMs.
   - *Fix*: Restrict `atomic_encoded` to 32-bit state integers (`AtomicInteger`, `atomic.Int32`, `atomic.Uint32`) mutated via state-assignment primitives (`set`/`compareAndSet`/`Store`/`Swap`/`CompareAndSwap`), excluding pure monotonic counter increments (`incrementAndGet`/`addAndGet`/`.Add()`). Real atomic-encoded FSMs (`PendingPermission.state`, `orderedConsumer.resetInProgress`, `pullSubscription.closed`) remain detected.
4. **Java Fluent Builder Suppression (`java_ast.rs`)**:
   - *Dev FP cause*: `resilience4j` `HedgeConfig.Builder` escaped builder suppression when boolean setters cleared a boolean flag or validated parameters before `return this;`.
   - *Fix*: Recognize any non-constructor method returning `this` of the owning class type without clearing any `collection`/`timer`/`handle` as a fluent builder step.
5. **Go 3-Arg Empty Slice Allocation `make([]T, 0, cap)` & `s[0:0]` (`go_ast.rs`)**:
   - *Dev FP cause*: Idiomatic Go pre-allocated empty slices `make([]*Server, 0, cap)` (`nats.go:2215` `setupServerPool`) and `s.xs = s.xs[0:0]` were treated as populating mutations before early error returns.
   - *Fix*: Recognize `make(T, 0, cap)` (`args.len() == 3` with `args[1] == 0`) and `s[0:0]` in `is_go_clear_rhs`.
6. **Lazy-Init `"option"` Exclusion + Precision Sink-Teardown + 4-Hop Clear Propagation (`go_ast.rs` & `java_ast.rs`)**:
   - *Dev FP cause*: (a) Single-resource helpers (`stopPingTimer`, `UpdateSendWindow`, `suspendTopologyRefresh`, `reconfigurePartitions`) were promoted to class-level teardowns; (b) write-once/lazy-init pointer/reference config fields (`TLSConfig`, `QUICConfig`, `TokenGeneratorKey`, `CircuitBreakerImpl.stateRef`) with `cleared_in.is_empty()` triggered `ASYMMETRIC_CLEANUP`; (c) 1-hop `self_calls` missed 2–3 hop teardown chains (`Stop -> stop -> cleanup`).
   - *Fix*: Run 4-hop fixed-point intra-type clear propagation; require `bulk_clears_collection || multi_field_teardown || tracked_res_count <= 1` for pure sink-teardown promotion; and require `!f.cleared_in.is_empty()` for `"option"` fields in Pass B (`ASYMMETRIC_CLEANUP`).

---

## 4. Real-Runtime Verified Bug Finding (`nats-io/nats.go`)

Following `AGENTS.md` §1 (**Real-Runtime Verification Gate**), we investigated the **#1 highest-ranked AST+CFG finding across all 2,212 Dev files (`signal_score = 84`)** and verified it with a zero-mock real-runtime execution against unmodified `nats-io/nats.go` + real embedded `nats-server 2.15.3`:

- **Finding**: `EARLY_RETURN_STATE_TEAR` (`score=84` at `jetstream/ordered.go:101` `(*orderedConsumer).Consume`, and `score=82` at `jetstream/ordered.go:277` `(*orderedConsumer).Messages`).
- **Root Cause**:
  In `(*orderedConsumer).Consume(handler, opts...)`, `ordered.go` calls `c.reset()` (creating and storing a live non-nil `c.currentConsumer` on the server) and latches `c.consumerType = consumerTypeConsume` **before** validating caller options via `parseConsumeOpts(true, opts...)`. When option validation fails and returns `ErrInvalidOption` (e.g. a negative/invalid pull expiry or invalid option combination), neither `c.currentConsumer` nor `c.consumerType` is rolled back:
  1. The first call fails with `ErrInvalidOption`.
  2. Every subsequent valid `c.Consume(handler)` call fails permanently with `ErrOrderedConsumerConcurrentRequests` (`nats: cannot run concurrent processing using ordered consumer`) because `c.currentConsumer != nil`.
  3. Every subsequent valid `c.Fetch(1)` call fails permanently with `ErrOrderConsumerUsedAsConsume` because `c.consumerType` remains latched to `consumerTypeConsume`.
- **Real-Runtime Execution (Zero Mocks)**:
  - Executed inside unmodified `benchmarks/oss_eval/repos/go_java_dev/nats_go` using `nats.go`'s native test harness (`go_test.mod`, real embedded `nats-server 2.15.3`):
    ```bash
    TESTER_NATS_URL= go test -modfile=go_test.mod -tags=internal_testing -p=1 -count=1 -v \
      -run TestReproOrderedConsumerConsumeInvalidOptionTear ./jetstream/test
    ```
  - **Result**: `PASS` in `0.507s` — confirmed all three public-API failure steps against a live JetStream stream on real `nats-server 2.15.3`:
    1. `oc.Consume(handler, jetstream.PullExpiry(-time.Second))` → returned `ErrInvalidOption`.
    2. Subsequent valid `oc.Consume(handler)` → permanently failed with `ErrOrderedConsumerConcurrentRequests`.
    3. Subsequent valid `oc.Fetch(1)` → permanently failed with `ErrOrderConsumerUsedAsConsume`.
  - Temporary test file was deleted immediately after verification so the cloned repository stays clean. No upstream Issue/PR was filed automatically.

> **Honest Status Labeling (`AGENTS.md` §1.4)**: All other AST+CFG findings across Dev and Blind Hold-Out repositories that have not been individually executed in a real runtime remain **"Candidate / Unverified (static analysis only)"**.

---

## 5. Reproducing This Benchmark

```bash
# 1. Build the release binary
cargo build --release -p ilvm-cli

# 2. Run Dev-only OFF vs ON ablation (clones only the 6 Dev repos)
python3 benchmarks/oss_eval/go_java_eval.py \
  --ilvm-bin target/release/ilvm \
  --split dev --mode ablation

# 3. Run full Dev + black-box Blind Hold-Out OFF vs ON ablation snapshot
python3 benchmarks/oss_eval/go_java_eval.py \
  --ilvm-bin target/release/ilvm \
  --split all --mode ablation \
  --out benchmarks/oss_eval/results/ablation/issue-8.json
```
