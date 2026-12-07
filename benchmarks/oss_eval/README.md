# ILVM Open-Source Evaluation Benchmark (`benchmarks/oss_eval`)

Reproducible evaluation harness for `ilvm fsm-scan --ast` across real-world **Rust, TypeScript/JavaScript, and Python 3** repositories.

## 1. Anti-Cherry-Picking & Anti-Overfitting Protocol

- **Dev Set** ([`manifest.json`](manifest.json)): 25 real merged bug-fix PRs across **13 repositories** (Rust + TypeScript) used during `v0.2.1` → `v0.2.2` design.
- **Validation-1** *(former Hold-Out-1)* ([`holdout_manifest.json`](holdout_manifest.json)): **14 real merged PRs** + **7 repositories** (`rustls`, `tower`, `socket.io`, `openai-node`, `mcp/python-sdk`, `httpx`, `aiohttp`) evaluated blind on `v0.2.3`, then reclassified as Validation-1 once inspected for `v0.2.4`.
- **Unseen Hold-Out Set 2** ([`holdout2_manifest.json`](holdout2_manifest.json)): **15 real merged PRs** + **7 never-inspected repositories** (`nats-io/nats.rs`, `seanmonstar/reqwest`, `grpc/grpc-node`, `trpc/trpc`, `urllib3/urllib3`, `Kludex/uvicorn`, `python-websockets/websockets`) spanning **Rust, TypeScript, and Python 3**. Source code is **never inspected** so Hold-Out Set 2 remains permanently uncontaminated across future releases (`60.0%` = `9/15` vs `0.0%` L1 Lexer on frozen `v0.2.4`, `5,858 files/s` across 1,325 prod files with 0 parse errors).
- Exact pre-fix (`base_sha = merge_commit.parents[0]`) and post-fix (`fix_sha = merge_commit`) SHAs and target types/methods are extracted strictly from PR git diffs **prior to running `ilvm`**.

## 2. Reproducing the Results

```bash
# Run the 25-PR Dev benchmark (L2/L3 AST+CFG + L1 lexer ablation)
python3 benchmarks/oss_eval/fetch_and_eval.py eval

# Run the 14-PR Unseen Hold-Out Blind benchmark (Rust + TS + Python)
python3 benchmarks/oss_eval/fetch_and_eval.py eval \
  --manifest benchmarks/oss_eval/holdout_manifest.json \
  --out-prefix holdout_eval_v023

# Audit an entire checked-out open-source repository
python3 benchmarks/oss_eval/fetch_and_eval.py audit-repo /path/to/repo --name owner/repo
```

## 3. Summary Results (`v0.2.2` — Zero-Wordlist Alpha-Invariant Pure Data-Flow + Path-Sensitive CFG)

### 3.1 Controlled Ablation on Frozen 25-PR Corpus (13 Repositories)

| Analyzer Configuration | User-Identifier Wordlists | Alpha-Invariant | Recall (25 PRs) | Rust (15 PRs) | TS/JS (10 PRs) | Avg Latency |
|---|---:|---:|---:|---:|---:|---:|
| L1 Lexer Ablation (`ilvm fsm-scan`) | Yes | No | `3/25` (12.0%) | 3/15 (20.0%) | 0/10 (0.0%) | — |
| `v0.2.1` AST+CFG (initial blind run) | ~150 words | No | `14/25` (56.0%) | 8/15 (53.3%) | 6/10 (60.0%) | 6.52 ms/file |
| `v0.2.2-heur` AST+CFG (with wordlists) | ~150 words | No | `21/25` (84.0%) | 13/15 (86.7%) | 8/10 (80.0%) | 6.00 ms/file |
| **`v0.2.2` Pure Data-Flow + Path-Sensitive CFG** | **0 words** | **Yes** | **`20/25` (80.0%)** | **13/15 (86.7%)** | **7/10 (70.0%)** | **3.47 ms/file** |

- Detailed per-PR results: [`results/latest_eval.md`](results/latest_eval.md) and [`results/latest_eval.json`](results/latest_eval.json).
- Verified fix-cleared localized bugs: `quinn-rs/quinn#2857` (`ConnectionDriver::poll` `EARLY_RETURN_STATE_TEAR`) and `openai/codex#63351` (`RemoteAppServerClient` `ASYMMETRIC_CLEANUP` detaching `JoinHandle`).

### 3.2 Full-Repository Throughput & Alert Density (8 Iconic Repos, 2,482 Production Files)

| Repository | Lang | Prod Files | Parse Errors | Time | Throughput | Findings (HIGH) | Density |
|---|---|---:|---:|---:|---:|---:|---:|
| `quinn-rs/quinn` | Rust | 89 | 0 | 67.6 ms | 1,316 files/s | 22 | 0.25/file |
| `hyperium/h2` | Rust | 56 | 0 | 40.7 ms | 1,377 files/s | 6 | 0.11/file |
| `hyperium/hyper` | Rust | 64 | 0 | 36.5 ms | 1,753 files/s | 4 | 0.06/file |
| `tokio-rs/tokio` | Rust | 469 | 0 | 163.2 ms | 2,873 files/s | 29 | 0.06/file |
| `libp2p/rust-libp2p` | Rust | 369 | 0 | 158.1 ms | 2,334 files/s | 59 | 0.16/file |
| `modelcontextprotocol/typescript-sdk` | TS | 296 | 0 | 41.4 ms | 7,152 files/s | 21 | 0.07/file |
| `redis/node-redis` | TS | 788 | 0 | 86.7 ms | 9,087 files/s | 16 | 0.02/file |
| `temporalio/sdk-typescript` | TS+Rust | 351 | 1 | 51.8 ms | 6,782 files/s | 12 | 0.03/file |
| **Total** | **Rust + TS** | **2,482** | **1** | **0.65 s** | **3,842 files/s** | **169** | **0.068/file** |

## 4. Detailed Audit, Hold-Out & Comparison Reports

- **[`AGENT_LOOP_BENCHMARK.md`](AGENT_LOOP_BENCHMARK.md)** & **[`agent_loop_eval.py`](agent_loop_eval.py)** — Hardened zero-wordlist **`FAULT_BROKEN_INVARIANT`** Happy-Path Self-Consistency Oracle (`4/44 = 9.1%` 54-PR `--diff-base` recall at `97.7%` specificity & `80.0%` precision, `0` new FPs on Blind Hold-Out-2), **Agent Closed-Loop Benchmark** (`--suggest-invariants` SF liveness + safety 1-line lock lifting 5-language real-OSS regression recall `20.0% → 35.0% → 55.0% → 90.0%` at `100.0%` specificity & `100.0%` precision, `17/20` auto-mined verbatim), and **Algebraic ADT Implicit-State Folding** (`ADT_BUNDLE` / `ADT_NEST` / `ADT_MUTEX_ENUM` / `ADT_LIFECYCLE_ENUM` verified on unmodified `mcp-py`, `hyper`, `quinn`, `aiohttp`, `node-redis`).
- **[`CODEQL_AND_FSM_CHECK_BENCHMARK.md`](CODEQL_AND_FSM_CHECK_BENCHMARK.md)** — **8-repo Head-to-Head vs. CodeQL 2.27.6 (`ilvm-ql`)** (`15/17 = 88.2%` vs. `14/17 = 82.4%` at **413× speedup**, `0.91 s` vs. `375.1 s`, 46% less prod noise), **6-class live impure `ilvm fsm-check` benchmark** (`24–86 ms`, zero TLA+), **Tier 2.8 live 3-language concrete CEGAR / Zero-`Clone` Replay**, and **`v0.3.0` 3-split 54-PR + 15-repo `k=1` vs. `k=2` validation** (`42/54 = 77.8%` combined recall, `-90.6%` `LIVELOCK_TRAP` noise, `+60` concurrent race traces, Fail-Closed `[CEGAR-INCONCLUSIVE]` diagnostics).
- **[`HOLDOUT_EVALUATION.md`](HOLDOUT_EVALUATION.md)** — Strictly frozen **Unseen Hold-Out Blind Evaluation** across **7 brand-new repos & 3 languages (Rust, TypeScript, Python)**: `7/14 (50.0%)` overall PR recall (**Python zero-shot blind `5/6 = 83.3%`**, `7.0×` over L1 Lexer), **90.9% (`20/22`)** stratified unseen `IMPLICIT_FSM` precision (**0/113 files** FP on `tower-rs/tower`), Sink-Teardown `-50.0%` Dev `ASYMMETRIC_CLEANUP` FP reduction (`26 → 13`), and honest breakdown of remaining scope boundaries.
- **[`ZERO_DAY_CANDIDATES.md`](ZERO_DAY_CANDIDATES.md)** & **[`pocs/`](pocs/)** — **4 strict zero-mock E2E-reproduced live production bugs** aligned with explicit upstream design intent (3 Unseen Hold-Out in `modelcontextprotocol/python-sdk` & `socketio/socket.io`; 1 Dev Set in `modelcontextprotocol/typescript-sdk`), plus transparent audit notes on downgraded/refuted candidates.
- **[`BASELINE_COMPARISON.md`](BASELINE_COMPARISON.md)** — Apples-to-apples 25-PR comparison against `clippy::struct_excessive_bools` (8.0%), syntactic Semgrep patterns (8.0%), and `ilvm` L1 lexer ablation (12.0%) vs `ilvm v0.2.2` pure data-flow (80.0%), plus live `cargo clippy 0.1.100` timing on `hyperium/h2` (158× speedup).
- **[`PRECISION_AUDIT.md`](PRECISION_AUDIT.md)** — Manual source-code precision audit across all 8 Dev repositories (`79.2%` stratified `IMPLICIT_FSM` precision and exhaustive 48-item CFG/Cleanup audit).

