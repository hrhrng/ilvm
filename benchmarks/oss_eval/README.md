# ILVM Open-Source Evaluation Benchmark (`benchmarks/oss_eval`)

Reproducible evaluation harness for `ilvm fsm-scan --ast` across real-world Rust and TypeScript/JavaScript repositories.

## 1. Anti-Cherry-Picking Ground-Truth Protocol

- Every entry in [`manifest.json`](manifest.json) is a **real merged bug-fix PR** from a high-star open-source repository.
- Exact pre-fix (`base_sha = merge_commit.parents[0]`) and post-fix (`fix_sha = merge_commit`) SHAs and target types/methods are extracted directly from the PR git diff **prior to running `ilvm`**.
- The 25-PR corpus spans **13 repositories** across **11 domains** (`quic_transport`, `async_runtime`, `http2_transport`, `http_engine`, `p2p_gossip`, `distributed_workflow`, `ai_agent_runtime`, `mcp_protocol`, `redis_client`, `browser_automation`, `ai_agent_sdk`, `http_client`).

## 2. Reproducing the Results

```bash
# Run the 25-PR historical pre-fix/post-fix recall + L1 lexer ablation benchmark
python3 benchmarks/oss_eval/fetch_and_eval.py eval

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

## 4. Detailed Audit & Comparison Reports

- **[`BASELINE_COMPARISON.md`](BASELINE_COMPARISON.md)** — Apples-to-apples 25-PR comparison against `clippy::struct_excessive_bools` (8.0%), syntactic Semgrep patterns (8.0%), and `ilvm` L1 lexer ablation (12.0%) vs `ilvm v0.2.2` pure data-flow (80.0%), plus live `cargo clippy 0.1.100` timing on `hyperium/h2` (158× speedup).
- **[`PRECISION_AUDIT.md`](PRECISION_AUDIT.md)** — Manual source-code precision audit across all 8 repositories: **79.2% (`19/24`)** stratified `IMPLICIT_FSM` precision and exhaustive 48-item CFG/Cleanup audit with FP root-cause taxonomy.
- **[`ZERO_DAY_CANDIDATES.md`](ZERO_DAY_CANDIDATES.md)** — 5 confirmed live upstream bugs on `main` across 4 major repositories (`modelcontextprotocol/typescript-sdk` ×2, `libp2p/rust-libp2p`, `redis/node-redis`, `temporalio/sdk-typescript`).

