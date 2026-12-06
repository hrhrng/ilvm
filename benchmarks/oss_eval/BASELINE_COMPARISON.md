# Baseline Comparison on Frozen 25-PR Open-Source Corpus (13 Repositories)

| Tool / Configuration | Languages | Wordlists | Overall Recall (25 PRs) | Rust (15 PRs) | TS/JS (10 PRs) |
|---|---|---:|---:|---:|---:|
| `clippy::struct_excessive_bools` (Rust pedantic) | Rust only | N/A | `2/25` (**8.0%**) | `2/15` (13.3%) | N/A (0/10) |
| Syntactic Pattern Baseline (`semgrep_baseline.yml`) | Rust + TS | Patterns | `2/25` (**8.0%**) | `2/15` (13.3%) | `0/10` (0.0%) |
| `ilvm` L1 Lexer Ablation (`fsm-scan`) | Rust only | Yes | `3/25` (**12.0%**) | `3/15` (20.0%) | N/A (0/10) |
| **`ilvm v0.2.2` Pure Data-Flow + Path-Sensitive CFG** | **Rust + TS/JS** | **0 words** | **`20/25` (80.0%)** | **`13/15` (86.7%)** | **`7/10` (70.0%)** |

## Per-PR Breakdown

| ID | Repo | Lang | Target | Clippy Bools | Semgrep Patterns | ILVM L1 Lexer | ILVM v0.2.2 Pure |
|---|---|---|---|---|---|---|---|
| `quinn-2857` | `quinn-rs/quinn` | rust | `ConnectionDriver` | MISS (0 plain bools < 4) | HIT (Future::poll ?) | MISS | HIT (EARLY_RETURN_STATE_TEAR) |
| `quinn-2989` | `quinn-rs/quinn` | rust | `State` | MISS (2 plain bools < 4) | MISS | HIT | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) |
| `quinn-3023` | `quinn-rs/quinn` | rust | `Connection` | HIT (10 plain bools) | MISS | MISS | HIT (EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM) |
| `tokio-8556` | `tokio-rs/tokio` | rust | `TreeNode` | MISS (0 plain bools < 4) | MISS | MISS | HIT (IMPLICIT_FSM) |
| `tokio-8558` | `tokio-rs/tokio` | rust | `Shared` | MISS (0 plain bools < 4) | MISS | MISS | HIT (IMPLICIT_FSM) |
| `tokio-8529` | `tokio-rs/tokio` | rust | `Semaphore` | MISS (0 plain bools < 4) | MISS | MISS | HIT (IMPLICIT_FSM) |
| `h2-1002` | `hyperium/h2` | rust | `Recv` | MISS (2 plain bools < 4) | MISS | MISS | HIT (EARLY_RETURN_STATE_TEAR) |
| `hyper-4275` | `hyperium/hyper` | rust | `ClientTask` | MISS (0 plain bools < 4) | HIT (Future::poll ?) | MISS | MISS |
| `hyper-4222` | `hyperium/hyper` | rust | `Dispatcher` | MISS (1 plain bools < 4) | MISS | MISS | HIT (IMPLICIT_FSM) |
| `hyper-4292` | `hyperium/hyper` | rust | `State` | HIT (9 plain bools) | MISS | HIT | MISS |
| `libp2p-6714` | `libp2p/rust-libp2p` | rust | `Behaviour` | MISS (0 plain bools < 4) | MISS | MISS | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) |
| `libp2p-6710` | `libp2p/rust-libp2p` | rust | `PeerScore` | MISS (0 plain bools < 4) | MISS | MISS | HIT (IMPLICIT_FSM) |
| `temporal-rust-1538` | `temporalio/sdk-rust` | rust | `WorkerActivityTasks` | MISS (0 plain bools < 4) | MISS | MISS | HIT (IMPLICIT_FSM) |
| `codex-64833` | `openai/codex` | rust | `UnifiedExecProcess` | MISS (0 plain bools < 4) | MISS | HIT | HIT (IMPLICIT_FSM) |
| `codex-63351` | `openai/codex` | rust | `RemoteAppServerClient` | MISS (0 plain bools < 4) | MISS | MISS | HIT (ASYMMETRIC_CLEANUP) |
| `mcp-ts-2547` | `modelcontextprotocol/typescript-sdk` | typescript | `WebStandardStreamableHTTPServerTransport` | N/A (Rust-only) | MISS | MISS | HIT (ASYMMETRIC_CLEANUP,EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM) |
| `mcp-ts-2642` | `modelcontextprotocol/typescript-sdk` | typescript | `Client` | N/A (Rust-only) | MISS | MISS | HIT (IMPLICIT_FSM) |
| `mcp-ts-2494` | `modelcontextprotocol/typescript-sdk` | typescript | `StdioServerTransport` | N/A (Rust-only) | MISS | MISS | HIT (IMPLICIT_FSM) |
| `temporal-ts-2543` | `temporalio/sdk-typescript` | typescript | `Worker` | N/A (Rust-only) | MISS | MISS | MISS |
| `redis-3691` | `redis/node-redis` | typescript | `RedisSocket` | N/A (Rust-only) | MISS | MISS | HIT (IMPLICIT_FSM) |
| `redis-3524` | `redis/node-redis` | typescript | `RedisClient` | N/A (Rust-only) | MISS | MISS | HIT (IMPLICIT_FSM) |
| `playwright-44456` | `microsoft/playwright` | typescript | `HarTracer` | N/A (Rust-only) | MISS | MISS | HIT (IMPLICIT_FSM) |
| `playwright-44241` | `microsoft/playwright` | typescript | `ServerRegistry` | N/A (Rust-only) | MISS | MISS | HIT (IMPLICIT_FSM) |
| `langchain-11744` | `langchain-ai/langchainjs` | typescript | `MultiServerMCPClient` | N/A (Rust-only) | MISS | MISS | MISS |
| `undici-6211` | `nodejs/undici` | typescript | `Agent` | N/A (Rust-only) | MISS | MISS | MISS |

## Live `cargo clippy 0.1.100` Verification on `hyperium/h2`

Running `cargo clippy --lib -- -W clippy::struct_excessive_bools` directly on `hyperium/h2` (56 Rust files):
- **`cargo clippy`**: **6,420 ms** (requires compiling dependency graph) → **1 warning** (`Stream` in `src/proto/streams/stream.rs`), **0 warnings** on `GoAway`, `PingPong`, `Recv::apply_local_settings` (PR #1002 target), or `Send::apply_remote_settings`.
- **`ilvm v0.2.2`**: **40.7 ms** (**158× faster**, zero build/cargo setup) → catches `GoAway`, `PingPong`, `Recv::apply_local_settings`, and `Send::apply_remote_settings`.

