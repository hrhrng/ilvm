# ILVM v0.2.2 Open-Source Historical Bug Evaluation (Pure Data-Flow & Path-Sensitive CFG)

- **Repositories**: 13 (hyperium/h2, hyperium/hyper, langchain-ai/langchainjs, libp2p/rust-libp2p, microsoft/playwright, modelcontextprotocol/typescript-sdk, nodejs/undici, openai/codex, quinn-rs/quinn, redis/node-redis, temporalio/sdk-rust, temporalio/sdk-typescript, tokio-rs/tokio)
- **Total Real Merged PRs**: 25 (Rust=15, TypeScript=10)
- **L2/L3 AST+CFG Recall**: **20/25 (80.0%)** (Rust=13/15, TypeScript=7/10)
- **L1 Lexer Ablation Recall**: 3/25 (12.0%)
- **Localized CFG/Cleanup Fix-Cleared Rate**: 2/7
- **Average Scan Latency**: 3.47 ms/file

| ID | Repo | PR | Lang | Target | Expected | Pre-Fix | Post-Fix | L1 Ablation | Time |
|---|---|---:|---|---|---|---|---|---|---:|
| `quinn-2857` | `quinn-rs/quinn` | #2857 | rust | `ConnectionDriver::poll` | EARLY_RETURN_STATE_TEAR | HIT (EARLY_RETURN_STATE_TEAR) | CLEARED | MISS | 4.77ms |
| `quinn-2989` | `quinn-rs/quinn` | #2989 | rust | `State` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | STILL_PRESENT | HIT | 4.35ms |
| `quinn-3023` | `quinn-rs/quinn` | #3023 | rust | `Connection` | EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM | HIT (EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM) | STILL_PRESENT | MISS | 8.82ms |
| `tokio-8556` | `tokio-rs/tokio` | #8556 | rust | `TreeNode` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 2.71ms |
| `tokio-8558` | `tokio-rs/tokio` | #8558 | rust | `Shared` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 4.17ms |
| `tokio-8529` | `tokio-rs/tokio` | #8529 | rust | `Semaphore` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 3.46ms |
| `h2-1002` | `hyperium/h2` | #1002 | rust | `Recv` | EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM | HIT (EARLY_RETURN_STATE_TEAR) | STILL_PRESENT | MISS | 3.9ms |
| `hyper-4275` | `hyperium/hyper` | #4275 | rust | `ClientTask` | IMPLICIT_FSM | MISS | MISSED | MISS | 3.31ms |
| `hyper-4222` | `hyperium/hyper` | #4222 | rust | `Dispatcher` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 3.12ms |
| `hyper-4292` | `hyperium/hyper` | #4292 | rust | `State` | IMPLICIT_FSM | MISS | MISSED | HIT | 3.92ms |
| `libp2p-6714` | `libp2p/rust-libp2p` | #6714 | rust | `Behaviour` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | STILL_PRESENT | MISS | 8.08ms |
| `libp2p-6710` | `libp2p/rust-libp2p` | #6710 | rust | `PeerScore` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 3.64ms |
| `temporal-rust-1538` | `temporalio/sdk-rust` | #1538 | rust | `WorkerActivityTasks` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 3.76ms |
| `codex-64833` | `openai/codex` | #64833 | rust | `UnifiedExecProcess` | ASYNC_AWAIT_CANCEL_UNSAFE,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | HIT | 2.97ms |
| `codex-63351` | `openai/codex` | #63351 | rust | `RemoteAppServerClient` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP) | CLEARED | MISS | 3.46ms |
| `mcp-ts-2547` | `modelcontextprotocol/typescript-sdk` | #2547 | typescript | `WebStandardStreamableHTTPServerTransport` | ASYMMETRIC_CLEANUP,EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM) | STILL_PRESENT | MISS | 2.51ms |
| `mcp-ts-2642` | `modelcontextprotocol/typescript-sdk` | #2642 | typescript | `Client` | ASYMMETRIC_CLEANUP,ASYNC_AWAIT_CANCEL_UNSAFE,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 2.48ms |
| `mcp-ts-2494` | `modelcontextprotocol/typescript-sdk` | #2494 | typescript | `StdioServerTransport` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 2.12ms |
| `temporal-ts-2543` | `temporalio/sdk-typescript` | #2543 | typescript | `Worker` | ASYNC_AWAIT_CANCEL_UNSAFE,EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM | MISS | MISSED | MISS | 2.35ms |
| `redis-3691` | `redis/node-redis` | #3691 | typescript | `RedisSocket` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 2.23ms |
| `redis-3524` | `redis/node-redis` | #3524 | typescript | `RedisClient` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 2.54ms |
| `playwright-44456` | `microsoft/playwright` | #44456 | typescript | `HarTracer` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 2.09ms |
| `playwright-44241` | `microsoft/playwright` | #44241 | typescript | `ServerRegistry` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 2.07ms |
| `langchain-11744` | `langchain-ai/langchainjs` | #11744 | typescript | `MultiServerMCPClient` | ASYMMETRIC_CLEANUP,ASYNC_AWAIT_CANCEL_UNSAFE,IMPLICIT_FSM | MISS | MISSED | MISS | 2.01ms |
| `undici-6211` | `nodejs/undici` | #6211 | typescript | `Agent` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | MISSED | MISS | 1.88ms |
