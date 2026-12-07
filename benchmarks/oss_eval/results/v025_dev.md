# ILVM v0.2.5 Open-Source Historical Bug Evaluation (v025_dev)

- **Repositories**: 13 (hyperium/h2, hyperium/hyper, langchain-ai/langchainjs, libp2p/rust-libp2p, microsoft/playwright, modelcontextprotocol/typescript-sdk, nodejs/undici, openai/codex, quinn-rs/quinn, redis/node-redis, temporalio/sdk-rust, temporalio/sdk-typescript, tokio-rs/tokio)
- **Denominator (Total Real Merged Bug-Fix PRs)**: 25 (Rust=15, TypeScript=10, Python=0)
- **Tier 1 — Class Radar Recall (`IMPLICIT_FSM` + CFG)**: **20/25 (80.0%)** (Rust=13/15, TypeScript=7/10, Python=0/0)
- **Tier 2 — Localized CFG/Cleanup Recall (excl. `IMPLICIT_FSM`)**: **6/25 (24.0%)**
- **Tier 3 — Causal PR-Diff Overlap Recall**: field-exact **3/25 (12.0%)** | field-or-line **4/25 (16.0%)**
- **Tier 4 — Field-Level Fix-Cleared Recall**: **3/25 (12.0%)** (whole-alert cleared: 2/6)
- **L1 Lexer Ablation Recall**: 3/25 (12.0%)
- **Average Scan Latency**: 3.67 ms/file

| ID | Repo | PR | Lang | Target | Expected | Pre-Fix | Causal Diff | Post-Fix | L1 | Time |
|---|---|---:|---|---|---|---|---|---|---|---|
| `quinn-2857` | `quinn-rs/quinn` | #2857 | rust | `ConnectionDriver::poll` | EARLY_RETURN_STATE_TEAR | HIT (EARLY_RETURN_STATE_TEAR) | CLEARED (drive_transmit) | CLEARED | MISS | 5.25ms |
| `quinn-2989` | `quinn-rs/quinn` | #2989 | rust | `State` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | UNRELATED | STILL_PRESENT | HIT | 4.65ms |
| `quinn-3023` | `quinn-rs/quinn` | #3023 | rust | `Connection` | EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM | HIT (EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM) | UNRELATED | STILL_PRESENT | MISS | 9.07ms |
| `tokio-8556` | `tokio-rs/tokio` | #8556 | rust | `TreeNode` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 2.95ms |
| `tokio-8558` | `tokio-rs/tokio` | #8558 | rust | `Shared` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 4.38ms |
| `tokio-8529` | `tokio-rs/tokio` | #8529 | rust | `Semaphore` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 3.4ms |
| `h2-1002` | `hyperium/h2` | #1002 | rust | `Recv` | EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM | HIT (EARLY_RETURN_STATE_TEAR) | LINE_NEAR | STILL_PRESENT | MISS | 3.71ms |
| `hyper-4275` | `hyperium/hyper` | #4275 | rust | `ClientTask` | IMPLICIT_FSM | MISS | - | MISSED | MISS | 3.7ms |
| `hyper-4222` | `hyperium/hyper` | #4222 | rust | `Dispatcher` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 3.39ms |
| `hyper-4292` | `hyperium/hyper` | #4292 | rust | `State` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | HIT | 4.6ms |
| `libp2p-6714` | `libp2p/rust-libp2p` | #6714 | rust | `Behaviour` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 7.9ms |
| `libp2p-6710` | `libp2p/rust-libp2p` | #6710 | rust | `PeerScore` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | - | MISSED | MISS | 3.83ms |
| `temporal-rust-1538` | `temporalio/sdk-rust` | #1538 | rust | `WorkerActivityTasks` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 4.02ms |
| `codex-64833` | `openai/codex` | #64833 | rust | `UnifiedExecProcess` | ASYNC_AWAIT_CANCEL_UNSAFE,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | HIT | 3.58ms |
| `codex-63351` | `openai/codex` | #63351 | rust | `RemoteAppServerClient` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP) | CLEARED (worker_handle) | CLEARED | MISS | 3.48ms |
| `mcp-ts-2547` | `modelcontextprotocol/typescript-sdk` | #2547 | typescript | `WebStandardStreamableHTTPServerTransport` | ASYMMETRIC_CLEANUP,EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM) | CLEARED (_requestResponseMap) | PARTIAL_CLEARED | MISS | 2.26ms |
| `mcp-ts-2642` | `modelcontextprotocol/typescript-sdk` | #2642 | typescript | `Client` | ASYMMETRIC_CLEANUP,ASYNC_AWAIT_CANCEL_UNSAFE,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 2.67ms |
| `mcp-ts-2494` | `modelcontextprotocol/typescript-sdk` | #2494 | typescript | `StdioServerTransport` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 2.09ms |
| `temporal-ts-2543` | `temporalio/sdk-typescript` | #2543 | typescript | `Worker` | ASYNC_AWAIT_CANCEL_UNSAFE,EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM | MISS | - | MISSED | MISS | 2.64ms |
| `redis-3691` | `redis/node-redis` | #3691 | typescript | `RedisSocket` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 2.32ms |
| `redis-3524` | `redis/node-redis` | #3524 | typescript | `RedisClient` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 2.69ms |
| `playwright-44456` | `microsoft/playwright` | #44456 | typescript | `HarTracer` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 2.63ms |
| `playwright-44241` | `microsoft/playwright` | #44241 | typescript | `ServerRegistry` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 2.27ms |
| `langchain-11744` | `langchain-ai/langchainjs` | #11744 | typescript | `MultiServerMCPClient` | ASYMMETRIC_CLEANUP,ASYNC_AWAIT_CANCEL_UNSAFE,IMPLICIT_FSM | MISS | - | MISSED | MISS | 2.34ms |
| `undici-6211` | `nodejs/undici` | #6211 | typescript | `Agent` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | - | MISSED | MISS | 1.96ms |
