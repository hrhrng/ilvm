# ILVM v0.2.3 Open-Source Historical Bug Evaluation (holdout_eval_v023)

- **Repositories**: 6 (aio-libs/aiohttp, modelcontextprotocol/python-sdk, openai/openai-node, rustls/rustls, socketio/socket.io, tower-rs/tower)
- **Total Real Merged PRs**: 14 (Rust=4, TypeScript=4, Python=6)
- **L2/L3 AST+CFG Recall**: **7/14 (50.0%)** (Rust=1/4, TypeScript=1/4, Python=5/6)
- **L1 Lexer Ablation Recall**: 1/14 (7.1%)
- **Localized CFG/Cleanup Fix-Cleared Rate**: 0/4
- **Average Scan Latency**: 12.21 ms/file

| ID | Repo | PR | Lang | Target | Expected | Pre-Fix | Post-Fix | L1 Ablation | Time |
|---|---|---:|---|---|---|---|---|---|---:|
| `rustls-3380` | `rustls/rustls` | #3380 | rust | `CommonState` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | HIT | 5.47ms |
| `rustls-3440` | `rustls/rustls` | #3440 | rust | `Retrieved` | IMPLICIT_FSM | MISS | MISSED | MISS | 14.96ms |
| `tower-874` | `tower-rs/tower` | #874 | rust | `Balance` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | MISSED | MISS | 13.51ms |
| `tower-668` | `tower-rs/tower` | #668 | rust | `ReadyCache` | IMPLICIT_FSM | MISS | MISSED | MISS | 13.87ms |
| `socketio-5540` | `socketio/socket.io` | #5540 | typescript | `Polling` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | MISSED | MISS | 10.65ms |
| `socketio-4971` | `socketio/socket.io` | #4971 | typescript | `Server` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 12.14ms |
| `openai-node-2613` | `openai/openai-node` | #2613 | typescript | `Stream` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | MISSED | MISS | 11.59ms |
| `openai-node-2745` | `openai/openai-node` | #2745 | typescript | `OpenAI` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | MISSED | MISS | 11.96ms |
| `mcp-py-3395` | `modelcontextprotocol/python-sdk` | #3395 | python | `StreamableHTTPServerTransport` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | STILL_PRESENT | MISS | 15.64ms |
| `mcp-py-3188` | `modelcontextprotocol/python-sdk` | #3188 | python | `JSONRPCDispatcher` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | STILL_PRESENT | MISS | 5.31ms |
| `aiohttp-14492` | `aio-libs/aiohttp` | #14492 | python | `StreamWriter` | ASYNC_AWAIT_CANCEL_UNSAFE,EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 12.73ms |
| `aiohttp-14519` | `aio-libs/aiohttp` | #14519 | python | `StreamWriter` | EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM | HIT (EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM) | STILL_PRESENT | MISS | 13.29ms |
| `aiohttp-14552` | `aio-libs/aiohttp` | #14552 | python | `StreamWriter` | EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM | HIT (EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM) | STILL_PRESENT | MISS | 13.64ms |
| `aiohttp-14524` | `aio-libs/aiohttp` | #14524 | python | `Response` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | MISSED | MISS | 16.18ms |
