# ILVM v0.2.3 Open-Source Historical Bug Evaluation (val1_eval_v024)

- **Repositories**: 6 (aio-libs/aiohttp, modelcontextprotocol/python-sdk, openai/openai-node, rustls/rustls, socketio/socket.io, tower-rs/tower)
- **Total Real Merged PRs**: 14 (Rust=4, TypeScript=4, Python=6)
- **L2/L3 AST+CFG Recall**: **9/14 (64.3%)** (Rust=1/4, TypeScript=2/4, Python=6/6)
- **L1 Lexer Ablation Recall**: 1/14 (7.1%)
- **Localized CFG/Cleanup Fix-Cleared Rate**: 0/6
- **Average Scan Latency**: 2.74 ms/file

| ID | Repo | PR | Lang | Target | Expected | Pre-Fix | Post-Fix | L1 Ablation | Time |
|---|---|---:|---|---|---|---|---|---|---:|
| `rustls-3380` | `rustls/rustls` | #3380 | rust | `CommonState` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | HIT | 4.22ms |
| `rustls-3440` | `rustls/rustls` | #3440 | rust | `Retrieved` | IMPLICIT_FSM | MISS | MISSED | MISS | 3.04ms |
| `tower-874` | `tower-rs/tower` | #874 | rust | `Balance` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | MISSED | MISS | 2.65ms |
| `tower-668` | `tower-rs/tower` | #668 | rust | `ReadyCache` | IMPLICIT_FSM | MISS | MISSED | MISS | 2.6ms |
| `socketio-5540` | `socketio/socket.io` | #5540 | typescript | `Polling` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP) | STILL_PRESENT | MISS | 2.02ms |
| `socketio-4971` | `socketio/socket.io` | #4971 | typescript | `Server` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 2.04ms |
| `openai-node-2613` | `openai/openai-node` | #2613 | typescript | `Stream` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | MISSED | MISS | 1.79ms |
| `openai-node-2745` | `openai/openai-node` | #2745 | typescript | `OpenAI` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | MISSED | MISS | 2.11ms |
| `mcp-py-3395` | `modelcontextprotocol/python-sdk` | #3395 | python | `StreamableHTTPServerTransport` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | STILL_PRESENT | MISS | 3.87ms |
| `mcp-py-3188` | `modelcontextprotocol/python-sdk` | #3188 | python | `JSONRPCDispatcher` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | STILL_PRESENT | MISS | 3.17ms |
| `aiohttp-14492` | `aio-libs/aiohttp` | #14492 | python | `StreamWriter` | ASYNC_AWAIT_CANCEL_UNSAFE,EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 2.52ms |
| `aiohttp-14519` | `aio-libs/aiohttp` | #14519 | python | `StreamWriter` | EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM | HIT (EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM) | STILL_PRESENT | MISS | 2.33ms |
| `aiohttp-14552` | `aio-libs/aiohttp` | #14552 | python | `StreamWriter` | EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM | HIT (EARLY_RETURN_STATE_TEAR,IMPLICIT_FSM) | STILL_PRESENT | MISS | 2.59ms |
| `aiohttp-14524` | `aio-libs/aiohttp` | #14524 | python | `Response` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | STILL_PRESENT | MISS | 3.36ms |
