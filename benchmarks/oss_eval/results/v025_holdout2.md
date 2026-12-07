# ILVM v0.2.5 Open-Source Historical Bug Evaluation (v025_holdout2)

- **Repositories**: 7 (Kludex/uvicorn, grpc/grpc-node, nats-io/nats.rs, python-websockets/websockets, seanmonstar/reqwest, trpc/trpc, urllib3/urllib3)
- **Total Real Merged PRs**: 15 (Rust=4, TypeScript=5, Python=6)
- **L2/L3 AST+CFG Recall**: **9/15 (60.0%)** (Rust=0/4, TypeScript=4/5, Python=5/6)
- **L1 Lexer Ablation Recall**: 0/15 (0.0%)
- **Localized CFG/Cleanup Fix-Cleared Rate**: 1/5
- **Average Scan Latency**: 3.24 ms/file

| ID | Repo | PR | Lang | Target | Expected | Pre-Fix | Post-Fix | L1 Ablation | Time |
|---|---|---:|---|---|---|---|---|---|---:|
| `nats-1641` | `nats-io/nats.rs` | #1641 | rust | `Subscription` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | MISSED | MISS | 6.02ms |
| `nats-1608` | `nats-io/nats.rs` | #1608 | rust | `Subscriber` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | MISSED | MISS | 4.53ms |
| `reqwest-2434` | `seanmonstar/reqwest` | #2434 | rust | `ClientBuilder` | IMPLICIT_FSM | MISS | MISSED | MISS | 6.32ms |
| `reqwest-1782` | `seanmonstar/reqwest` | #1782 | rust | `Response` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | MISSED | MISS | 2.58ms |
| `grpc-node-3102` | `grpc/grpc-node` | #3102 | typescript | `RetryingCall` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 2.3ms |
| `grpc-node-2898` | `grpc/grpc-node` | #2898 | typescript | `LrsCallState` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | MISSED | MISS | 2.3ms |
| `grpc-node-3022` | `grpc/grpc-node` | #3022 | typescript | `Server` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | STILL_PRESENT | MISS | 2.67ms |
| `trpc-8193` | `trpc/trpc` | #8193 | typescript | `WsClient` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | CLEARED | MISS | 2.26ms |
| `trpc-8199` | `trpc/trpc` | #8199 | typescript | `WsClient` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 2.05ms |
| `urllib3-5254` | `urllib3/urllib3` | #5254 | python | `_HTTP2ProbeCache` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 2.01ms |
| `urllib3-5271` | `urllib3/urllib3` | #5271 | python | `GzipDecoder` | IMPLICIT_FSM | MISS | MISSED | MISS | 3.74ms |
| `uvicorn-3267` | `Kludex/uvicorn` | #3267 | python | `ZttpH2Protocol` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | STILL_PRESENT | MISS | 3.0ms |
| `uvicorn-3269` | `Kludex/uvicorn` | #3269 | python | `ZttpH2Protocol` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | STILL_PRESENT | MISS | 2.88ms |
| `uvicorn-3276` | `Kludex/uvicorn` | #3276 | python | `RequestResponseCycle` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | STRUCTURAL_REMAINS | MISS | 2.76ms |
| `websockets-1752` | `python-websockets/websockets` | #1752 | python | `Connection` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | STILL_PRESENT | MISS | 3.22ms |
