# ILVM v0.2.5 Open-Source Historical Bug Evaluation (v025_holdout2)

- **Repositories**: 7 (Kludex/uvicorn, grpc/grpc-node, nats-io/nats.rs, python-websockets/websockets, seanmonstar/reqwest, trpc/trpc, urllib3/urllib3)
- **Denominator (Total Real Merged Bug-Fix PRs)**: 15 (Rust=4, TypeScript=5, Python=6)
- **Tier 1 — Class Radar Recall (`IMPLICIT_FSM` + CFG)**: **9/15 (60.0%)** (Rust=0/4, TypeScript=4/5, Python=5/6)
- **Tier 2 — Localized CFG/Cleanup Recall (excl. `IMPLICIT_FSM`)**: **5/15 (33.3%)**
- **Tier 3 — Causal PR-Diff Overlap Recall**: field-exact **1/15 (6.7%)** | field-or-line **1/15 (6.7%)**
- **Tier 4 — Field-Level Fix-Cleared Recall**: **1/15 (6.7%)** (whole-alert cleared: 1/5)
- **L1 Lexer Ablation Recall**: 0/15 (0.0%)
- **Average Scan Latency**: 3.28 ms/file

| ID | Repo | PR | Lang | Target | Expected | Pre-Fix | Causal Diff | Post-Fix | L1 | Time |
|---|---|---:|---|---|---|---|---|---|---|---|
| `nats-1641` | `nats-io/nats.rs` | #1641 | rust | `Subscription` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | - | MISSED | MISS | 5.99ms |
| `nats-1608` | `nats-io/nats.rs` | #1608 | rust | `Subscriber` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | - | MISSED | MISS | 4.6ms |
| `reqwest-2434` | `seanmonstar/reqwest` | #2434 | rust | `ClientBuilder` | IMPLICIT_FSM | MISS | - | MISSED | MISS | 6.04ms |
| `reqwest-1782` | `seanmonstar/reqwest` | #1782 | rust | `Response` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | - | MISSED | MISS | 2.36ms |
| `grpc-node-3102` | `grpc/grpc-node` | #3102 | typescript | `RetryingCall` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 2.54ms |
| `grpc-node-2898` | `grpc/grpc-node` | #2898 | typescript | `LrsCallState` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | MISS | - | MISSED | MISS | 2.43ms |
| `grpc-node-3022` | `grpc/grpc-node` | #3022 | typescript | `Server` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | UNRELATED | STILL_PRESENT | MISS | 2.37ms |
| `trpc-8193` | `trpc/trpc` | #8193 | typescript | `WsClient` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | CLEARED (reconnecting) | CLEARED | MISS | 2.25ms |
| `trpc-8199` | `trpc/trpc` | #8199 | typescript | `WsClient` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 2.14ms |
| `urllib3-5254` | `urllib3/urllib3` | #5254 | python | `_HTTP2ProbeCache` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 2.33ms |
| `urllib3-5271` | `urllib3/urllib3` | #5271 | python | `GzipDecoder` | IMPLICIT_FSM | MISS | - | MISSED | MISS | 3.91ms |
| `uvicorn-3267` | `Kludex/uvicorn` | #3267 | python | `ZttpH2Protocol` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | UNRELATED | STILL_PRESENT | MISS | 3.05ms |
| `uvicorn-3269` | `Kludex/uvicorn` | #3269 | python | `ZttpH2Protocol` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | UNRELATED | STILL_PRESENT | MISS | 2.8ms |
| `uvicorn-3276` | `Kludex/uvicorn` | #3276 | python | `RequestResponseCycle` | IMPLICIT_FSM | HIT (IMPLICIT_FSM) | RADAR_ONLY | STRUCTURAL_REMAINS | MISS | 2.93ms |
| `websockets-1752` | `python-websockets/websockets` | #1752 | python | `Connection` | ASYMMETRIC_CLEANUP,IMPLICIT_FSM | HIT (ASYMMETRIC_CLEANUP,IMPLICIT_FSM) | UNRELATED | STILL_PRESENT | MISS | 3.39ms |
