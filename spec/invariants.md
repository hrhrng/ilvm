# ILVM Compiler & Verifier Invariants (`spec/invariants.md`)

ILVM dogfoods Formal-Verification-Driven Design (FVDD) on its own compiler core (`ilvm-core`):

| ID | Category | Plain-Language Guarantee | Formal Statement | Core Module | Verification Gate | Negative Anti-Vacuity Test |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `INV-ILVM-1` | Safety | 核心编译与检验器零 I/O、完全确定性 | `ilvm-core` has zero filesystem, network, clock, RNG, or `HashMap` iteration nondeterminism | `ilvm-core` | Static lint + determinism test | `test_deterministic_check_output` |
| `INV-ILVM-2` | Safety | 漏处理写操作 `Ambiguous` 未知异常绝不放行 | Any `perform` of a `mutating` effect without an explicit `Ambiguous` (or `_`) arm is rejected at compile time | `validate.rs` | Unit + negative compiler test | `test_neg_missing_ambiguous_arm_rejected` |
| `INV-ILVM-3` | Safety | 声明为 `monotonic` 的单调字段绝不允许倒退 | Decrementing or resetting a `monotonic` field fails static validation and BFS transition checks | `validate.rs`, `checker.rs` | Static check + BFS check | `test_neg_monotonic_decrease_rejected` |
| `INV-ILVM-4` | Safety | 漏围栏导致的双活/不变量违背必被 BFS 捕获并输出最短反例 | Multi-shot BFS explores `Ok`, `Rejected`, `Ambiguous(unapplied)`, `Ambiguous(applied)`, and `Cancel` at every `@label` | `checker.rs` | Anti-vacuity dual test on `sandbox_migrate_v1_buggy.ilvm` | `test_neg_buggy_migration_catches_dual_active` |
| `INV-ILVM-5` | Upgrade | 跨版本删除或破坏挂起断点必被 `ilvm diff` 拦截 | Every reachable `v1` `@label` must exist in `v2` or map via `migrate v1 -> v2`, and migrated states must satisfy all `v2` invariants | `upgrade.rs` | Upgrade diff tests | `test_neg_unmapped_checkpoint_rejected` |
| `INV-ILVM-6` | Soundness | 生成的 Rust 状态机代码零依赖且可直接通过 `rustc` 编译并执行 | `emit::rust` produces valid Rust deriving `Clone, Eq, Hash` with working `step()` and `check_invariants()` | `emit/rust.rs` | End-to-end `rustc` compile + run test | `test_emit_rust_compiles_and_executes` |
