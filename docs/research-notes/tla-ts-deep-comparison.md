# TLA-ts (`tla` v0.0.22) 深度技术调研与 ILVM 对比分析

> **调研日期**：2026-12-19 | **对比基线**：`ilvm 1.1.0` vs. `tla 0.0.22`（Node `v26.14.0`）vs. `Official TLC 2.19` vs. `Stateright 0.31.0` vs. `Quint 0.35.0`
> **实测数据来源**：[`benchmarks/baseline_comparison/BASELINE_COMPARISON_REPORT.md`](../../benchmarks/baseline_comparison/BASELINE_COMPARISON_REPORT.md) 与 [`benchmarks/baseline_comparison/results/baseline_comparison.json`](../../benchmarks/baseline_comparison/results/baseline_comparison.json)

---

## 1. TLA-ts 架构拆解：它到底做了什么？

TLA-ts（`aidenybai/tla-ts`，npm 包 `tla`）的核心思路不是“造一门新 DSL”，而是**两条技术线的结合**：

1. **TypeScript 版全套 TLA+ 工具链（SANY + TLC + TLAPM）**：
   - 将官方 Java 版 SANY/TLC 以及 OCaml/外部求解器版 TLAPM（含 Z3、Zenon、Isabelle、LS4 的 TS 移植版）全部重写到单个 Node/TS 包中；
   - 保持与 TLC 命令行（甚至 `tlc2.TLC` Java 风格调用）与输出文本近乎 1:1 兼容，并记录了 270 条显式 `// Deviation from <tool>:` 注释（修正参考实现中的崩溃、错误求值或不健全证明规则）。
2. **TS/JS → TLA+ 转译器 + `ESRuntime` 虚拟机**：
   - 解析 `.ts`/`.js`（包括通过 `import` 引入的真实业务模块或 esbuild 产物），把顶层 `let` 变为状态变量、导出写函数变为 `Next` 动作、导出布尔/断言函数变为不变量与检查项；
   - 底层并非把 TS 翻译成简洁数学公式，而是编译为 `ProgramCode` + `ESRuntime` / `ESNumber` / `ESBigNat` 三个 TLA+ 模块（一个简单的 counter 会生成约 719 行 `ProgramCode`，通过 `ApplyTo(NativeStep, <<model>>)` 驱动 JS 语义状态机）；
   - 通过 JSDoc 标签提供完整的高级模型检测原语：
     - 时序与公平性：`@always`（动作性质，接收前态）、`@eventually`、`@alwaysEventually`、`@eventuallyAlways`、`@leadsTo`、`@fair`、`@strongFair`；
     - 状态空间约简：`@constraint`、`@actionConstraint`、`@view`（状态投影去重，忽略时间戳/nonce/日志噪声）、`@symmetric`（字面量联合对称性约简，最多缩减 $N!$）；
     - 精化验证：`@refines ./Abstract.tla`（允许 stuttering 步，验证具体 TS 实现精化抽象 TLA+ 或 `.tla.ts` 规约）。

---

## 2. 拆解 `SKILL.md` 与 `/bugs` 实战案例（去魅与真价值）

### 2.1 `SKILL.md` 与 Agent-First 体验设计
TLA-ts 在 AI Agent 分发与人机交互上做到了极低的启动门槛：
- **零安装入口**：`https://tla-ts.com/llms.txt` 全站文档 Markdown 直出 + `npx skills add aidenybai/tla-ts --skill tla -y` + `npx tla file.ts`；
- **防作弊方法论护栏**：`SKILL.md` 明确禁止 Agent“为了通过检查而削弱不变量、收窄类型或加 `@constraint`”，要求区分实现缺陷与建模误差，并显式报告所有被跳过的导出函数与有界范围；
- **面向非形式化工程师的可视化状态图（`statechart.ts`）**：允许编写极薄的 `view.ts`（`state` / `step` / `group` / `colors` / `icon`），将探索出的状态图渲染为可拖拽/缩放的 `chart.html` + `chart.svg` + `chart.mmd` + `report.md`，用业务语言（而非变量/函数名）标红最短反例路径。

### 2.2 `/bugs` 389 个公开案例的真实成分分析
抽样检查 [`tla-ts.com/bugs`](https://tla-ts.com/bugs) 的具体模型代码后，可以看到两类截然不同的模式：

| 案例类型 | 代表案例 | 建模方式 | 技术本质评价 |
| :--- | :--- | :--- | :--- |
| **真·多步状态空间/交错模型检测** | **SolidJS 1.9.21** (`createResource` + `createMemo` 过期错误残留) | 直接 `import` 真实 `src/index.ts`，用可控 `Request[]` 封装 Promise，在 4 步内穷举 `set` / `refetch` / 任意顺序 `resolve` / `reject`，验证 `viewIsCurrent` 不变量 | **极高含金量**：真实展现了“不重写生产 TS 库、直接在可控非确定性外挂脚本里跑穷举交错 BFS”的独特威力 |
| **单步有界穷举 / 差分单测** | **t3code** (`if (tested) return;` 10 组入参)、**Minipass** (`isAsync × twoReads` 4 组入参)、**event-target-shim** (单次确定性场景) | 将 `tla-ts` 当作“带有限域枚举器的有界属性测试/单测运行器”，1 步内比较被测 bundle 与参考实现 | 确实发现了真实上游 Bug，但并非多步并发状态机验证；本质上等价于 QuickCheck/Hypothesis/穷举单测，容易让外界误以为全是复杂并发状态机捕获 |

### 2.3 诚实的工程边界与局限
1. **无真正零侵入静态扫描**：直接运行在业务文件上时，`async` 导出函数、含 `any` 参数、参数组合超过 $10^6$、或含未约束增长状态的文件会被跳过或拒绝，因此真实项目仍需人工/Agent 手写独立的 `[name].tla.ts` 建模脚本（如把 `async` 手动拆为 `beginX` / `finishX`）；
2. **仅覆盖 TypeScript / JavaScript 与 TLA+**：不支持 Rust / Go / Java / Python 代码级验证或多语言代码生成；
3. **无界证明的 TCB 差异**：`tla tlapm` 令人印象深刻地把 Z3/Zenon/Isabelle/LS4 移植进了 TS，但这些求解器是自研 TS 移植版，缺乏独立第三方权威核验（而 ILVM 走的是官方 Lean 4.36.0 + 6 个独立证明内核 + 官方 Z3 SMT-LIB 2.6 的最小 TCB 路线）。

---

## 3. 五路同台实测基准结果（9 协议 × 6 配置 × 5 次冷启动）

完整可复现脚本见 [`benchmarks/baseline_comparison/run_comparison.py`](../../benchmarks/baseline_comparison/run_comparison.py)，我们在 8 个 verbatim `tlaplus/Examples` 协议 + `TwoPhase5RM`（8,832 状态）上同时实测了 **TLA-ts `.tla` 直跑模式** 与 **TLA-ts `.tla.ts`（TS→TLA+ `ESRuntime`）模式**：

| 指标 | `ilvm 1.1.0` (`fast_bfs`) | `TLC 2.19` (JVM) | `TLA-ts 0.0.22` (`.tla`) | `TLA-ts 0.0.22` (`.tla.ts`) | `Stateright 0.31` (Warm / Edit+Run) | `Quint 0.35` (Rust Sim) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **判定一致性 (9/9)** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** *(非穷举)* |
| **精确状态数一致** | **9/9** | **9/9** | **9/9** | **9/9** | **9/9** | N/A (随机 10k 轨迹) |
| **中小协议耗时 (6–302 状态)** | **3.20–3.46 ms** | 650–736 ms | 42.9–67.9 ms | 210–243 ms | 3.0–7.9 ms / **1466 ms** | 175–1117 ms |
| **`TwoPhase5RM` (8,832 状态)** | **6.22 ms** *(优化前 185.04 ms)* | 773.21 ms | 56.37 ms | 684.68 ms | 6.40 ms / 1470 ms | 1756.67 ms |
| **相对 ILVM 中位加速比** | `1×` | ILVM 快 **200.47×** | ILVM 快 **15.08×** | ILVM 快 **66.24×** | 编辑循环 ILVM 快 **432.67×** | ILVM 快 **197.86×** |
| **中位峰值内存 (RSS)** | **4.17 MB** | 111.64 MB | 86.14 MB | 288.25 MB | **2.25 MB** | 134.41 MB |
| **9 协议总代码行数 (LOC)** | 528 | 524 | 524 | **302** | 643 | 478 |

### 关键实测洞察
1. **TLA-ts 确实显著碾压 JVM TLC 2.19**：在相同的 verbatim `.tla + .cfg` 上，TLA-ts 中位比 TLC 2.19 快 **13.13×**，即使在 8,832 状态的 `TwoPhase5RM` 上仍以 **56.37 ms vs. 773.21 ms** 胜出——其核心在于内置 `codegen.js` / `compile2.js` 动态生成 JS 代码并交给 V8 TurboFan JIT 编译执行。
2. **TLA-ts `.tla.ts` 的 `ESRuntime` 代价清晰可见**：同样验证 `TwoPhase5RM`（完全相同的 8,832 独立状态 / 58,146 生成状态），TLA-ts `.tla.ts` 从 `.tla` 模式的 **56.37 ms / 89.8 MB** 飙升至 **684.68 ms / 309.3 MB**（慢 **12.1×**，内存增 **3.44×**）——这是把 TS 编译到 `ProgramCode` 再经 `ESRuntime` 在 TLA+ 里解释 JS 语义的固有开销。
3. **扁平槽位 BFS 优化落地（[`crates/ilvm-core/src/fast_bfs.rs`](../../crates/ilvm-core/src/fast_bfs.rs)）彻底扭转大状态空间吞吐**：
   - 优化前，ILVM 的 `BTreeMap<String, Value>` 解释器在 `TwoPhase5RM` 上耗时 **185.04 ms / 34.80 MB RSS**，慢于 TLA-ts V8-JIT `.tla`（57.13 ms）；
   - 引入纯安全 Rust（`#![forbid(unsafe_code)]`）的扁平 `u64` 槽位 + 位掩码集合 + 参数常量折叠特化 + 连续 `Vec<u64>` arena 快路径后，`TwoPhase5RM` 降至 **6.22 ms / 6.16 MB RSS**（单变量提速 **29.75×**，内存降 **5.65×**），反超 TLA-ts `.tla` **9.06×**、反超 TLA-ts `.tla.ts` **110.08×**、反超 TLC 2.19 **124.31×**，甚至在零编译步骤下微幅领先预编译 Stateright 热二进制（**6.40 ms**）。
4. **规约简洁度**：纯 TypeScript 编写的 `.tla.ts` 总计仅 **302 LOC**（全场最短，比 `.ilvm` 528 LOC 少 43%），说明对于熟悉主流编程语言的开发者与 LLM 而言，零新语法的常规命令式写法心智负担最低。

---

## 4. 对 ILVM 定位、体验与路线的具体启发

### 4.1 已落地与待推进的高 ROI 能力
1. **✅ 已落地 · 发布一等公民 [`llms.txt`](../../llms.txt) + [`skills/ilvm/SKILL.md`](../../skills/ilvm/SKILL.md)**：补齐 Coding Agent 一键接入闭环与防削弱不变量/防未验证静态告警护栏。
2. **✅ 已落地 · [`fast_bfs.rs`](../../crates/ilvm-core/src/fast_bfs.rs) 扁平 `u64` 槽位编译求值器**：`TwoPhase5RM` 从 `185.04 ms → 6.22 ms`（**29.75×**），RSS 从 `34.80 MB → 6.16 MB`（**5.65×**），全量 9 协议均保持个位数毫秒。
3. **P0 · 业务视角交互式状态图**：借鉴 TLA-ts `statechart.ts` 的轻量 `view` 映射，把 ILVM 独有的 `GHOST_STATE_RATIO` / 互斥标志折叠与最短红线反例路径渲染为非形式化工程师可读的交互式 HTML/Mermaid 图。
4. **P1 · 将 `@view`（状态抽象投影去重）引入 `.ilvm` / Tier 2.8 Replay**：在 `.ilvm` 与 Tier 2.8 `--emit-replay` 中引入显式 `view` 投影（忽略遥测计数器、时间戳、nonce、日志数组等无关字段，同时不变量仍作用于真实状态），解决真实业务代码里的状态爆炸问题。
5. **P2 · TS/JS 真实库零重写校验的互补定位**：强化 ILVM Tier 2.8 `--emit-replay` 在 TS/JS 侧的**可控异步微任务/Promise 调度器**（类似 SolidJS 案例里的显式 `settle` 队列），在无需把 JS VM 塞进形式化内核的前提下同样捕获真实前端异步竞态。

### 4.2 明确不该照搬的设计（守住 ILVM 的护城河）
- **不要为了兼容 JS 运行时而把整套语言 VM 塞进形式化内核**：`ESRuntime` 带来 288 MB RSS 与 12× 吞吐衰减，且仅限单一语言；ILVM 坚持 **Tier 1 静态雷达 + Tier 2 抽象 BFS + Tier 2.8 真实运行时无状态重放/CEGAR + Tier 3 极简 `.ilvm` 核 + 5 语言零分配代码生成** 的分层架构，在多语言覆盖、内存占用和真实代码零侵入上优势明显。
- **不要用自研解释器替代独立可信内核做无界证明**：ILVM 的 **Official Lean 4.36.0 + 6 个独立证明内核 + 官方 Z3 + 4 语言编译后翻译验证（TV）** 构成了真正的 Minimal-TCB 护城河，与 TLA-ts 自移植 TS 求解器处于完全不同的可信保障等级。
