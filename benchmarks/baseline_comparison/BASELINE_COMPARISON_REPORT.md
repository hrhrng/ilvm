# 5-Way Quantitative Model-Checking Baseline Comparison

> **Generated**: `2026-12-19T16:38:21Z` | **Platform**: `Darwin arm64` (12 CPUs) | **Runs**: `5` sequential fresh-process runs/cell (single-threaded).
> **Tools**: `ilvm 1.1.0` vs. `Official TLC 2.19` (verbatim `tlaplus/Examples @ efba04f0a2b0`) vs. `TLA-ts 0.0.22` (Node `v26.14.0`, both verbatim `.tla+.cfg` & idiomatic `.tla.ts`) vs. `Stateright 0.31.0` (idiomatic Rust `Model` impl) vs. `Quint 0.35.0` (`--backend rust`, 10k-sample randomized simulator).

## 1. End-to-End Verification Latency, Distinct States & Peak RSS

| Protocol | Distinct States (ILVM / TLC / TLA-ts `.tla` / TLA-ts `.tla.ts` / Stateright) | ilvm 1.1.0 (ms / MB) | TLC 2.19 (ms / MB) | TLA-ts `.tla` (ms / MB) | TLA-ts `.tla.ts` (ms / MB) | Stateright Warm (ms / MB) | Stateright Edit+Run (ms) | Quint Rust Sim (ms / MB) | ILVM vs TLC | ILVM vs TLA-ts (`.tla` / `.tla.ts`) | ILVM Z3 Unbounded |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **TCommit** | 34 / 34 / 34 / 34 / 34 | **3.4 ms** / 4.12 MB | 654.6 ms / 107.42 MB | 43.96 ms / 78.75 MB | 225.2 ms / 290.09 MB | 7.89 ms / 2.27 MB | 1471.07 ms | 425.13 ms / 137.8 MB | **192.53×** | **12.93× / 66.24×** | PROVED_UNBOUNDED (36.26 ms) |
| **TwoPhase** | 288 / 288 / 288 / 288 / 288 | **3.26 ms** / 4.23 MB | 673.21 ms / 111.64 MB | 51.27 ms / 84.44 MB | 242.52 ms / 301.19 MB | 3.22 ms / 2.5 MB | 1466.4 ms | 1117.11 ms / 136.16 MB | **206.51×** | **15.73× / 74.39×** | INDUCTIVE_STEP_SPURIOUS (43.8 ms) |
| **Lock** | 12 / 12 / 12 / 12 / 12 | **3.42 ms** / 4.11 MB | 669.59 ms / 109.05 MB | 51.58 ms / 86.14 MB | 214.77 ms / 277.0 MB | 2.95 ms / 2.2 MB | 1466.13 ms | 708.94 ms / 133.78 MB | **195.79×** | **15.08× / 62.8×** | PROVED_UNBOUNDED (14.01 ms) |
| **Peterson** | 42 / 42 / 42 / 42 / 42 | **3.46 ms** / 4.27 MB | 693.64 ms / 120.3 MB | 64.06 ms / 93.91 MB | 224.61 ms / 286.12 MB | 3.19 ms / 2.25 MB | 1466.37 ms | 984.19 ms / 135.5 MB | **200.47×** | **18.51× / 64.92×** | PROVED_UNBOUNDED (17.04 ms) |
| **CigaretteSmokers** | 6 / 6 / 6 / 6 / 6 | **3.26 ms** / 3.97 MB | 664.26 ms / 105.59 MB | 45.87 ms / 79.22 MB | 210.15 ms / 275.41 MB | 2.98 ms / 2.22 MB | 1466.16 ms | 465.83 ms / 133.03 MB | **203.76×** | **14.07× / 64.46×** | PROVED_UNBOUNDED (7.81 ms) |
| **DieHard** | 16 / 16 / 16 / 16 / 16 | **3.35 ms** / 3.88 MB | 649.95 ms / 103.61 MB | 42.85 ms / 77.88 MB | 210.55 ms / 271.72 MB | 3.11 ms / 2.22 MB | 1466.29 ms | 396.65 ms / 132.81 MB | **194.01×** | **12.79× / 62.85×** | PROVED_UNBOUNDED (17.73 ms) |
| **EWD840** | 110 / 302 / 302 / 110 / 110 | **3.2 ms** / 4.22 MB | 736.16 ms / 153.45 MB | 67.91 ms / 98.78 MB | 227.27 ms / 288.25 MB | 3.3 ms / 2.41 MB | 1466.48 ms | 633.14 ms / 134.41 MB | **230.05×** | **21.22× / 71.02×** | INDUCTIVE_STEP_SPURIOUS (59.41 ms) |
| **MissionariesAndCannibals** | CEX (11 steps) | **3.39 ms** / 4.17 MB | 683.66 ms / 112.25 MB | 54.68 ms / 86.72 MB | 229.82 ms / 291.95 MB | 3.24 ms / 2.22 MB | 1466.42 ms | 174.58 ms / 130.22 MB | **201.67×** | **16.13× / 67.79×** | CEX (N/A) |
| **TwoPhase5RM** | 8832 / 8832 / 8832 / 8832 / 8832 | **6.22 ms** / 6.16 MB | 773.21 ms / 159.91 MB | 56.37 ms / 89.8 MB | 684.68 ms / 309.3 MB | 6.4 ms / 4.17 MB | 1469.58 ms | 1756.67 ms / 135.81 MB | **124.31×** | **9.06× / 110.08×** | INDUCTIVE_STEP_SPURIOUS (141.26 ms) |

## 2. Specification Conciseness (Non-Blank, Non-Comment LOC)

| Protocol | ILVM (`.ilvm`) | Upstream TLA+ (`.tla+.cfg`) | TLA-ts (`.tla.ts`) | Stateright (`.rs`) | Quint (`.qnt`) |
| :--- | :-: | :-: | :-: | :-: | :-: |
| TCommit | 60 | 25 | 27 | 61 | 42 |
| TwoPhase | 85 | 63 | 45 | 92 | 103 |
| Lock | 35 | 68 | 21 | 58 | 22 |
| Peterson | 68 | 136 | 35 | 70 | 38 |
| CigaretteSmokers | 43 | 30 | 24 | 61 | 35 |
| DieHard | 42 | 30 | 25 | 57 | 36 |
| EWD840 | 73 | 76 | 31 | 90 | 59 |
| MissionariesAndCannibals | 52 | 33 | 31 | 78 | 40 |
| TwoPhase5RM | 70 | 63 | 63 | 76 | 103 |
| **Total (9 protocols)** | **528** | **524** | **302** | **643** | **478** |

## 3. Summary & Architectural Trade-Offs (Honest Comparison)

- **100% Verdict Agreement (`True`)**: All 5 tools (6 configurations) agree on all 9 protocols (8 safety PASS + 1 `MissionariesAndCannibals` 11-step counterexample). ILVM, TLC 2.19, TLA-ts (`.tla` & `.tla.ts`), and Stateright 0.31.0 match to the **exact integer distinct state count** on every identical-`Init` protocol — including **`8,832` states** on scaled `TwoPhase5RM` (note: upstream `EWD840.tla` uses a multi-`Init` set giving `302` states for both TLC 2.19 and TLA-ts `.tla`, while the single-`Init` models in ILVM / TLA-ts `.tla.ts` / Stateright all give exact `110` states).
- **Latency vs. TLC 2.19 (`200.47×` median speedup)**: Zero JVM startup overhead plus flat-slot compiled pure-Rust BFS keeps ILVM at single-digit milliseconds across all 9 protocols, including **`6.22 ms`** on `TwoPhase5RM` (`8,832` states).
- **Latency vs. TLA-ts `0.0.22` (`15.08×` median vs. `.tla`, `66.24×` median vs. `.tla.ts`)**: TLA-ts is substantially faster than JVM TLC 2.19 (`13.13×` median speedup on verbatim `.tla+.cfg`) and writes the most concise TypeScript specs (**302 LOC** total across 9 protocols), while also supporting direct imports of real JS/TS code via its `ESRuntime` TLA+ VM. On scaled `TwoPhase5RM` (`8,832` states), ILVM beats TLA-ts `.tla` (**6.22 ms** vs. **56.37 ms**, `9.06×`), while TLA-ts's TypeScript `.tla.ts` mode (`ESRuntime` VM) takes **684.68 ms** (`110.08×` slower than ILVM, `309.3 MB` RSS). Median RSS is **4.17 MB** for ILVM vs. **86.14 MB / 288.25 MB** for TLA-ts.
- **Latency vs. Stateright 0.31.0**: Pre-compiled Stateright executes monomorphized native Rust transitions (**6.4 ms** warm on `TwoPhase5RM` vs. ILVM's **6.22 ms** with zero compile step); however, every spec edit in Stateright incurs **`1463.18 ms`** incremental `cargo build --release` latency (making ILVM **`432.67×`** faster in the interactive edit-check loop), requires **643 LOC** of manual Rust `Clone+Hash+Eq` boilerplate (vs. **528 LOC** in `.ilvm`), and provides no unbounded Lean 4 / Z3 proof export or multi-language codegen.
- **Latency & Completeness vs. Quint `0.35.0` (`197.86×` median speedup)**: Quint's default `--backend rust` engine is a bounded randomized simulator (`10,000` traces × `25` steps) rather than exhaustive BFS — exhaustive verification in Quint requires delegating to external backends (Apalache JVM / TLC JVM / Veil). ILVM provides native exhaustive BFS, unbounded Z3 `k-induction` + 6-kernel Lean 4 proof export, 5-language zero-alloc codegen, and 5-language zero-intrusion code extraction from a single native binary.
- **Peak Memory Footprint (Median RSS)**: ILVM **4.17 MB** vs. Stateright warm **2.25 MB** vs. TLA-ts `.tla` **86.14 MB** vs. TLA-ts `.tla.ts` **288.25 MB** vs. TLC 2.19 **111.64 MB** vs. Quint **134.41 MB**.
