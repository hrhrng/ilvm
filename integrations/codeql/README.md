# `ilvm-ql` — State-Machine Lifecycle CodeQL Query Packs

> **Pareto-Optimal Pairing**: Keep `ilvm fsm-scan --ast` as your **zero-build, sub-second** workspace AST radar (local dev, pre-commit, PR gate), and drop `ilvm-ql` into **CodeQL CI** whenever you want full compiler-backed type resolution, inter-procedural call graphs, and CFG graph reachability — without reinventing `rustc`, `tsc`, or CodeQL inside `ilvm`.

## Included State-Lifecycle Query Packs (26 Queries, 5 Languages)

All queries in `ilvm-ql` target **state-machine lifecycle defects** (never generic security taint or style lints):

| Language Pack | `qlpack.yml` | Queries |
| :--- | :--- | :--- |
| **Rust** (`codeql/rust-all`) | [`rust/qlpack.yml`](rust/qlpack.yml) | `ImplicitMultiFlagFsm`, `AsymmetricTeardownCleanup`, `MissingTeardownCleanup`, `EarlyReturnStateTear`, `AsyncAwaitCancelUnsafe` |
| **TypeScript / JavaScript** (`codeql/javascript-all`) | [`javascript/qlpack.yml`](javascript/qlpack.yml) | `ImplicitMultiFlagFsm`, `AsymmetricTeardownCleanup`, `MissingTeardownCleanup`, `EarlyThrowStateTear`, `AsyncAwaitCancelUnsafe` |
| **Python** (`codeql/python-all`) | [`python/qlpack.yml`](python/qlpack.yml) | `ImplicitMultiFlagFsm`, `AsymmetricTeardownCleanup`, `MissingTeardownCleanup`, `EarlyRaiseStateTear`, `AsyncAwaitCancelUnsafe`, `CancelledErrorBypassCleanup` |
| **Go** (`codeql/go-all`) | [`go/qlpack.yml`](go/qlpack.yml) | `ImplicitMultiFlagFsm`, `AsymmetricTeardownCleanup`, `MissingTeardownCleanup`, `EarlyReturnStateTear`, `ContextCancelUnsafe` |
| **Java** (`codeql/java-all`) | [`java/qlpack.yml`](java/qlpack.yml) | `ImplicitMultiFlagFsm`, `AsymmetricTeardownCleanup`, `MissingTeardownCleanup`, `EarlyThrowStateTear`, `InterruptCancelUnsafe` |

## Usage with CodeQL CLI

```bash
# 1. Install standard CodeQL library dependencies for the target pack
codeql pack install integrations/codeql/rust
codeql pack install integrations/codeql/javascript
codeql pack install integrations/codeql/python
codeql pack install integrations/codeql/go
codeql pack install integrations/codeql/java

# 2. Build a CodeQL database for your repository (compiler-backed)
codeql database create .codeql-db --language=rust --source-root=.

# 3. Run the ILVM state-machine lifecycle suite and emit SARIF
codeql database analyze .codeql-db \
  integrations/codeql/rust/ilvm-state.qls \
  --format=sarif-latest \
  --output=ilvm-state.sarif
```

## GitHub Actions CodeQL Integration

```yaml
- uses: github/codeql-action/init@v3
  with:
    languages: rust, javascript-typescript, python, go, java
    queries: >-
      ./integrations/codeql/rust/ilvm-state.qls,
      ./integrations/codeql/javascript/ilvm-state.qls,
      ./integrations/codeql/python/ilvm-state.qls,
      ./integrations/codeql/go/ilvm-state.qls,
      ./integrations/codeql/java/ilvm-state.qls
```

## When to Use `ilvm-scan` vs `ilvm-ql` vs `.ilvm` Core

| Layer | Build Required? | Latency | Best For |
| :--- | :--- | :--- | :--- |
| **`ilvm fsm-scan --ast`** (Workspace Multi-File AST Index) | **No** | ~50–400 ms / repo | Local dev, AI coding loops, PR gates; cross-file `impl`/`Drop`, `Arc<Mutex<Inner>>`, cross-file TS/Python inheritance & `super.*` calls |
| **`ilvm-ql`** (CodeQL Query Pack) | Yes (compiler DB) | Minutes (CI) | Whole-program compiler-resolved types, full basic-block CFG reachability across loops, SARIF GitHub Security tab |
| **`.ilvm` Core** (`ilvm check` / `diff` / `build`) | `.ilvm` spec | Milliseconds | Multi-step concurrency (`--concurrency K`), `Ambiguous` fault injection, Tarjan SCC Liveness (`eventually`), `v1 -> v2` rolling-upgrade lenses, zero-drift generated cores |

> **Empirical Head-to-Head Benchmark**: See [`benchmarks/oss_eval/CODEQL_AND_FSM_CHECK_BENCHMARK.md`](../../benchmarks/oss_eval/CODEQL_AND_FSM_CHECK_BENCHMARK.md) for the full 8-repository comparison between `ilvm fsm-scan --ast` (`15/17 = 88.2%`, `0.91 s`, `152` prod alerts) and CodeQL 2.27.6 running `ilvm-ql` (`14/17 = 82.4%`, `375.1 s`, `284` prod alerts — **`413×` speedup**).
