# Editor Integration (`ilvm lsp`)

`ilvm lsp` is a **single-binary, zero-daemon, zero-JVM** stdio JSON-RPC 2.0 Language Server built directly into `ilvm`. It provides project-wide multi-file analysis across `.ilvm` specs, compiled `spec/ledger.ilvm` behavioral contracts, and 5 host languages (**Rust, TypeScript/JS, Python, Go, Java**).

## Features

- **Project-Wide Multi-File Workspace Indexing (`workspace.rs`)**:
  - Resolves Rust split-file `impl`s and wrapper structs, TypeScript/Python/Java cross-file `extends` / `super.close()` inheritance, Go split-file package receivers, and compiled `spec/ledger.ilvm` Liskov-Wing behavioral subtyping contracts (`bind implements Trait => Contract`).
  - Scopes each save/edit to the affected dependency slice (`O(related_files)`) and automatically refreshes open dependent buffers when a base class or contract changes.
- **Debounced Background Diagnostics**:
  - `didOpen` and `didSave` publish immediately; rapid `didChange` typing bursts coalesce via `--debounce-ms <N>` (default `80ms`).
- **Live Hover (`textDocument/hover`)**:
  - Reachable states, Cartesian states, ghost-state ratio (%), declared & mined invariants, cross-file workspace links, bound ledger contract verdicts, and available ADT refactor summaries.
- **Actionable CodeActions (`textDocument/codeAction`)**:
  - **Quick-fix (`quickfix`)**: Insert missing Fail-Closed `Ambiguous => { return Err("ambiguous"); }` arm directly inside `.ilvm` `on { ... }` blocks (single-line & multi-line).
  - **Quick-fix (`quickfix`)**: Insert mined `@ilvm-invariant` annotations (`//` for Rust/TS/Go/Java, `#` for Python, `invariant ...` for `.ilvm`) directly above the target type.
  - **Refactor Preview (`refactor.rewrite`)**: Preview `ADT_MUTEX_ENUM`, `ADT_BUNDLE`, `ADT_NEST`, and `ADT_LIFECYCLE_ENUM` ghost-state elimination skeletons.
- **Commands (`workspace/executeCommand`)**:
  - `ilvm.mermaidGraph` (`[uri]` or `[uri, typeName]`): Live Mermaid state diagram with counterexample highlighting.
  - `ilvm.previewAdtRefactor` (`[uri]`): Structured JSON refactor previews.
  - `ilvm.workspaceStatus` (`[]`): Indexed file counts, cold index time, debounce coalescing stats, and last analysis latency.

## CLI Options & Environment Switches

```bash
ilvm lsp                          # Default: project-wide workspace mode, 80ms debounce
ilvm lsp --root /path/to/repo     # Override workspace root
ilvm lsp --debounce-ms 120        # Tune didChange debounce window (0 = synchronous)
ilvm lsp --single-file            # Disable workspace indexing (ablation / low-RAM mode)
```

Environment variables:
- `ILVM_LSP_WORKSPACE=0|1` (default `1`)
- `ILVM_LSP_DEBOUNCE_MS=<ms>` (default `80`)

## VS Code

Copy or open [`integrations/editors/vscode/`](../integrations/editors/vscode/) (`package.json` + `extension.js`), run `npm install` once inside that folder (only depends on Microsoft's `vscode-languageclient`), and press `F5` (or package with `vsce package`).

Ensure `ilvm` is on your `PATH` (or configure `ilvm.binaryPath` in VS Code settings).

## Zed

Merge [`integrations/editors/zed/settings.json`](../integrations/editors/zed/settings.json) into `~/.config/zed/settings.json`:

```json
{
  "lsp": {
    "ilvm": {
      "binary": {
        "path": "ilvm",
        "arguments": ["lsp", "--debounce-ms", "80"]
      }
    }
  }
}
```

## Neovim (`nvim-lspconfig` / native `vim.lsp.config`)

```lua
vim.lsp.config("ilvm", {
  cmd = { "ilvm", "lsp", "--debounce-ms", "80" },
  filetypes = { "ilvm", "rust", "typescript", "javascript", "python", "go", "java" },
  root_markers = { "spec/ledger.ilvm", "Cargo.toml", "package.json", "go.mod", "pom.xml", ".git" },
})
vim.lsp.enable("ilvm")
```

## Helix (`~/.config/helix/languages.toml`)

```toml
[language-server.ilvm]
command = "ilvm"
args = ["lsp", "--debounce-ms", "80"]

[[language]]
name = "rust"
language-servers = ["rust-analyzer", "ilvm"]
```
