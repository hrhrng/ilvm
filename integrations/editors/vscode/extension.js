// Thin VS Code LanguageClient wrapper for the zero-dependency `ilvm lsp` stdio binary.
const vscode = require("vscode");
const { LanguageClient, TransportKind } = require("vscode-languageclient/node");

let client;

function activate(context) {
  const cfg = vscode.workspace.getConfiguration("ilvm");
  const binary = cfg.get("binaryPath", "ilvm");
  const debounceMs = cfg.get("debounceMs", 80);
  const singleFile = cfg.get("singleFile", false);

  const args = ["lsp", "--debounce-ms", String(debounceMs)];
  if (singleFile) {
    args.push("--single-file");
  }

  const serverOptions = {
    run: { command: binary, args, transport: TransportKind.stdio },
    debug: { command: binary, args, transport: TransportKind.stdio },
  };

  const clientOptions = {
    documentSelector: [
      { scheme: "file", language: "ilvm" },
      { scheme: "file", language: "rust" },
      { scheme: "file", language: "typescript" },
      { scheme: "file", language: "javascript" },
      { scheme: "file", language: "python" },
      { scheme: "file", language: "go" },
      { scheme: "file", language: "java" },
    ],
    initializationOptions: {
      debounceMs,
      workspaceEnabled: !singleFile,
    },
  };

  client = new LanguageClient("ilvm", "ILVM Language Server", serverOptions, clientOptions);
  client.start();

  context.subscriptions.push(
    vscode.commands.registerCommand("ilvm.showMermaidGraph", async () => {
      const ed = vscode.window.activeTextEditor;
      if (!ed) return;
      const res = await client.sendRequest("workspace/executeCommand", {
        command: "ilvm.mermaidGraph",
        arguments: [ed.document.uri.toString()],
      });
      if (!res || !res.mermaid) {
        vscode.window.showInformationMessage("ILVM: No state graph extracted for active file.");
        return;
      }
      const doc = await vscode.workspace.openTextDocument({
        language: "markdown",
        content: "```mermaid\n" + res.mermaid + "\n```\n",
      });
      await vscode.window.showTextDocument(doc, vscode.ViewColumn.Beside);
    }),
    vscode.commands.registerCommand("ilvm.showAdtRefactors", async () => {
      const ed = vscode.window.activeTextEditor;
      if (!ed) return;
      const res = await client.sendRequest("workspace/executeCommand", {
        command: "ilvm.previewAdtRefactor",
        arguments: [ed.document.uri.toString()],
      });
      if (!res || !res.refactors || res.refactors.length === 0) {
        vscode.window.showInformationMessage("ILVM: No ADT ghost-state refactors suggested.");
        return;
      }
      const md = res.refactors
        .map(
          (r) =>
            `## ${r.kind} — \`${r.type_name}\` (${r.cartesian_before} → ${r.adt_states_after} states, -${r.ghost_states_eliminated} ghost)\n\n\`\`\`\n${r.skeleton}\n\`\`\`\n`
        )
        .join("\n");
      const doc = await vscode.workspace.openTextDocument({ language: "markdown", content: md });
      await vscode.window.showTextDocument(doc, vscode.ViewColumn.Beside);
    }),
    vscode.commands.registerCommand("ilvm.showWorkspaceStatus", async () => {
      const res = await client.sendRequest("workspace/executeCommand", {
        command: "ilvm.workspaceStatus",
        arguments: [],
      });
      vscode.window.showInformationMessage(`ILVM LSP: ${JSON.stringify(res)}`);
    })
  );
}

function deactivate() {
  return client ? client.stop() : undefined;
}

module.exports = { activate, deactivate };
