#!/usr/bin/env node
/**
 * Real-Browser Playwright Live Verification & OFF/ON Ablation Suite for ILVM Issue #14.
 *
 * Satisfies AGENTS.md §1 Gate 1 (Real-Runtime Verification — ZERO mocks):
 * - Runs the exact TypeScript fixtures scanned by `ilvm` inside REAL headless Chromium
 *   using REAL React 18 (`React.StrictMode`, `ReactDOM.createRoot`, `React.Component`),
 *   REAL Vue 3 (`effectScope`, `ref`, `watchEffect`, `onScopeDispose`),
 *   REAL WHATWG `window.WebSocket` connected to a REAL local RFC 6455 WebSocket server,
 *   and REAL `window.fetch` + `AbortController`.
 * - Verifies all 6 frontend bug classes reproduce RED on `buggy` and pass GREEN on `fixed`.
 * - Measures controlled single-variable `OFF` (`ILVM_FRONTEND_V06=0`) vs `ON` (`ILVM_FRONTEND_V06=1`)
 *   ablation on both the 6 live-verified pairs and cached Dev+Val1 TS OSS files.
 */

import http from "node:http";
import crypto from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import os from "node:os";
import { spawnSync } from "node:child_process";
import { stripTypeScriptTypes } from "node:module";
import { fileURLToPath } from "node:url";
import { chromium } from "playwright-core";

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, "../..");
const FIXTURES_DIR = path.join(__dirname, "fixtures");
const NODE_MODULES_DIR = path.join(__dirname, "node_modules");

function parseArgs(argv) {
  const args = {
    ilvmBin: process.env.ILVM_BIN || "/Volumes/Media/cargo-target/shared/release/ilvm",
    out: path.join(REPO_ROOT, "benchmarks/oss_eval/results/ablation/issue-14.json"),
  };
  for (let i = 2; i < argv.length; i++) {
    if (argv[i] === "--ilvm-bin" && argv[i + 1]) {
      args.ilvmBin = argv[++i];
    } else if (argv[i] === "--out" && argv[i + 1]) {
      args.out = argv[++i];
    }
  }
  if (!fs.existsSync(args.ilvmBin)) {
    const fallback = path.join(REPO_ROOT, "target/release/ilvm");
    if (fs.existsSync(fallback)) args.ilvmBin = fallback;
  }
  return args;
}

function findChromiumExecutable() {
  if (process.env.PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH && fs.existsSync(process.env.PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH)) {
    return process.env.PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH;
  }
  const cacheDirs = [
    path.join(os.homedir(), "Library/Caches/ms-playwright"),
    path.join(os.homedir(), ".cache/ms-playwright"),
  ];
  for (const base of cacheDirs) {
    if (!fs.existsSync(base)) continue;
    const entries = fs.readdirSync(base).sort().reverse();
    for (const entry of entries) {
      const candidates = [
        path.join(base, entry, "chrome-headless-shell-mac-arm64/chrome-headless-shell"),
        path.join(base, entry, "chrome-headless-shell-mac-x64/chrome-headless-shell"),
        path.join(base, entry, "chrome-headless-shell-linux64/chrome-headless-shell"),
        path.join(base, entry, "chrome-mac-arm64/Google Chrome for Testing.app/Contents/MacOS/Google Chrome for Testing"),
        path.join(base, entry, "chrome-linux/chrome"),
      ];
      for (const c of candidates) {
        if (fs.existsSync(c)) return c;
      }
    }
  }
  return undefined;
}

function encodeWsTextFrame(text) {
  const payload = Buffer.from(text, "utf8");
  if (payload.length < 126) {
    return Buffer.concat([Buffer.from([0x81, payload.length]), payload]);
  }
  const header = Buffer.alloc(4);
  header[0] = 0x81;
  header[1] = 126;
  header.writeUInt16BE(payload.length, 2);
  return Buffer.concat([header, payload]);
}

function createTestServer() {
  const activeSockets = new Set();
  let totalWsOpened = 0;

  const vendorMap = {
    "/vendor/react.development.js": path.join(NODE_MODULES_DIR, "react/umd/react.development.js"),
    "/vendor/react-dom.development.js": path.join(NODE_MODULES_DIR, "react-dom/umd/react-dom.development.js"),
    "/vendor/vue.global.js": path.join(NODE_MODULES_DIR, "vue/dist/vue.global.js"),
  };

  const server = http.createServer((req, res) => {
    const url = new URL(req.url || "/", "http://127.0.0.1");

    if (url.pathname === "/") {
      res.writeHead(200, { "content-type": "text/html; charset=utf-8" });
      res.end(`<!doctype html>
<html>
<head>
  <meta charset="utf-8" />
  <title>ILVM Live Browser Verification Harness</title>
  <script src="/vendor/react.development.js"></script>
  <script src="/vendor/react-dom.development.js"></script>
  <script src="/vendor/vue.global.js"></script>
</head>
<body>
  <div id="root"></div>
</body>
</html>`);
      return;
    }

    if (vendorMap[url.pathname]) {
      const fpath = vendorMap[url.pathname];
      res.writeHead(200, { "content-type": "application/javascript; charset=utf-8" });
      res.end(fs.readFileSync(fpath));
      return;
    }

    if (url.pathname.startsWith("/fixtures/")) {
      const fname = path.basename(url.pathname);
      const fpath = path.join(FIXTURES_DIR, fname);
      if (!fs.existsSync(fpath)) {
        res.writeHead(404);
        res.end("not found");
        return;
      }
      const tsSrc = fs.readFileSync(fpath, "utf8");
      const jsSrc = stripTypeScriptTypes(tsSrc, { mode: "strip" });
      res.writeHead(200, {
        "content-type": "application/javascript; charset=utf-8",
        "cache-control": "no-store",
      });
      res.end(jsSrc);
      return;
    }

    if (url.pathname === "/api/profile") {
      const id = url.searchParams.get("id") || "unknown";
      const delay = Number(url.searchParams.get("delay") || "0");
      setTimeout(() => {
        res.writeHead(200, { "content-type": "text/plain; charset=utf-8", "cache-control": "no-store" });
        res.end(`profile:${id}`);
      }, delay);
      return;
    }

    if (url.pathname === "/api/route") {
      const p = url.searchParams.get("path") || "/";
      const delay = Number(url.searchParams.get("delay") || "0");
      setTimeout(() => {
        res.writeHead(200, { "content-type": "application/json; charset=utf-8", "cache-control": "no-store" });
        res.end(JSON.stringify({ path: p }));
      }, delay);
      return;
    }

    if (url.pathname === "/api/ws-stats") {
      res.writeHead(200, { "content-type": "application/json; charset=utf-8", "cache-control": "no-store" });
      res.end(JSON.stringify({ activeWsCount: activeSockets.size, totalWsOpened }));
      return;
    }

    if (url.pathname === "/api/ws-reset") {
      for (const s of activeSockets) {
        try {
          s.destroy();
        } catch {}
      }
      activeSockets.clear();
      totalWsOpened = 0;
      res.writeHead(200, { "content-type": "application/json; charset=utf-8" });
      res.end(JSON.stringify({ ok: true }));
      return;
    }

    res.writeHead(404);
    res.end("not found");
  });

  // Minimal RFC 6455 WebSocket upgrade handler (zero external ws dependency)
  server.on("upgrade", (req, socket) => {
    const key = req.headers["sec-websocket-key"];
    if (!key) {
      socket.destroy();
      return;
    }
    const accept = crypto
      .createHash("sha1")
      .update(key + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11")
      .digest("base64");
    socket.write(
      "HTTP/1.1 101 Switching Protocols\r\n" +
        "Upgrade: websocket\r\n" +
        "Connection: Upgrade\r\n" +
        `Sec-WebSocket-Accept: ${accept}\r\n\r\n`
    );

    activeSockets.add(socket);
    totalWsOpened += 1;

    // Push a real RFC 6455 text frame so the browser receives real WebSocket data
    socket.write(encodeWsTextFrame(`tick:${totalWsOpened}`));

    socket.on("data", (buf) => {
      if (buf.length >= 2 && (buf[0] & 0x0f) === 0x08) {
        // Client sent WebSocket Close frame (opcode 8) -> echo close and close TCP cleanly
        try {
          socket.end(Buffer.from([0x88, 0x00]));
        } catch {}
        activeSockets.delete(socket);
      }
    });
    const cleanup = () => activeSockets.delete(socket);
    socket.on("close", cleanup);
    socket.on("end", cleanup);
    socket.on("error", cleanup);
  });

  return {
    server,
    getWsStats: () => ({ activeWsCount: activeSockets.size, totalWsOpened }),
    resetWsStats: () => {
      for (const s of activeSockets) {
        try {
          s.destroy();
        } catch {}
      }
      activeSockets.clear();
      totalWsOpened = 0;
    },
  };
}

// ---------------------------------------------------------------------------
// Live Browser Oracles (each returns { ok, detail } where ok=false means REAL BUG REPRODUCED)
// ---------------------------------------------------------------------------
async function runBrowserCase(page, baseUrl, wsUrl, caseId, variant, serverCtrl) {
  const tsFile = `${caseId}_${variant}.ts`;
  const modUrl = `/fixtures/${tsFile}?v=${Date.now()}_${Math.random()}`;
  serverCtrl.resetWsStats();
  await page.goto(baseUrl, { waitUntil: "domcontentloaded" });

  if (caseId === "01_ws_ctor") {
    return await page.evaluate(
      async ({ modUrl, wsUrl }) => {
        const { LiveWsClient } = await import(modUrl);
        const client = new LiveWsClient();
        let syncThrew = false;
        try {
          // Real WHATWG WebSocket throws SyntaxError DOMException synchronously on disallowed scheme!
          client.connect("ftp://invalid.example/ws");
        } catch (err) {
          syncThrew = err instanceof DOMException || err?.name === "SyntaxError";
        }
        const wedgedAfterThrow = client.isConnecting() && !client.hasSocket();
        // Now attempt a legitimate recovery connect to our real local RFC 6455 server
        const ws = client.connect(wsUrl);
        let received = null;
        if (ws) {
          received = await new Promise((resolve) => {
            const timer = setTimeout(() => resolve(null), 1500);
            ws.onmessage = (ev) => {
              clearTimeout(timer);
              resolve(String(ev.data));
            };
            ws.onerror = () => {
              clearTimeout(timer);
              resolve(null);
            };
          });
        }
        client.close();
        const ok = syncThrew && !wedgedAfterThrow && received === "tick:1";
        return {
          ok,
          detail: { syncThrew, wedgedAfterThrow, recoveryConnected: ws !== null, received },
        };
      },
      { modUrl, wsUrl }
    );
  }

  if (caseId === "02_react_stale_closure") {
    return await page.evaluate(async ({ modUrl }) => {
      const { ProfileViewer } = await import(modUrl);
      const React = window.React;
      const ReactDOM = window.ReactDOM;
      const rootEl = document.getElementById("root");
      const root = ReactDOM.createRoot(rootEl);

      // Render slow selection first (220ms), then switch to fast selection (20ms) 25ms later
      root.render(React.createElement(ProfileViewer, { profileId: "slow-old", delayMs: 220 }));
      await new Promise((r) => setTimeout(r, 25));
      root.render(React.createElement(ProfileViewer, { profileId: "fast-new", delayMs: 20 }));

      // Wait for fast response to render
      await new Promise((r) => setTimeout(r, 90));
      const midText = document.getElementById("profile-out")?.textContent;

      // Wait for the stale slow response to arrive and see if it clobbers the real DOM!
      await new Promise((r) => setTimeout(r, 220));
      const finalText = document.getElementById("profile-out")?.textContent;
      root.unmount();

      const ok = midText === "profile:fast-new" && finalText === "profile:fast-new";
      return { ok, detail: { midText, finalText } };
    }, { modUrl });
  }

  if (caseId === "03_react_strictmode_ws") {
    const browserRes = await page.evaluate(
      async ({ modUrl, wsUrl }) => {
        const { LiveTicker } = await import(modUrl);
        const React = window.React;
        const ReactDOM = window.ReactDOM;
        const rootEl = document.getElementById("root");
        const root = ReactDOM.createRoot(rootEl);

        // Real React 18 <StrictMode> double-invokes mount -> cleanup -> mount!
        root.render(
          React.createElement(
            React.StrictMode,
            null,
            React.createElement(LiveTicker, { wsUrl })
          )
        );
        await new Promise((r) => setTimeout(r, 220));
        const renderedMsg = document.getElementById("ticker-out")?.textContent;
        root.unmount();
        await new Promise((r) => setTimeout(r, 180));
        return { renderedMsg };
      },
      { modUrl, wsUrl }
    );
    const stats = serverCtrl.getWsStats();
    const ok = stats.totalWsOpened >= 2 && stats.activeWsCount === 0 && /^tick:\d+$/.test(browserRes.renderedMsg || "");
    return {
      ok,
      detail: {
        renderedMsg: browserRes.renderedMsg,
        totalWsOpenedUnderStrictMode: stats.totalWsOpened,
        leakedOpenSocketsAfterUnmount: stats.activeWsCount,
      },
    };
  }

  if (caseId === "04_vue3_scope_leak") {
    return await page.evaluate(async ({ modUrl }) => {
      const { useHeartbeatPoller } = await import(modUrl);
      const Vue = window.Vue;
      let ticksBeforeStop = 0;
      let ticksAfterStop = 0;
      let stopped = false;

      const scope = Vue.effectScope();
      scope.run(() => {
        useHeartbeatPoller(() => {
          if (stopped) ticksAfterStop += 1;
          else ticksBeforeStop += 1;
        });
      });

      await new Promise((r) => setTimeout(r, 90));
      stopped = true;
      scope.stop();
      await new Promise((r) => setTimeout(r, 120));

      const ok = ticksBeforeStop >= 2 && ticksAfterStop === 0;
      return { ok, detail: { ticksBeforeStop, ticksAfterStop } };
    }, { modUrl });
  }

  if (caseId === "05_react_error_boundary") {
    return await page.evaluate(async ({ modUrl }) => {
      const { RecoveryBoundary } = await import(modUrl);
      const React = window.React;
      const ReactDOM = window.ReactDOM;
      const rootEl = document.getElementById("root");
      const root = ReactDOM.createRoot(rootEl);

      let shouldThrow = true;
      function FlakyChild() {
        if (shouldThrow) {
          throw new Error("render-boom");
        }
        return React.createElement("span", { id: "child-ok" }, "healthy");
      }

      const boundaryRef = React.createRef();
      root.render(
        React.createElement(
          RecoveryBoundary,
          { ref: boundaryRef },
          React.createElement(FlakyChild, null)
        )
      );
      await new Promise((r) => setTimeout(r, 60));
      const fallbackText = document.getElementById("eb-fallback")?.textContent ?? null;

      // Trigger recovery retry: child now succeeds, boundary calls reset()
      shouldThrow = false;
      boundaryRef.current.reset();
      await new Promise((r) => setTimeout(r, 60));
      const okEl = document.getElementById("eb-ok");
      const recoveredChild = document.getElementById("child-ok")?.textContent ?? null;
      const staleErrorAttr = okEl?.getAttribute("data-stale-error") ?? null;
      const stateAfterReset = {
        hasError: boundaryRef.current.state.hasError,
        hasLastError: boundaryRef.current.state.lastError !== null,
      };
      root.unmount();

      const ok =
        fallbackText === "Error: render-boom" &&
        recoveredChild === "healthy" &&
        staleErrorAttr === "none" &&
        stateAfterReset.hasError === false &&
        stateAfterReset.hasLastError === false;
      return {
        ok,
        detail: { fallbackText, recoveredChild, staleErrorAttr, stateAfterReset },
      };
    }, { modUrl });
  }

  if (caseId === "06_async_router") {
    return await page.evaluate(async ({ modUrl }) => {
      const { createBrowserRouter } = await import(modUrl);
      const router = createBrowserRouter();

      // Start slow async navigation via real browser fetch; custom loader does not propagate signal
      const navPromise = router.navigate("/settings", async () => {
        const res = await fetch("/api/route?path=%2Fsettings&delay=120");
        return await res.json();
      });

      await new Promise((r) => setTimeout(r, 25));
      router.destroy();
      await navPromise;

      const snap = router.snapshot();
      const ok = snap.destroyed === true && snap.activeRoute === null && snap.hasController === false;
      return { ok, detail: snap };
    }, { modUrl });
  }

  throw new Error(`Unknown caseId: ${caseId}`);
}

// ---------------------------------------------------------------------------
// ILVM CLI OFF vs ON Evaluation
// ---------------------------------------------------------------------------
function runIlvmScanAndCheck(ilvmBin, fixturePath, spec, v06FrontendOn) {
  const env = {
    ...process.env,
    ILVM_FRONTEND_V06: v06FrontendOn ? "1" : "0",
  };
  const t0 = performance.now();
  const scanProc = spawnSync(ilvmBin, ["fsm-scan", fixturePath, "--ast", "--format", "json"], {
    env,
    encoding: "utf8",
  });
  const scanMs = performance.now() - t0;
  let scanJson = { findings: [] };
  try {
    scanJson = JSON.parse(scanProc.stdout || "{}");
  } catch {}
  const astFindings = (scanJson.findings || []).filter((f) => {
    const kind = String(f.kind || "");
    return spec.astKinds.includes(kind);
  });

  let checkViolations = [];
  let checkMs = 0;
  if (spec.runFsmCheck) {
    const t1 = performance.now();
    const args = [
      "fsm-check",
      fixturePath,
      "--type",
      spec.typeName,
      "--format",
      "json",
      "--concurrency",
      String(spec.concurrency || 1),
    ];
    const chkProc = spawnSync(ilvmBin, args, { env, encoding: "utf8" });
    checkMs = performance.now() - t1;
    try {
      const parsed = JSON.parse(chkProc.stdout || "{}");
      const results = Array.isArray(parsed) ? parsed : parsed.results || [parsed];
      for (const r of results) {
        const vs = r.violations || [];
        for (const v of vs) {
          if (spec.checkFilter(v)) {
            checkViolations.push({ kind: v.kind, id: v.id });
          }
        }
      }
    } catch {}
  }

  const detected = astFindings.length > 0 || checkViolations.length > 0;
  return {
    detected,
    astFindings: astFindings.map((f) => ({ kind: f.kind, patterns: f.patterns || [] })),
    checkViolations,
    scanMs: Number(scanMs.toFixed(2)),
    checkMs: Number(checkMs.toFixed(2)),
  };
}

// Non-contaminated TS OSS precision sweep on cached Dev + Val1 files ONLY (NEVER touches holdout2!)
function sweepCachedDevVal1Ts(ilvmBin) {
  const manifests = [
    path.join(REPO_ROOT, "benchmarks/oss_eval/manifest.json"),
    path.join(REPO_ROOT, "benchmarks/oss_eval/holdout_manifest.json"),
  ];
  const cacheDir = path.join(REPO_ROOT, "benchmarks/oss_eval/.cache");
  const tsFiles = [];
  for (const mpath of manifests) {
    if (!fs.existsSync(mpath)) continue;
    const data = JSON.parse(fs.readFileSync(mpath, "utf8"));
    for (const c of data.cases || []) {
      const lang = String(c.language || "").toLowerCase();
      if (lang !== "typescript" && lang !== "javascript" && lang !== "ts" && lang !== "js") {
        continue;
      }
      const cdir = path.join(cacheDir, c.id);
      if (!fs.existsSync(cdir)) continue;
      for (const ent of fs.readdirSync(cdir)) {
        if (/\.(ts|tsx|js|jsx|mjs|cjs)$/.test(ent)) {
          tsFiles.push(path.join(cdir, ent));
        }
      }
    }
  }
  tsFiles.sort();

  if (tsFiles.length === 0) {
    return { files: 0, off: null, on: null };
  }

  const runMode = (on) => {
    const env = { ...process.env, ILVM_FRONTEND_V06: on ? "1" : "0" };
    let totalMs = 0;
    let totalFindings = 0;
    let nonImplicitFindings = 0;
    const byKind = {};
    for (const fpath of tsFiles) {
      const t0 = performance.now();
      const proc = spawnSync(ilvmBin, ["fsm-scan", fpath, "--ast", "--format", "json"], {
        env,
        encoding: "utf8",
        maxBuffer: 16 * 1024 * 1024,
      });
      totalMs += performance.now() - t0;
      try {
        const parsed = JSON.parse(proc.stdout || "{}");
        for (const f of parsed.findings || []) {
          totalFindings += 1;
          const k = String(f.kind || "Unknown");
          byKind[k] = (byKind[k] || 0) + 1;
          if (k !== "ImplicitFsm" && k !== "IMPLICIT_FSM") {
            nonImplicitFindings += 1;
          }
        }
      } catch {}
    }
    return {
      totalFindings,
      nonImplicitFindings,
      byKind,
      wallMs: Number(totalMs.toFixed(1)),
    };
  };

  return {
    files: tsFiles.length,
    off: runMode(false),
    on: runMode(true),
  };
}

const CASES = [
  {
    id: "01_ws_ctor",
    label: "WHATWG Sync `new WebSocket` Throw State Tear",
    typeName: "LiveWsClient",
    astKinds: ["EarlyReturnStateTear", "EARLY_RETURN_STATE_TEAR"],
    runFsmCheck: true,
    concurrency: 1,
    checkFilter: (v) => String(v.id || "").startsWith("INV_USER"),
  },
  {
    id: "02_react_stale_closure",
    label: "React 18 `useEffect` Inner Async IIFE Stale-Closure Race",
    typeName: "useProfileLoader",
    astKinds: ["AsyncAwaitCancelUnsafe", "ASYNC_AWAIT_CANCEL_UNSAFE"],
    runFsmCheck: false,
    concurrency: 1,
    checkFilter: () => false,
  },
  {
    id: "03_react_strictmode_ws",
    label: "React 18 `<StrictMode>` `useEffect` Uncleaned WebSocket Leak",
    typeName: "useLiveTicker",
    astKinds: ["AsymmetricCleanup", "ASYMMETRIC_CLEANUP"],
    runFsmCheck: false,
    concurrency: 1,
    checkFilter: () => false,
  },
  {
    id: "04_vue3_scope_leak",
    label: "Vue 3 Composable `watchEffect` Missing `onScopeDispose` Timer Leak",
    typeName: "useHeartbeatPoller",
    astKinds: ["AsymmetricCleanup", "ASYMMETRIC_CLEANUP"],
    runFsmCheck: false,
    concurrency: 1,
    checkFilter: () => false,
  },
  {
    id: "05_react_error_boundary",
    label: "React 18 `ErrorBoundary` `state`/`setState`/`getDerivedStateFromError` Retry Tear",
    typeName: "RecoveryBoundary",
    astKinds: [],
    runFsmCheck: true,
    concurrency: 1,
    checkFilter: (v) => String(v.id || "").startsWith("INV_USER"),
  },
  {
    id: "06_async_router",
    label: "Async Browser Router `AbortController` Post-Await / Destroy Race",
    typeName: "createBrowserRouter",
    astKinds: ["AsyncAwaitCancelUnsafe", "ASYNC_AWAIT_CANCEL_UNSAFE"],
    runFsmCheck: true,
    concurrency: 2,
    checkFilter: (v) => String(v.id || "").startsWith("INV_USER"),
  },
];

async function main() {
  const args = parseArgs(process.argv);
  if (!fs.existsSync(args.ilvmBin)) {
    throw new Error(`ilvm binary not found at ${args.ilvmBin}`);
  }
  const executablePath = findChromiumExecutable();
  const serverCtrl = createTestServer();

  await new Promise((resolve) => serverCtrl.server.listen(0, "127.0.0.1", resolve));
  const { port } = serverCtrl.server.address();
  const baseUrl = `http://127.0.0.1:${port}/`;
  const wsUrl = `ws://127.0.0.1:${port}/ws`;

  const browser = await chromium.launch({
    headless: true,
    ...(executablePath ? { executablePath } : {}),
  });

  const results = [];
  try {
    const context = await browser.newContext();
    const page = await context.newPage();

    for (const spec of CASES) {
      const buggyPath = path.join(FIXTURES_DIR, `${spec.id}_buggy.ts`);
      const fixedPath = path.join(FIXTURES_DIR, `${spec.id}_fixed.ts`);

      // 1. Real Chromium execution (Red on buggy -> Green on fixed)
      const browserBuggy = await runBrowserCase(page, baseUrl, wsUrl, spec.id, "buggy", serverCtrl);
      const browserFixed = await runBrowserCase(page, baseUrl, wsUrl, spec.id, "fixed", serverCtrl);

      // 2. ILVM OFF vs ON on the exact same TypeScript fixture files
      const ilvmOffBuggy = runIlvmScanAndCheck(args.ilvmBin, buggyPath, spec, false);
      const ilvmOffFixed = runIlvmScanAndCheck(args.ilvmBin, fixedPath, spec, false);
      const ilvmOnBuggy = runIlvmScanAndCheck(args.ilvmBin, buggyPath, spec, true);
      const ilvmOnFixed = runIlvmScanAndCheck(args.ilvmBin, fixedPath, spec, true);

      results.push({
        id: spec.id,
        label: spec.label,
        type_name: spec.typeName,
        playwright_live: {
          buggy_reproduced_red: !browserBuggy.ok,
          fixed_verified_green: browserFixed.ok,
          buggy_detail: browserBuggy.detail,
          fixed_detail: browserFixed.detail,
        },
        ilvm_off: {
          tp: ilvmOffBuggy.detected,
          fp: ilvmOffFixed.detected,
          buggy: ilvmOffBuggy,
          fixed: ilvmOffFixed,
        },
        ilvm_on: {
          tp: ilvmOnBuggy.detected,
          fp: ilvmOnFixed.detected,
          buggy: ilvmOnBuggy,
          fixed: ilvmOnFixed,
        },
      });
    }
    await context.close();
  } finally {
    await browser.close();
    serverCtrl.server.close();
  }

  const tsOssSweep = sweepCachedDevVal1Ts(args.ilvmBin);

  const summary = {
    total_cases: results.length,
    playwright_buggy_red: results.filter((r) => r.playwright_live.buggy_reproduced_red).length,
    playwright_fixed_green: results.filter((r) => r.playwright_live.fixed_verified_green).length,
    ilvm_off_tp: results.filter((r) => r.ilvm_off.tp).length,
    ilvm_off_fp: results.filter((r) => r.ilvm_off.fp).length,
    ilvm_on_tp: results.filter((r) => r.ilvm_on.tp).length,
    ilvm_on_fp: results.filter((r) => r.ilvm_on.fp).length,
  };
  summary.ilvm_off_recall_pct = Number(((100 * summary.ilvm_off_tp) / summary.total_cases).toFixed(1));
  summary.ilvm_on_recall_pct = Number(((100 * summary.ilvm_on_tp) / summary.total_cases).toFixed(1));
  summary.ilvm_off_specificity_pct = Number(((100 * (summary.total_cases - summary.ilvm_off_fp)) / summary.total_cases).toFixed(1));
  summary.ilvm_on_specificity_pct = Number(((100 * (summary.total_cases - summary.ilvm_on_fp)) / summary.total_cases).toFixed(1));

  const payload = {
    issue: 14,
    generated_at: new Date().toISOString(),
    environment: {
      node_version: process.version,
      chromium_executable: executablePath || "playwright-default",
      react_version: JSON.parse(fs.readFileSync(path.join(NODE_MODULES_DIR, "react/package.json"), "utf8")).version,
      vue_version: JSON.parse(fs.readFileSync(path.join(NODE_MODULES_DIR, "vue/package.json"), "utf8")).version,
      playwright_core_version: JSON.parse(fs.readFileSync(path.join(NODE_MODULES_DIR, "playwright-core/package.json"), "utf8")).version,
    },
    summary,
    dev_val1_ts_oss_sweep: tsOssSweep,
    cases: results,
  };

  fs.mkdirSync(path.dirname(args.out), { recursive: true });
  fs.writeFileSync(args.out, JSON.stringify(payload, null, 2) + "\n", "utf8");

  console.log("=== ILVM ISSUE #14 REAL-BROWSER PLAYWRIGHT & OFF/ON ABLATION SUITE ===");
  console.log(`Browser: Chromium (${payload.environment.chromium_executable})`);
  console.log(`Runtimes: React ${payload.environment.react_version}, Vue ${payload.environment.vue_version}, Node ${payload.environment.node_version}`);
  console.log(
    `Playwright Live Verification: Buggy RED = ${summary.playwright_buggy_red}/${summary.total_cases}, Fixed GREEN = ${summary.playwright_fixed_green}/${summary.total_cases}`
  );
  console.log(
    `ILVM OFF (ILVM_FRONTEND_V06=0): TP=${summary.ilvm_off_tp}/${summary.total_cases} (${summary.ilvm_off_recall_pct}% Rec) | FP=${summary.ilvm_off_fp}/${summary.total_cases} (${summary.ilvm_off_specificity_pct}% Spec)`
  );
  console.log(
    `ILVM ON  (ILVM_FRONTEND_V06=1): TP=${summary.ilvm_on_tp}/${summary.total_cases} (${summary.ilvm_on_recall_pct}% Rec) | FP=${summary.ilvm_on_fp}/${summary.total_cases} (${summary.ilvm_on_specificity_pct}% Spec)`
  );
  for (const r of results) {
    console.log(
      `  [${r.id}] PW(red=${r.playwright_live.buggy_reproduced_red ? "PASS" : "FAIL"}, green=${r.playwright_live.fixed_verified_green ? "PASS" : "FAIL"}) | OFF(TP=${r.ilvm_off.tp ? 1 : 0}, FP=${r.ilvm_off.fp ? 1 : 0}) -> ON(TP=${r.ilvm_on.tp ? 1 : 0}, FP=${r.ilvm_on.fp ? 1 : 0})`
    );
  }
  if (tsOssSweep.files > 0) {
    console.log(
      `Dev+Val1 TS OSS Sweep (${tsOssSweep.files} TS/JS files): OFF non-implicit=${tsOssSweep.off.nonImplicitFindings} (${tsOssSweep.off.wallMs}ms) -> ON non-implicit=${tsOssSweep.on.nonImplicitFindings} (${tsOssSweep.on.wallMs}ms)`
    );
  }
  console.log(`Saved snapshot -> ${args.out}`);

  if (
    summary.playwright_buggy_red !== summary.total_cases ||
    summary.playwright_fixed_green !== summary.total_cases ||
    summary.ilvm_on_tp !== summary.total_cases ||
    summary.ilvm_on_fp !== 0
  ) {
    process.exitCode = 1;
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
