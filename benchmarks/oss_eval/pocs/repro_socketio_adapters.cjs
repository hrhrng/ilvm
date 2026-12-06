/**
 * True E2E runtime reproduction PoC for socketio/socket.io:
 *   - Bug #2 (SessionAwareAdapter): real `new Server({ connectionStateRecovery, cleanupEmptyChildNamespaces: true })`
 *     + live WebSocket clients connecting/disconnecting to dynamic `/room-*` namespaces -> Socket.IO deletes
 *     every empty child namespace and calls `namespace.adapter.close()`, yet 3/3 `SessionAwareAdapter` instances
 *     remain GC-pinned forever by leaked anonymous `setInterval` closures.
 *   - Bug #3 (ClusterAdapterWithHeartbeat): real `new Server({ adapter })` + `io.serverSideEmit("ping", ack)`
 *     + `await io.close()` -> `close()` clears heartbeatTimer & cleanupTimer but leaves customRequests,
 *     nodesMap, and an active ref'd NodeJS.Timeout on the event loop.
 *
 * Usage (with `socket.io` + `socket.io-client` + `socket.io-adapter` installed):
 *   node --expose-gc repro_socketio_adapters.cjs
 */

const { createServer } = require("http");
const { Server } = require("socket.io");
const { io: Client } = require("socket.io-client");
const { ClusterAdapterWithHeartbeat } = require("socket.io-adapter");

async function reproSessionAwareAdapterE2E() {
  const httpServer = createServer();
  const io = new Server(httpServer, {
    connectionStateRecovery: { maxDisconnectionDuration: 120000 },
    cleanupEmptyChildNamespaces: true,
  });
  io.of(/^\/room-\d+$/).on("connection", (socket) => {
    socket.emit("ready");
  });

  await new Promise((r) => httpServer.listen(0, "127.0.0.1", r));
  const { port } = httpServer.address();

  const origSetInterval = global.setInterval;
  const origClearInterval = global.clearInterval;
  const liveIntervals = new Set();
  global.setInterval = (...args) => {
    const h = origSetInterval(...args);
    liveIntervals.add(h);
    return h;
  };
  global.clearInterval = (h) => {
    liveIntervals.delete(h);
    return origClearInterval(h);
  };

  const adapterRefs = [];
  for (let i = 0; i < 3; i++) {
    const c = Client(`http://127.0.0.1:${port}/room-${i}`, { transports: ["websocket"] });
    await new Promise((r) => c.once("ready", r));
    const nsp = io._nsps.get(`/room-${i}`);
    adapterRefs.push(new WeakRef(nsp.adapter));
    c.disconnect();
    while (io._nsps.has(`/room-${i}`)) {
      await new Promise((r) => setTimeout(r, 10));
    }
  }

  await new Promise((r) => setTimeout(r, 50));
  if (typeof global.gc === "function") {
    global.gc();
    global.gc();
  }

  const remainingDynamicNsps = [...io._nsps.keys()].filter((k) => k.startsWith("/room-")).length;
  const retained = adapterRefs.filter((r) => r.deref() !== undefined).length;
  console.log("[E2E Socket.IO Bug #2 - SessionAwareAdapter + cleanupEmptyChildNamespaces]:", {
    remainingDynamicNsps,
    leakedIntervals: liveIntervals.size,
    gcRetainedAdapters: `${retained}/3`,
  });

  await io.close();
  global.setInterval = origSetInterval;
  global.clearInterval = origClearInterval;
  for (const h of liveIntervals) origClearInterval(h);

  if (remainingDynamicNsps !== 0 || retained !== 3 || liveIntervals.size < 3) {
    process.exit(1);
  }
}

async function reproClusterAdapterCloseE2E() {
  class MinimalClusterAdapter extends ClusterAdapterWithHeartbeat {
    constructor(nsp) {
      super(nsp, { heartbeatInterval: 5000, heartbeatTimeout: 10000 });
    }
    doPublish() {
      return Promise.resolve("0");
    }
    doPublishResponse() {
      return Promise.resolve();
    }
  }

  const httpServer = createServer();
  const io = new Server(httpServer, { adapter: MinimalClusterAdapter });
  const adapter = io.of("/").adapter;

  // Simulate peer node discovery via normal cluster heartbeat message
  adapter.onMessage({ uid: "peer-node-1", type: 6 /* INITIAL_HEARTBEAT */ });
  // Issue standard public serverSideEmit with ack, then shut down Server via public io.close()
  io.serverSideEmit("ping", () => {});
  await io.close();

  const activeRefdTimeouts = process.getActiveResourcesInfo().filter((r) => r === "Timeout").length;
  console.log("[E2E Socket.IO Bug #3 - ClusterAdapterWithHeartbeat after io.close()]:", {
    nodesMapSize: adapter.nodesMap.size,
    customRequestsSize: adapter.customRequests.size,
    activeRefdTimeouts,
  });

  for (const req of adapter.customRequests.values()) clearTimeout(req.timeout);
  if (adapter.nodesMap.size !== 1 || adapter.customRequests.size !== 1 || activeRefdTimeouts < 1) {
    process.exit(1);
  }
}

(async () => {
  await reproSessionAwareAdapterE2E();
  await reproClusterAdapterCloseE2E();
})();
