/**
 * Live runtime reproduction PoC for socketio/socket.io (`socket.io-adapter`):
 *   - Hold-Out Bug H3: ClusterAdapterWithHeartbeat.close() leaks customRequests,
 *     nodesMap, and live ref'd NodeJS.Timeout handles on the event loop.
 *   - Hold-Out Bug H4: SessionAwareAdapter constructor leaks an un-clearable
 *     setInterval closure that pins closed adapters in heap forever.
 *
 * Usage:
 *   SOCKETIO_ADAPTER_ENTRY=/path/to/socket.io-adapter/dist/index.js node --expose-gc repro_socketio_adapters.cjs
 */

const entry = process.env.SOCKETIO_ADAPTER_ENTRY;
if (!entry) {
  console.error("Set SOCKETIO_ADAPTER_ENTRY to compiled socket.io-adapter dist/index.js");
  process.exit(2);
}

const { ClusterAdapterWithHeartbeat, SessionAwareAdapter } = require(entry);

class TestClusterAdapter extends ClusterAdapterWithHeartbeat {
  constructor(nsp, opts) {
    super(nsp, opts);
  }
  doPublish() {
    return Promise.resolve("0");
  }
  doPublishResponse() {
    return Promise.resolve();
  }
}

const fakeNsp = {
  name: "/",
  sockets: new Map(),
  server: { encoder: {}, opts: { connectionStateRecovery: { maxDisconnectionDuration: 120000 } } },
};

// --- Bug H3: ClusterAdapterWithHeartbeat.close() ---
const adapter = new TestClusterAdapter(fakeNsp, { heartbeatInterval: 5000, heartbeatTimeout: 10000 });
adapter.onMessage({ uid: "peer-node-1", type: 6 /* INITIAL_HEARTBEAT */ });
adapter.serverSideEmit(["ping", () => {}]);
adapter.close();

const leakedTimeouts = process.getActiveResourcesInfo().filter((r) => r === "Timeout").length;
console.log("[H3] ClusterAdapterWithHeartbeat AFTER close():", {
  nodesMapSize: adapter.nodesMap.size,
  customRequestsSize: adapter.customRequests.size,
  activeRefdTimeouts: leakedTimeouts,
});
for (const req of adapter.customRequests.values()) clearTimeout(req.timeout);

// --- Bug H4: SessionAwareAdapter ---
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

const refs = [];
for (let i = 0; i < 5; i++) {
  let a = new SessionAwareAdapter(fakeNsp);
  a.persistSession({ pid: `pid-${i}`, sid: `sid-${i}`, rooms: [], data: { payload: Buffer.alloc(65536) } });
  refs.push(new WeakRef(a));
  a.close();
  a = null;
}

if (typeof global.gc === "function") {
  global.gc();
  global.gc();
}
const stillAlive = refs.filter((r) => r.deref() !== undefined).length;
console.log("[H4] SessionAwareAdapter AFTER close() x5 + GC:", {
  unclearedIntervals: liveIntervals.size,
  gcRetainedAdapters: `${stillAlive}/5`,
});
for (const h of liveIntervals) origClearInterval(h);

if (adapter.nodesMap.size !== 1 || adapter.customRequests.size !== 1 || leakedTimeouts < 1 || stillAlive !== 5) {
  process.exit(1);
}
