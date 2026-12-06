/**
 * Live runtime reproduction PoC for redis/node-redis:
 *   - Dev Bug D3: RedisClusterSlots.destroy() and close() leak cursorBindings and scanCursors
 *
 * Usage:
 *   REDIS_CLUSTER_SLOTS_ENTRY=/path/to/dist/lib/cluster/cluster-slots.js node repro_redis_cluster_slots.cjs
 */

const entry = process.env.REDIS_CLUSTER_SLOTS_ENTRY;
if (!entry) {
  console.error("Set REDIS_CLUSTER_SLOTS_ENTRY to compiled cluster-slots.js");
  process.exit(2);
}

const RedisClusterSlots = require(entry).default;

const slots = new RedisClusterSlots({ rootNodes: [{ url: "redis://127.0.0.1:6379" }] }, () => {});
const tok1 = slots.mintCursorToken();
const tok2 = slots.mintCursorToken();
slots.bindCursor(tok1, { address: "10.0.0.1:6379", serverCursor: "42", label: "FT.AGGREGATE" });
slots.bindScanCursor(tok2, "10.0.0.1:6379", "99", new Set(["10.0.0.1:6379"]), "SCAN");

slots.destroy();
(async () => {
  await slots.close();
  console.log("[D3] AFTER destroy() & await close():", {
    cursorBindingLeaked: slots.lookupCursor(tok1)?.address ?? null,
    scanCursorLeaked: slots.lookupScanCursor(tok2)?.address ?? null,
  });
  if (!slots.lookupCursor(tok1) || !slots.lookupScanCursor(tok2)) process.exit(1);
})();
