/**
 * Zero-private-mutation, public-API E2E reproduction PoC for modelcontextprotocol/typescript-sdk:
 *   - WebStandardStreamableHTTPServerTransport.close() omits `this._requestToStreamMapping.clear()`
 *     (packages/server/src/server/streamableHttp.ts:1121-1136), coupled with JSON-mode send()
 *     mutating `_requestResponseMap` before checking `!stream` (L1243-1255).
 *
 * Real production race (100% public API, ZERO private-field mutations):
 *   Client POSTs initialize -> server begins handling request -> server calls `await transport.close()` ->
 *   in-flight handler finishes and invokes public `await transport.send(response)`.
 *   - In SSE + EventStore mode: `send()` silently SUCCEEDS after `close()` and writes a ghost
 *     event into the external `eventStore.storeEvent()`.
 *   - In JSON-response mode: `send()` inserts into `_requestResponseMap` before throwing, leaving
 *     both maps populated on the closed transport.
 *
 * Usage:
 *   MCP_TS_SERVER_ENTRY=/path/to/packages/server/dist/index.mjs node repro_mcp_ts_streamable_http.mjs
 */

const entry = process.env.MCP_TS_SERVER_ENTRY;
if (!entry) {
  console.error("Set MCP_TS_SERVER_ENTRY to built @modelcontextprotocol/server dist/index.mjs");
  process.exit(2);
}

const { WebStandardStreamableHTTPServerTransport } = await import(entry);

// --- Path A: SSE + EventStore — observable external side effect after close() ---
{
  const storedEventsAfterClose = [];
  let closed = false;
  const eventStore = {
    async storeEvent(streamId, message) {
      if (closed) storedEventsAfterClose.push({ streamId, id: message.id });
      return `ev-${Date.now()}`;
    },
    async replayEventsAfter() {
      return "";
    },
    async getStreamIdForEventId() {
      return undefined;
    },
  };

  const transport = new WebStandardStreamableHTTPServerTransport({
    sessionIdGenerator: () => "sess-1",
    eventStore,
  });
  await transport.start();
  transport.onmessage = () => {};

  const initReq = new Request("http://localhost/mcp", {
    method: "POST",
    headers: { "content-type": "application/json", accept: "application/json, text/event-stream" },
    body: JSON.stringify({
      jsonrpc: "2.0",
      id: 1,
      method: "initialize",
      params: { protocolVersion: "2025-03-26", capabilities: {}, clientInfo: { name: "poc", version: "1" } },
    }),
  });
  await transport.handleRequest(initReq);
  await transport.close();
  closed = true;

  let sendThrew = null;
  try {
    await transport.send(
      {
        jsonrpc: "2.0",
        id: 1,
        result: { protocolVersion: "2025-03-26", capabilities: {}, serverInfo: { name: "s", version: "1" } },
      },
      { relatedRequestId: 1 }
    );
  } catch (e) {
    sendThrew = e.message;
  }
  console.log("[E2E MCP-TS SSE+EventStore] public send() after close():", {
    sendThrew,
    storedEventsAfterCloseCount: storedEventsAfterClose.length,
  });
  if (sendThrew !== null || storedEventsAfterClose.length !== 1) process.exit(1);
}

// --- Path B: JSON-response mode — public close() followed by in-flight public send() ---
{
  const transport = new WebStandardStreamableHTTPServerTransport({
    sessionIdGenerator: undefined,
    enableJsonResponse: true,
  });
  await transport.start();
  transport.onmessage = () => {};

  void transport.handleRequest(
    new Request("http://localhost/mcp", {
      method: "POST",
      headers: { "content-type": "application/json", accept: "application/json, text/event-stream" },
      body: JSON.stringify({
        jsonrpc: "2.0",
        id: 2,
        method: "initialize",
        params: { protocolVersion: "2025-03-26", capabilities: {}, clientInfo: { name: "poc", version: "1" } },
      }),
    })
  );
  await new Promise((r) => setTimeout(r, 10));
  await transport.close();

  let threw = null;
  try {
    await transport.send(
      {
        jsonrpc: "2.0",
        id: 2,
        result: { protocolVersion: "2025-03-26", capabilities: {}, serverInfo: { name: "s", version: "1" } },
      },
      { relatedRequestId: 2 }
    );
  } catch (e) {
    threw = e.message;
  }
  console.log("[E2E MCP-TS JSON mode] public send() after close():", {
    threw,
    requestResponseMapSize: transport._requestResponseMap.size,
    requestToStreamMappingSize: transport._requestToStreamMapping.size,
  });
  if (!threw || transport._requestResponseMap.size !== 1 || transport._requestToStreamMapping.size !== 1) {
    process.exit(1);
  }
}
