/**
 * Live runtime reproduction PoC for modelcontextprotocol/typescript-sdk:
 *   - Dev Bug D1: WebStandardStreamableHTTPServerTransport.close() omits _requestToStreamMapping.clear()
 *   - Dev Bug D2: JSON-response mode send() throws without cleaning _requestResponseMap & _requestToStreamMapping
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

// --- Bug D1 ---
{
  const transport = new WebStandardStreamableHTTPServerTransport({ sessionIdGenerator: () => "sess-1" });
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
  console.log("[D1] AFTER close():", {
    streamMapping: transport._streamMapping.size,
    requestResponseMap: transport._requestResponseMap.size,
    requestToStreamMapping: transport._requestToStreamMapping.size,
  });
  if (transport._requestToStreamMapping.size !== 1) process.exit(1);
}

// --- Bug D2 ---
{
  const transport = new WebStandardStreamableHTTPServerTransport({
    sessionIdGenerator: undefined,
    enableJsonResponse: true,
  });
  await transport.start();
  transport.onmessage = () => {};
  const req = new Request("http://localhost/mcp", {
    method: "POST",
    headers: { "content-type": "application/json", accept: "application/json, text/event-stream" },
    body: JSON.stringify({
      jsonrpc: "2.0",
      id: 99,
      method: "initialize",
      params: { protocolVersion: "2025-03-26", capabilities: {}, clientInfo: { name: "poc", version: "1" } },
    }),
  });
  void transport.handleRequest(req);
  await new Promise((r) => setTimeout(r, 10));
  const streamId = transport._requestToStreamMapping.get(99);
  transport._streamMapping.delete(streamId);

  let threw = null;
  try {
    await transport.send(
      { jsonrpc: "2.0", id: 99, result: { protocolVersion: "2025-03-26", capabilities: {}, serverInfo: { name: "s", version: "1" } } },
      { relatedRequestId: 99 }
    );
  } catch (e) {
    threw = e.message;
  }
  console.log("[D2] AFTER JSON-mode send() throw:", {
    threw,
    requestResponseMap: transport._requestResponseMap.size,
    requestToStreamMapping: transport._requestToStreamMapping.size,
  });
  if (!threw || transport._requestResponseMap.size !== 1 || transport._requestToStreamMapping.size !== 1) process.exit(1);
}
