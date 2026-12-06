#!/usr/bin/env python3
"""
Live runtime reproduction PoC for modelcontextprotocol/python-sdk:
  - Hold-Out Bug H1: ClientSessionGroup._establish_session() leaks transport on
    asyncio.CancelledError (BaseException bypasses `except Exception:`) and leaves
    a zombie entry in _session_exit_stacks if enter_async_context() raises.
  - Hold-Out Bug H2: ClientSessionGroup.__aexit__() never clears its 6 registries
    (_sessions, _session_exit_stacks, _tools, _tool_to_session, _prompts, _resources).

Usage (with upstream modelcontextprotocol/python-sdk installed in a Python 3.11+ env):
  python3 repro_mcp_py_session_group.py
"""

import asyncio
import contextlib
from unittest.mock import patch

import anyio
import mcp
from mcp import types
from mcp.client.session_group import ClientSessionGroup, StdioServerParameters
from mcp.shared.message import SessionMessage


async def main() -> None:
    # --- Bug H1a: CancelledError (BaseException) bypasses `except Exception:` ---
    transport_entered = False
    transport_closed = False

    @contextlib.asynccontextmanager
    async def hanging_stdio(_params):
        nonlocal transport_entered, transport_closed
        transport_entered = True
        c2s_send, c2s_recv = anyio.create_memory_object_stream(16)
        s2c_send, s2c_recv = anyio.create_memory_object_stream(16)
        try:
            yield s2c_recv, c2s_send
        finally:
            transport_closed = True
            await c2s_send.aclose()
            await c2s_recv.aclose()
            await s2c_send.aclose()
            await s2c_recv.aclose()

    async with ClientSessionGroup() as g1:
        with patch("mcp.stdio_client", hanging_stdio):
            t = asyncio.create_task(g1.connect_to_server(StdioServerParameters(command="true")))
            await asyncio.sleep(0.05)
            t.cancel()
            try:
                await t
            except asyncio.CancelledError:
                pass
    print(f"[REPRO 1 - CancelledError leak] transport_entered={transport_entered}, transport_closed={transport_closed}")
    assert transport_entered and not transport_closed

    # --- Helper in-memory MCP server for H1b and H2 ---
    @contextlib.asynccontextmanager
    async def working_stdio(_params):
        c2s_send, c2s_recv = anyio.create_memory_object_stream(16)
        s2c_send, s2c_recv = anyio.create_memory_object_stream(16)

        async def srv():
            async for msg in c2s_recv:
                req = msg.message
                if isinstance(req, types.JSONRPCRequest):
                    if req.method == "initialize":
                        res = types.InitializeResult(
                            protocolVersion=(req.params or {}).get("protocolVersion", "2025-11-25"),
                            capabilities=types.ServerCapabilities(tools=types.ToolsCapability()),
                            serverInfo=types.Implementation(name="poc", version="1.0"),
                        )
                    elif req.method == "tools/list":
                        res = types.ListToolsResult(
                            tools=[types.Tool(name="demo", description="d", inputSchema={"type": "object"})]
                        )
                    elif req.method == "prompts/list":
                        res = types.ListPromptsResult(prompts=[])
                    elif req.method == "resources/list":
                        res = types.ListResourcesResult(resources=[])
                    else:
                        continue
                    await s2c_send.send(
                        SessionMessage(
                            types.JSONRPCResponse(
                                jsonrpc="2.0",
                                id=req.id,
                                result=res.model_dump(by_alias=True, exclude_none=True),
                            )
                        )
                    )

        async with anyio.create_task_group() as tg:
            tg.start_soon(srv)
            try:
                yield s2c_recv, c2s_send
            finally:
                tg.cancel_scope.cancel()
                await c2s_send.aclose()
                await c2s_recv.aclose()
                await s2c_send.aclose()
                await s2c_recv.aclose()

    # --- Bug H1b: _establish_session mutates _session_exit_stacks before enter_async_context ---
    class FailingStack(contextlib.AsyncExitStack):
        async def enter_async_context(self, cm):
            raise RuntimeError("injected exit stack failure")

    g2 = ClientSessionGroup(exit_stack=FailingStack())
    with patch("mcp.stdio_client", working_stdio):
        try:
            await g2.connect_to_server(StdioServerParameters(command="true"))
        except RuntimeError:
            pass
    print(f"[REPRO 2 - _establish_session state tear] _session_exit_stacks len={len(g2._session_exit_stacks)} (expected 0)")
    assert len(g2._session_exit_stacks) == 1

    # --- Bug H2: __aexit__ never clears internal registries ---
    with patch("mcp.stdio_client", working_stdio):
        async with ClientSessionGroup() as g3:
            await g3.connect_to_server(StdioServerParameters(command="true"))
    stale_err = None
    try:
        await g3.call_tool("demo")
    except Exception as e:
        stale_err = f"{type(e).__name__}: {e}"
    print(
        f"[REPRO 3 - __aexit__ asymmetric cleanup] after exit: "
        f"sessions={len(g3.sessions)}, tools={list(g3.tools)}, "
        f"stacks={len(g3._session_exit_stacks)}, call_tool('demo') -> {stale_err}"
    )
    assert len(g3.sessions) == 1 and "demo" in g3.tools and len(g3._session_exit_stacks) == 1


if __name__ == "__main__":
    asyncio.run(main())
