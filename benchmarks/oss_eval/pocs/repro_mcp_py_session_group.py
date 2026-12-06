#!/usr/bin/env python3
"""
Zero-mock E2E runtime reproduction PoC for modelcontextprotocol/python-sdk:
  - Hold-Out Bug #1: ClientSessionGroup._establish_session() catches only
    `except Exception:` (src/mcp/client/session_group.py:368), completely
    bypassing `await session_stack.aclose()` on Python 3.8+ `asyncio.CancelledError`
    (which inherits from `BaseException`).

What this E2E test runs (ZERO mocks, ZERO private-field mutations):
  1. Uses public `ClientSessionGroup` + `StdioServerParameters` to spawn a real
     OS child process simulating an MCP server that hangs during `initialize()`.
  2. Cancels `connect_to_server()` via standard `asyncio.wait_for(..., timeout=0.5)`.
  3. Exits `async with ClientSessionGroup()`.
  4. Probes the OS kernel via `os.kill(child_pid, 0)` — confirming the child
     process is still alive as an orphan leak (and cleans it up with SIGKILL).

Usage (with unmodified upstream modelcontextprotocol/python-sdk installed):
  python3 repro_mcp_py_session_group.py
"""

import asyncio
import os
import signal
import sys
import tempfile

from mcp.client.session_group import ClientSessionGroup, StdioServerParameters


async def main() -> None:
    fd, pid_file = tempfile.mkstemp(prefix="mcp_poc_child_", suffix=".pid")
    os.close(fd)
    os.unlink(pid_file)

    child_code = (
        f"import os, time; "
        f"open({pid_file!r}, 'w').write(str(os.getpid())); "
        f"time.sleep(60)"
    )
    child_pid = None
    try:
        async with ClientSessionGroup() as group:
            try:
                await asyncio.wait_for(
                    group.connect_to_server(
                        StdioServerParameters(command=sys.executable, args=["-c", child_code])
                    ),
                    timeout=0.5,
                )
            except asyncio.TimeoutError:
                pass

        await asyncio.sleep(0.2)
        assert os.path.exists(pid_file), "child process never started"
        child_pid = int(open(pid_file).read().strip())

        alive = True
        try:
            os.kill(child_pid, 0)
        except ProcessLookupError:
            alive = False

        print(
            f"[E2E MCP-Python Bug #1] After asyncio.wait_for timeout + ClientSessionGroup exit: "
            f"child PID {child_pid} still alive = {alive} (expected False)"
        )
        assert alive, "Expected orphan child process leak on CancelledError!"
    finally:
        if child_pid is not None:
            try:
                os.kill(child_pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        if os.path.exists(pid_file):
            os.unlink(pid_file)


if __name__ == "__main__":
    asyncio.run(main())
