/**
 * @name Async cleanup inside `except Exception:` bypassed by `asyncio.CancelledError`
 * @description In Python 3.8+, `asyncio.CancelledError` inherits from `BaseException` rather
 *              than `Exception`. Cleaning up resources only inside `except Exception:` around
 *              an `await` (without `finally:` or `except BaseException:`) leaks resources on task cancellation.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/python/cancelled-error-bypass-cleanup
 * @tags reliability
 *       state-machine
 *       concurrency
 *       resource-leak
 */

import python
import lib.IlvmStateLifecycle

from Function fn, Try t, ExceptStmt ex, Call cleanupCall, Attribute cleanupAttr
where
  fn.isAsync() and
  t.getScope() = fn and
  exists(Await aw | t.getBody().getAnItem().getAChildNode*() = aw) and
  not exists(t.getFinalbody().getAnItem()) and
  not exists(ExceptStmt safeEx | safeEx = t.getAHandler() and catchesCancelledError(safeEx)) and
  ex = t.getAHandler() and
  not catchesCancelledError(ex) and
  ex.getBody().getAnItem().getAChildNode*() = cleanupCall and
  cleanupCall.getFunc() = cleanupAttr and
  cleanupAttr.getName() in ["aclose", "close", "cancel", "terminate", "kill", "shutdown", "dispose", "clear"]
select ex,
  "Async `" + fn.getName() + "` performs cleanup `." + cleanupAttr.getName() +
    "()` inside `except Exception:` across `await` without `finally:` or `except BaseException:` — Python 3.8+ `CancelledError` bypasses it."
