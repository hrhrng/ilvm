/**
 * @name Async `await` cancel-safety state tear in Python
 * @description Detects `async def` methods that mutate `self.<attr>` before an `await` and
 *              clear it only after `await` without `try/finally` protection.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/python/async-await-cancel-unsafe
 * @tags reliability
 *       state-machine
 *       concurrency
 */

import python
import lib.IlvmStateLifecycle

from
  Class cls, Function fn, Await aw, ControlFlowNode awaitNode, ControlFlowNode clearNode,
  string attr
where
  fn.isAsync() and
  aw.getScope() = fn and
  awaitNode.getNode() = aw and
  not isProtectedByFinally(aw) and
  clearsSelfAttr(cls, fn, clearNode, attr) and
  reachesAfterAwaitWithoutClearing(cls, fn, clearNode, awaitNode, attr)
select aw,
  "Async method `" + cls.getName() + "." + fn.getName() + "()` mutates `self." + attr +
    "` before `await` and clears it only after `await` without `try/finally`."
