/**
 * @name Early `raise` state tear outside `try/finally` in Python
 * @description Detects Python methods that mutate a `self.<attr>` state field and then reach
 *              a `raise` statement along the CFG without `try/finally` rollback.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/python/early-raise-state-tear
 * @tags reliability
 *       state-machine
 *       error-handling
 */

import python
import lib.IlvmStateLifecycle

from Class cls, Function fn, ControlFlowNode writeNode, Raise r, ControlFlowNode raiseNode, string attr
where
  not fn.getName() in ["__init__", "__post_init__"] and
  populatesSelfAttr(cls, fn, writeNode, attr) and
  r.getScope() = fn and
  raiseNode.getNode() = r and
  not isProtectedByFinally(r) and
  reachesFromWriteWithoutClearing(cls, fn, raiseNode, writeNode, attr)
select r,
  "Method `" + cls.getName() + "." + fn.getName() + "()` mutates `self." + attr +
    "` before an unguarded `raise` without `try/finally` rollback."
