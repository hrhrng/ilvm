/**
 * @name Asymmetric resource cleanup in Python teardown
 * @description Detects Python teardown methods (`__del__`, `__exit__`, `__aexit__`, or bulk
 *              clear methods) that release at least one tracked resource attribute while leaving
 *              another active resource attribute uncleaned.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/python/asymmetric-teardown-cleanup
 * @tags reliability
 *       state-machine
 *       resource-leak
 */

import python
import lib.IlvmStateLifecycle

predicate isTeardownMethod(Class cls, Function fn) {
  cls.getAMethod() = fn and
  (
    fn.getName() in ["__del__", "__exit__", "__aexit__"]
    or
    (
      not fn.getName() in ["__init__", "__post_init__"] and
      exists(string cleared, ControlFlowNode c |
        isResourceAttr(cls, cleared) and
        bulkClearsSelfAttr(cls, fn, c, cleared)
      ) and
      not exists(string pop, ControlFlowNode p |
        isResourceAttr(cls, pop) and
        populatesSelfAttr(cls, fn, p, pop)
      )
    )
  )
}

from Class cls, Function td, string leaked
where
  isTeardownMethod(cls, td) and
  isResourceAttr(cls, leaked) and
  isActiveStateAttr(cls, leaked) and
  exists(string cleaned, ControlFlowNode c |
    isResourceAttr(cls, cleaned) and
    clearsSelfAttr(cls, td, c, cleaned)
  ) and
  not exists(ControlFlowNode c | clearsSelfAttr(cls, td, c, leaked))
select td,
  "Teardown `" + cls.getName() + "." + td.getName() +
    "()` clears some resources but never releases tracked attribute `" + leaked + "`."
