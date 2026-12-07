/**
 * @name Asymmetric resource cleanup in TypeScript/JavaScript teardown
 * @description Detects teardown methods that bulk-clear at least one tracked resource
 *              (including via `this.*()` / `super.*()` delegation) while omitting another
 *              active lifecycle resource on the class.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/javascript/asymmetric-teardown-cleanup
 * @tags reliability
 *       state-machine
 *       resource-leak
 */

import javascript
import lib.IlvmStateLifecycle

predicate isTeardownMethod(ClassDefinition cls, MethodDefinition m) {
  cls.getAMethod() = m and
  not m instanceof ConstructorDefinition and
  exists(string cleared, ControlFlowNode c |
    isResourceProp(cls, cleared) and
    bulkClearsThisProp(cls, m, c, cleared)
  ) and
  not exists(string pop, ControlFlowNode p |
    isResourceProp(cls, pop) and
    populatesThisProp(cls, m, p, pop)
  )
}

from ClassDefinition cls, MethodDefinition td, string leaked
where
  isTeardownMethod(cls, td) and
  isResourceProp(cls, leaked) and
  isActiveStateProp(cls, leaked) and
  not methodClearsPropTransitive(cls, td, leaked)
select td,
  "Teardown `" + cls.getName() + "." + td.getName() +
    "()` releases some resources but never clears tracked property `" + leaked + "`."
