/**
 * @name Early `throw` state tear outside `try/finally` in TypeScript/JavaScript
 * @description Detects class methods that mutate a state property and then reach a `throw`
 *              statement along the CFG without `try/finally` rollback.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/javascript/early-throw-state-tear
 * @tags reliability
 *       state-machine
 *       error-handling
 */

import javascript
import lib.IlvmStateLifecycle

from ClassDefinition cls, MethodDefinition m, ControlFlowNode writeNode, ThrowStmt th, string prop
where
  not m instanceof ConstructorDefinition and
  populatesThisProp(cls, m, writeNode, prop) and
  th.getContainer() = m.getBody() and
  not isProtectedByFinally(th) and
  reachesFromWriteWithoutClearing(cls, m, th, writeNode, prop)
select th,
  "Method `" + cls.getName() + "." + m.getName() + "()` mutates `this." + prop +
    "` before an unguarded `throw` without `try/finally` rollback."
