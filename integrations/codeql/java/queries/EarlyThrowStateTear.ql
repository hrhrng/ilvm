/**
 * @name Early `throw` state tear outside `try/finally` in Java
 * @description Detects Java methods that mutate an instance state field and then reach a
 *              `throw` statement without `try/finally` rollback.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/java/early-throw-state-tear
 * @tags reliability
 *       state-machine
 *       error-handling
 */

import java
import lib.IlvmStateLifecycle

from Class cls, Method m, ControlFlowNode w, ThrowStmt th, Field f
where
  cls.fromSource() and
  populatesClassField(cls, m, w, f) and
  th.getEnclosingCallable() = m and
  not isProtectedByFinally(th) and
  w.getASuccessor+() = th and
  not exists(ControlFlowNode c |
    clearsClassField(cls, m, c, f) and
    w.getASuccessor+() = c and
    c.getASuccessor+() = th
  )
select th,
  "Java method `" + cls.getName() + "." + m.getName() + "()` mutates `" + f.getName() +
    "` before an unguarded `throw` without `try/finally` rollback."
