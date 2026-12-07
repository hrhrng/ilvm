/**
 * @name Async `await` cancel-safety state tear in TypeScript/JavaScript
 * @description Detects `async` methods that mutate `this.<prop>` before an `await` and clear
 *              it only after `await` without `try/finally` protection.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/javascript/async-await-cancel-unsafe
 * @tags reliability
 *       state-machine
 *       concurrency
 */

import javascript
import lib.IlvmStateLifecycle

from ClassDefinition cls, MethodDefinition m, AwaitExpr aw, ControlFlowNode clearNode, string prop
where
  m.getBody().isAsync() and
  aw.getContainer() = m.getBody() and
  not isProtectedByFinally(aw) and
  clearsThisProp(cls, m, clearNode, prop) and
  reachesAfterAwaitWithoutClearing(cls, m, clearNode, aw, prop)
select aw,
  "Async method `" + cls.getName() + "." + m.getName() + "()` mutates `this." + prop +
    "` before `await` and clears it only after `await` without `try/finally`."
