/**
 * @name Missing bulk teardown cleanup for resource map in TypeScript/JavaScript
 * @description Detects Map/Set properties that insert elements and release individual elements
 *              via `.delete()` + `.close()`/`.abort()`, yet the class has no bulk `.clear()` teardown.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/javascript/missing-teardown-cleanup
 * @tags reliability
 *       state-machine
 *       resource-leak
 */

import javascript
import lib.IlvmStateLifecycle

from ClassDefinition cls, string col
where
  exists(MethodDefinition pm, MethodCallExpr addCall, PropAccess pa |
    thisPropInMethod(cls, pm, pa, col) and
    addCall.getReceiver() = pa and
    addCall.getMethodName() in ["set", "add", "push"]
  ) and
  exists(MethodDefinition dm, MethodCallExpr delCall, PropAccess pa |
    thisPropInMethod(cls, dm, pa, col) and
    delCall.getReceiver() = pa and
    delCall.getMethodName() = "delete" and
    exists(MethodCallExpr releaseCall |
      releaseCall.getContainer() = dm.getBody() and
      releaseCall.getMethodName() in ["close", "abort", "destroy", "cancel", "dispose", "terminate", "kill"]
    )
  ) and
  not exists(MethodDefinition cm, ControlFlowNode bc |
    bulkClearsThisProp(cls, cm, bc, col)
  )
select cls,
  "Class `" + cls.getName() + "` inserts and releases individual entries in `" + col +
    "` without any bulk `.clear()` teardown method."
