/**
 * @name Missing bulk teardown cleanup for Java resource collection
 * @description Detects Java classes storing resources in Collections/Maps without any bulk
 *              `.clear()` / `AutoCloseable.close()` teardown method.
 * @kind problem
 * @problem.severity warning
 * @precision medium
 * @id ilvm/java/missing-teardown-cleanup
 * @tags reliability
 *       state-machine
 *       resource-leak
 */

import java
import lib.IlvmStateLifecycle

from Class cls, Field f
where
  cls.fromSource() and
  f.getType().(RefType).getASupertype*().hasQualifiedName("java.util", ["Collection", "Map"]) and
  exists(Method pm, ControlFlowNode w | populatesClassField(cls, pm, w, f)) and
  exists(Method rm, ControlFlowNode c | clearsClassField(cls, rm, c, f)) and
  not exists(Method tm, ControlFlowNode b | bulkClearsClassField(cls, tm, b, f))
select cls,
  "Java class `" + cls.getName() + "` populates and removes from `" + f.getName() +
    "` without any bulk `.clear()`/`close()` teardown method."
