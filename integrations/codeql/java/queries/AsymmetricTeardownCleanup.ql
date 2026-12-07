/**
 * @name Asymmetric teardown cleanup in Java class
 * @description Detects Java classes whose teardown method releases some tracked resources
 *              while leaving other populated collections/timers/futures/closeables uncleared.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/java/asymmetric-teardown-cleanup
 * @tags reliability
 *       state-machine
 *       resource-leak
 */

import java
import lib.IlvmStateLifecycle

from Class cls, Method td, Field f
where
  cls.fromSource() and
  isTeardownMethod(cls, td) and
  isResourceField(cls, f) and
  exists(Method pm, ControlFlowNode w | populatesClassField(cls, pm, w, f)) and
  not exists(Method anyTd, ControlFlowNode c |
    isTeardownMethod(cls, anyTd) and clearsClassField(cls, anyTd, c, f)
  )
select td,
  "Java teardown `" + cls.getName() + "." + td.getName() + "()` does not clear tracked resource field `" +
    f.getName() + "`."
