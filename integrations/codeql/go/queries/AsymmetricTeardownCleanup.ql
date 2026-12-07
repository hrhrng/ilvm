/**
 * @name Asymmetric teardown cleanup in Go struct
 * @description Detects Go structs whose teardown method releases some tracked resources
 *              while leaving other populated maps/timers/handles/CancelFuncs uncleared.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/go/asymmetric-teardown-cleanup
 * @tags reliability
 *       state-machine
 *       resource-leak
 */

import go
import lib.IlvmStateLifecycle

from StructType st, TypeSpec ts, MethodDecl td, Field f
where
  ts.getType().getUnderlyingType() = st and
  isTeardownMethod(st, td) and
  isResourceField(st, f) and
  exists(MethodDecl pm, ControlFlow::Node w | populatesRecvField(st, pm, w, f)) and
  not exists(MethodDecl anyTd, ControlFlow::Node c |
    isTeardownMethod(st, anyTd) and clearsRecvField(st, anyTd, c, f)
  )
select td,
  "Go teardown `(*" + ts.getName() + ")." + td.getName() + "()` does not release tracked resource field `" +
    f.getName() + "`."
