/**
 * @name Implicit multi-flag state machine in Go struct
 * @description Detects Go structs with multiple actively mutated and branch-guarded state
 *              fields forming an unverified implicit finite-state machine.
 * @kind problem
 * @problem.severity warning
 * @precision medium
 * @id ilvm/go/implicit-multi-flag-fsm
 * @tags reliability
 *       state-machine
 *       maintainability
 */

import go
import lib.IlvmStateLifecycle

from StructType st, TypeSpec ts, int activeCount
where
  ts.getType().getUnderlyingType() = st and
  activeCount = count(Field f | isActiveStateField(st, f)) and
  activeCount >= 2
select ts,
  "Go struct `" + ts.getName() + "` has " + activeCount.toString() +
    " active state fields forming an implicit state machine; extract an explicit phase enum or `.ilvm` core."
