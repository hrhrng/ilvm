/**
 * @name Implicit multi-flag state machine in Python class
 * @description Detects Python classes carrying multiple actively mutated and branch-guarded
 *              state attributes forming an unverified implicit finite-state machine.
 * @kind problem
 * @problem.severity warning
 * @precision medium
 * @id ilvm/python/implicit-multi-flag-fsm
 * @tags reliability
 *       state-machine
 *       maintainability
 */

import python
import lib.IlvmStateLifecycle

from Class cls, int activeCount
where
  activeCount = count(string attr | isActiveStateAttr(cls, attr)) and
  activeCount >= 2
select cls,
  "Class `" + cls.getName() + "` has " + activeCount.toString() +
    " active state attributes forming an implicit state machine; consolidate into an explicit Enum FSM or `.ilvm` core."
