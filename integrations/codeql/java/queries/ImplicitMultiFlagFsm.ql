/**
 * @name Implicit multi-flag state machine in Java class
 * @description Detects Java classes with multiple actively mutated and branch-guarded state
 *              fields forming an unverified implicit finite-state machine.
 * @kind problem
 * @problem.severity warning
 * @precision medium
 * @id ilvm/java/implicit-multi-flag-fsm
 * @tags reliability
 *       state-machine
 *       maintainability
 */

import java
import lib.IlvmStateLifecycle

from Class cls, int activeCount
where
  cls.fromSource() and
  activeCount = count(Field f | isActiveStateField(cls, f)) and
  activeCount >= 2
select cls,
  "Java class `" + cls.getName() + "` has " + activeCount.toString() +
    " active state fields forming an implicit state machine; extract an explicit enum FSM or `.ilvm` core."
