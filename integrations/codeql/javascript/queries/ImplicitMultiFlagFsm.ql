/**
 * @name Implicit multi-flag state machine in TypeScript/JavaScript class
 * @description Detects classes with multiple actively mutated and branch-guarded state
 *              properties forming an unverified implicit finite-state machine.
 * @kind problem
 * @problem.severity warning
 * @precision medium
 * @id ilvm/javascript/implicit-multi-flag-fsm
 * @tags reliability
 *       state-machine
 *       maintainability
 */

import javascript
import lib.IlvmStateLifecycle

from ClassDefinition cls, int activeCount
where
  activeCount = count(string p | isActiveStateProp(cls, p)) and
  activeCount >= 2
select cls,
  "Class `" + cls.getName() + "` has " + activeCount.toString() +
    " active state properties forming an implicit state machine; extract an explicit discriminated-union FSM or `.ilvm` core."
