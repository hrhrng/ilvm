/**
 * @name Implicit multi-flag state machine in Rust struct
 * @description Detects Rust structs carrying multiple actively mutated and branch-guarded
 *              state fields (`bool`, `Option`, collections, handles) across all `impl` blocks
 *              in the crate, forming an unverified implicit finite-state machine.
 * @kind problem
 * @problem.severity warning
 * @precision medium
 * @id ilvm/rust/implicit-multi-flag-fsm
 * @tags reliability
 *       state-machine
 *       maintainability
 */

import rust
import lib.IlvmStateLifecycle

from Struct s, int activeCount
where
  s.fromSource() and
  activeCount = count(StructField f | isActiveStateField(s, f)) and
  activeCount >= 2
select s,
  "Struct `" + s.getName().getText() + "` has " + activeCount.toString() +
    " active state fields forming an implicit state machine; consolidate into an explicit FSM enum or `.ilvm` core."
