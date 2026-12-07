/**
 * @name Early-return `?` state tear in Rust
 * @description Detects Rust methods that mutate a struct's state field and then reach an
 *              unguarded `?` (`TryExpr`) along the control-flow graph without rolling back
 *              or attaching `.inspect_err` / `.map_err` cleanup.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/rust/early-return-state-tear
 * @tags reliability
 *       state-machine
 *       error-handling
 */

import rust
import codeql.rust.controlflow.ControlFlowGraph
import lib.IlvmStateLifecycle

from Function fn, StructField f, CfgNode writeNode, TryExpr tryExpr, CfgNode tryNode
where
  fn.fromSource() and
  tryExpr.getEnclosingCallable() = fn and
  not isGuardedTryExpr(tryExpr) and
  tryNode.getAstNode() = tryExpr and
  reachesFromWriteWithoutClearing(tryNode, writeNode, f, fn)
select tryExpr,
  "Method `" + fn.getName().getText() + "` mutates state field `" + f.getName().getText() +
    "` before unguarded `?` early return without rollback."
