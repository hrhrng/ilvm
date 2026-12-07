/**
 * @name Context cancellation state tear across `select` / `ctx.Done()` in Go
 * @description Detects Go methods that mutate struct state before a `select` waiting on
 *              `ctx.Done()` without `defer` rollback or cancel-case cleanup.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/go/context-cancel-unsafe
 * @tags reliability
 *       state-machine
 *       concurrency
 */

import go
import lib.IlvmStateLifecycle

from StructType st, TypeSpec ts, MethodDecl m, ControlFlow::Node w, SelectStmt sel, Field f
where
  ts.getType().getUnderlyingType() = st and
  populatesRecvField(st, m, w, f) and
  sel.getEnclosingCallable() = m and
  not hasDeferClearingField(st, m, f) and
  w.getASuccessor+().asInstruction().getAstNode() = sel and
  exists(CommClause cc |
    cc.getParent() = sel and
    exists(CallExpr done | done.getParent+() = cc.getComm() and done.getCalleeName() = "Done") and
    not exists(ControlFlow::Node c |
      clearsRecvField(st, m, c, f) and
      c.asInstruction().getAstNode().getParent+() = cc
    )
  )
select sel,
  "Go method `(*" + ts.getName() + ")." + m.getName() + "()` mutates `" + f.getName() +
    "` before blocking `select` on `ctx.Done()` without `defer` or cancel-branch cleanup."
