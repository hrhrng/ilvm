/**
 * @name Early error return state tear without `defer` rollback in Go
 * @description Detects Go methods that mutate receiver state before an early error `return`
 *              without registering a `defer` rollback or clearing the field on the error path.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/go/early-return-state-tear
 * @tags reliability
 *       state-machine
 *       error-handling
 */

import go
import lib.IlvmStateLifecycle

from StructType st, TypeSpec ts, MethodDecl m, ControlFlow::Node w, ReturnStmt ret, Field f
where
  ts.getType().getUnderlyingType() = st and
  populatesRecvField(st, m, w, f) and
  ret.getEnclosingCallable() = m and
  exists(Expr rv | rv = ret.getAnExpr() and not rv instanceof NilLiteral and rv.getType().hasQualifiedName("", "error")) and
  not hasDeferClearingField(st, m, f) and
  w.getASuccessor+().asInstruction().getAstNode() = ret and
  not exists(ControlFlow::Node c |
    clearsRecvField(st, m, c, f) and
    w.getASuccessor+() = c and
    c.getASuccessor+().asInstruction().getAstNode() = ret
  )
select ret,
  "Go method `(*" + ts.getName() + ")." + m.getName() + "()` mutates `" + f.getName() +
    "` before an early error `return` without `defer` or branch rollback."
