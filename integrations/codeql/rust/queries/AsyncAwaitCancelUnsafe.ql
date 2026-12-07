/**
 * @name Async `.await` cancel-safety state tear in Rust
 * @description Detects Rust `async fn` methods that mutate a state field before an `.await`
 *              suspension point and only clear/restore it after `.await` along the CFG —
 *              dropping the Future at `.await` (e.g. inside `tokio::select!`) leaves torn state.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/rust/async-await-cancel-unsafe
 * @tags reliability
 *       state-machine
 *       concurrency
 */

import rust
import codeql.rust.controlflow.ControlFlowGraph
import lib.IlvmStateLifecycle

from
  Function fn, StructField f, AwaitExpr aw, Expr clearExpr, CfgNode awaitNode, CfgNode clearNode
where
  fn.fromSource() and
  aw.getEnclosingCallable() = fn and
  awaitNode.getAstNode() = aw and
  clearsField(clearExpr, f, fn) and
  clearNode.getAstNode() = clearExpr and
  reachesAfterAwaitWithoutClearing(clearNode, awaitNode, f, fn)
select aw,
  "Async method `" + fn.getName().getText() + "` mutates `" + f.getName().getText() +
    "` before `.await` and clears it only after `.await`; cancelling the Future leaves torn state."
