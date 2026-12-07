/**
 * Shared state-machine lifecycle predicates for Go (`ilvm-ql`).
 *
 * Uses CodeQL's resolved `StructType`, pointer/value receiver `MethodDecl`s, `DeferStmt`,
 * `SelectStmt` (`ctx.Done()`), and `ControlFlow::Node` CFG reachability.
 */
import go

/** Holds if `sel` accesses struct field `f` on the receiver of method `m` belonging to `st`. */
predicate recvFieldInMethod(StructType st, MethodDecl m, SelectorExpr sel, Field f) {
  m.getReceiverType().getUnderlyingType() = st and
  sel.getEnclosingCallable() = m and
  sel.getBase().(Ident).refersTo(m.getReceiver()) and
  sel.getSelector().refersTo(f) and
  f.getStructType() = st
}

/** Holds if `rhs` clears or resets a Go field (`false`, `nil`, empty composite/make). */
predicate isGoClearRhs(Expr rhs) {
  rhs.(BooleanLit).getBoolValue() = false
  or rhs instanceof NilLiteral
  or exists(CallExpr c |
    c = rhs and
    c.getCalleeName() = "make" and
    c.getNumArgument() <= 2
  )
}

/** Holds if `node` populates/mutates receiver field `f` inside `m`. */
predicate populatesRecvField(StructType st, MethodDecl m, ControlFlow::Node node, Field f) {
  exists(AssignStmt assign, SelectorExpr sel |
    node.asInstruction().getAstNode() = assign and
    recvFieldInMethod(st, m, sel, f) and
    assign.getLhs() = sel and
    not isGoClearRhs(assign.getRhs())
  )
  or
  exists(AssignStmt assign, IndexExpr idx, SelectorExpr sel |
    node.asInstruction().getAstNode() = assign and
    recvFieldInMethod(st, m, sel, f) and
    idx.getBase() = sel and
    assign.getLhs() = idx
  )
}

/** Holds if `node` clears or releases receiver field `f` inside `m`. */
predicate clearsRecvField(StructType st, MethodDecl m, ControlFlow::Node node, Field f) {
  exists(AssignStmt assign, SelectorExpr sel |
    node.asInstruction().getAstNode() = assign and
    recvFieldInMethod(st, m, sel, f) and
    assign.getLhs() = sel and
    isGoClearRhs(assign.getRhs())
  )
  or
  exists(CallExpr call, SelectorExpr sel |
    node.asInstruction().getAstNode() = call and
    recvFieldInMethod(st, m, sel, f) and
    (
      call.getCalleeName() in ["clear", "close", "delete"] and
      call.getArgument(0) = sel
      or
      call.getReceiver() = sel and
      call.getCalleeName() in ["Close", "Stop", "Cancel", "Shutdown", "Destroy", "Release", "Dispose", "Abort"]
    )
  )
}

/** Holds if `node` performs a bulk/terminal release on receiver field `f`. */
predicate bulkClearsRecvField(StructType st, MethodDecl m, ControlFlow::Node node, Field f) {
  exists(CallExpr call, SelectorExpr sel |
    node.asInstruction().getAstNode() = call and
    recvFieldInMethod(st, m, sel, f) and
    (
      call.getCalleeName() in ["clear", "close"] and call.getArgument(0) = sel
      or
      call.getReceiver() = sel and
      call.getCalleeName() in ["Close", "Stop", "Cancel", "Shutdown", "Destroy", "Release", "Dispose", "Abort"]
    )
  )
  or
  exists(AssignStmt assign, SelectorExpr sel |
    node.asInstruction().getAstNode() = assign and
    recvFieldInMethod(st, m, sel, f) and
    assign.getLhs() = sel and
    assign.getRhs() instanceof NilLiteral
  )
}

/** Holds if receiver field `f` participates in a branch guard inside `m`. */
predicate guardedRecvField(StructType st, MethodDecl m, Field f) {
  exists(SelectorExpr sel |
    recvFieldInMethod(st, m, sel, f) and
    (
      exists(IfStmt ifs | ifs.getCond().getAChild*() = sel)
      or exists(SwitchStmt sw | sw.getExpr().getAChild*() = sel)
      or exists(ForStmt fs | fs.getCond().getAChild*() = sel)
    )
  )
}

/** Holds if `f` is an active state-machine field on `st`. */
predicate isActiveStateField(StructType st, Field f) {
  exists(MethodDecl wm, ControlFlow::Node w | populatesRecvField(st, wm, w, f)) and
  (
    exists(MethodDecl gm | guardedRecvField(st, gm, f))
    or exists(MethodDecl cm, ControlFlow::Node c | clearsRecvField(st, cm, c, f))
  )
}

/** Holds if `f` is a resource/collection/timer/handle field on `st`. */
predicate isResourceField(StructType st, Field f) {
  f.getStructType() = st and
  (
    f.getType().getUnderlyingType() instanceof MapType
    or f.getType().getUnderlyingType() instanceof SliceType
    or f.getType().getUnderlyingType() instanceof ChanType
    or f.getType().getUnderlyingType() instanceof PointerType
    or f.getType().hasQualifiedName("context", "CancelFunc")
    or f.getType().hasQualifiedName("io", "Closer")
  )
}

/** Holds if `m` registers a `defer` that clears field `f`. */
predicate hasDeferClearingField(StructType st, MethodDecl m, Field f) {
  exists(DeferStmt d, ControlFlow::Node c |
    d.getEnclosingCallable() = m and
    clearsRecvField(st, m, c, f) and
    c.asInstruction().getAstNode().getParent+() = d
  )
}

/** Holds if `m` is a pure sink-teardown method on `st`. */
predicate isTeardownMethod(StructType st, MethodDecl m) {
  m.getReceiverType().getUnderlyingType() = st and
  exists(Field f, ControlFlow::Node c | isResourceField(st, f) and bulkClearsRecvField(st, m, c, f)) and
  not exists(Field f, ControlFlow::Node w | isResourceField(st, f) and populatesRecvField(st, m, w, f))
}
