/**
 * Shared state-machine lifecycle predicates for TypeScript / JavaScript (`ilvm-ql`).
 *
 * Uses CodeQL's resolved class inheritance (`ClassDefinition`), `this.*` property accesses,
 * `super.*` delegation, `TryStmt` / `finally`, and `ControlFlowNode` CFG reachability.
 */
import javascript

/** Holds if `pa` accesses property `prop` on `this` inside method `m` of class `cls`. */
predicate thisPropInMethod(ClassDefinition cls, MethodDefinition m, PropAccess pa, string prop) {
  cls.getAMethod() = m and
  pa.getContainer() = m.getBody() and
  pa.getBase() instanceof ThisExpr and
  pa.getPropertyName() = prop
}

/** Holds if `rhs` clears/resets a property (`false`, `null`, `undefined`, `new Map()`, `new Set()`, `[]`). */
predicate isClearRhs(Expr rhs) {
  rhs.getStringValue() = "false"
  or rhs instanceof NullLiteral
  or rhs.(VarAccess).getName() = "undefined"
  or rhs.(BooleanLiteral).getValue() = "false"
  or exists(NewExpr ne |
    ne = rhs and
    ne.getCalleeName() in ["Map", "Set", "WeakMap", "WeakSet", "Array"] and
    ne.getNumArgument() = 0
  )
  or rhs.(ArrayExpr).getSize() = 0
}

/** Holds if `node` populates/mutates `this.<prop>` inside `m`. */
predicate populatesThisProp(ClassDefinition cls, MethodDefinition m, ControlFlowNode node, string prop) {
  exists(AssignExpr assign, PropAccess pa |
    node = assign and
    thisPropInMethod(cls, m, pa, prop) and
    assign.getLhs() = pa and
    not isClearRhs(assign.getRhs())
  )
  or
  exists(MethodCallExpr mc, PropAccess pa |
    node = mc and
    thisPropInMethod(cls, m, pa, prop) and
    mc.getReceiver() = pa and
    mc.getMethodName() in ["set", "add", "push", "unshift"]
  )
}

/** Holds if `node` clears or releases `this.<prop>` inside `m`. */
predicate clearsThisProp(ClassDefinition cls, MethodDefinition m, ControlFlowNode node, string prop) {
  exists(AssignExpr assign, PropAccess pa |
    node = assign and
    thisPropInMethod(cls, m, pa, prop) and
    assign.getLhs() = pa and
    isClearRhs(assign.getRhs())
  )
  or
  exists(MethodCallExpr mc, PropAccess pa |
    node = mc and
    thisPropInMethod(cls, m, pa, prop) and
    mc.getReceiver() = pa and
    mc.getMethodName() in ["clear", "delete", "abort", "close", "cancel", "dispose"]
  )
  or
  exists(CallExpr call, PropAccess pa |
    node = call and
    thisPropInMethod(cls, m, pa, prop) and
    call.getCalleeName() in ["clearTimeout", "clearInterval"] and
    call.getAnArgument() = pa
  )
}

/** Holds if `node` performs a bulk/terminal release on `this.<prop>`. */
predicate bulkClearsThisProp(ClassDefinition cls, MethodDefinition m, ControlFlowNode node, string prop) {
  exists(MethodCallExpr mc, PropAccess pa |
    node = mc and
    thisPropInMethod(cls, m, pa, prop) and
    mc.getReceiver() = pa and
    mc.getMethodName() in ["clear", "abort", "close", "cancel", "dispose"]
  )
  or
  exists(CallExpr call, PropAccess pa |
    node = call and
    thisPropInMethod(cls, m, pa, prop) and
    call.getCalleeName() in ["clearTimeout", "clearInterval"] and
    call.getAnArgument() = pa
  )
  or
  exists(AssignExpr assign, PropAccess pa, NewExpr ne |
    node = assign and
    thisPropInMethod(cls, m, pa, prop) and
    assign.getLhs() = pa and
    assign.getRhs() = ne and
    ne.getCalleeName() in ["Map", "Set"]
  )
}

/** Holds if `this.<prop>` participates in a branch guard inside `m`. */
predicate guardedThisProp(ClassDefinition cls, MethodDefinition m, string prop) {
  exists(PropAccess pa |
    thisPropInMethod(cls, m, pa, prop) and
    (
      exists(IfStmt ifs | ifs.getCondition().getAChildExpr*() = pa)
      or exists(ConditionalExpr ce | ce.getCondition().getAChildExpr*() = pa)
      or exists(WhileStmt ws | ws.getTest().getAChildExpr*() = pa)
      or exists(SwitchStmt ss | ss.getExpr().getAChildExpr*() = pa)
    )
  )
}

/** Holds if `prop` is an active state-machine property on `cls` (mutated AND guarded or toggled). */
predicate isActiveStateProp(ClassDefinition cls, string prop) {
  exists(MethodDefinition wm, ControlFlowNode w |
    not wm instanceof ConstructorDefinition and
    populatesThisProp(cls, wm, w, prop)
  ) and
  (
    exists(MethodDefinition gm | guardedThisProp(cls, gm, prop))
    or exists(MethodDefinition cm, ControlFlowNode c |
      not cm instanceof ConstructorDefinition and
      clearsThisProp(cls, cm, c, prop)
    )
  )
}

/** Holds if `prop` is a collection/resource property (populated via `.set`/`.add`/`.push` or released via `clear`/`abort`/`close`/`clearTimeout`). */
predicate isResourceProp(ClassDefinition cls, string prop) {
  exists(MethodDefinition m, MethodCallExpr mc, PropAccess pa |
    thisPropInMethod(cls, m, pa, prop) and
    mc.getReceiver() = pa and
    mc.getMethodName() in ["set", "add", "push", "clear", "delete", "abort", "close", "cancel", "dispose"]
  )
  or
  exists(MethodDefinition m, CallExpr call, PropAccess pa |
    thisPropInMethod(cls, m, pa, prop) and
    call.getCalleeName() in ["clearTimeout", "clearInterval"] and
    call.getAnArgument() = pa
  )
}

/** Holds if `m` directly or via 1-hop `this.<helper>()` / `super.<helper>()` clears `prop`. */
predicate methodClearsPropTransitive(ClassDefinition cls, MethodDefinition m, string prop) {
  exists(ControlFlowNode c | clearsThisProp(cls, m, c, prop))
  or
  exists(MethodCallExpr call, MethodDefinition helper |
    cls.getAMethod() = m and
    call.getContainer() = m.getBody() and
    call.getReceiver() instanceof ThisExpr and
    cls.getMethod(call.getMethodName()) = helper and
    exists(ControlFlowNode c | clearsThisProp(cls, helper, c, prop))
  )
  or
  exists(MethodCallExpr call, ClassDefinition sup, MethodDefinition supMethod |
    cls.getAMethod() = m and
    call.getContainer() = m.getBody() and
    call.getReceiver() instanceof SuperExpr and
    sup = cls.getSuperClassDefinition().getSuperClassDefinition*() and
    sup.getMethod(call.getMethodName()) = supMethod and
    exists(ControlFlowNode c | clearsThisProp(sup, supMethod, c, prop))
  )
}

/** Holds if `node` sits inside the `try` body of a `try { ... } finally { ... }` statement. */
predicate isProtectedByFinally(AstNode node) {
  exists(TryStmt ts |
    exists(ts.getFinally()) and
    ts.getBody().getAChild*() = node
  )
}

/** Linear forward CFG reachability from a state-property write inside `m` without clearing `this.<prop>`. */
predicate reachesFromWriteWithoutClearing(
  ClassDefinition cls, MethodDefinition m, ControlFlowNode cur, ControlFlowNode writeNode, string prop
) {
  populatesThisProp(cls, m, writeNode, prop) and
  cur = writeNode.getASuccessor() and
  not clearsThisProp(cls, m, cur, prop)
  or
  exists(ControlFlowNode prev |
    reachesFromWriteWithoutClearing(cls, m, prev, writeNode, prop) and
    cur = prev.getASuccessor() and
    not clearsThisProp(cls, m, cur, prop)
  )
}

/** Linear forward CFG reachability from an `await` (reachable from a write) inside `m` without clearing `this.<prop>`. */
predicate reachesAfterAwaitWithoutClearing(
  ClassDefinition cls, MethodDefinition m, ControlFlowNode cur, AwaitExpr aw, string prop
) {
  exists(ControlFlowNode writeNode |
    m.getBody().isAsync() and
    aw.getContainer() = m.getBody() and
    reachesFromWriteWithoutClearing(cls, m, aw, writeNode, prop) and
    cur = aw.getASuccessor()
  )
  or
  exists(ControlFlowNode prev |
    reachesAfterAwaitWithoutClearing(cls, m, prev, aw, prop) and
    not clearsThisProp(cls, m, prev, prop) and
    cur = prev.getASuccessor()
  )
}
