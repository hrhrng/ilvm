/**
 * Shared state-machine lifecycle predicates for Python (`ilvm-ql`).
 *
 * Models Python 3.8+ `asyncio.CancelledError` (`BaseException`, NOT caught by `except Exception:`),
 * `self.<attr>` state lifecycles, `try/finally` protection, and `ControlFlowNode` CFG reachability.
 */
import python

/** Holds if `attr` accesses `self.<name>` inside method `fn` of class `cls`. */
predicate selfAttrInMethod(Class cls, Function fn, Attribute attr, string name) {
  cls.getAMethod() = fn and
  attr.getScope() = fn and
  attr.getObject().(Name).getId() = "self" and
  attr.getName() = name
}

/** Holds if `val` resets/clears a field (`False`, `None`, `{}`, `[]`, `set()`, `dict()`). */
predicate isPyClearValue(Expr val) {
  val instanceof None
  or val instanceof False
  or (val instanceof Dict and not exists(val.(Dict).getAnItem()))
  or (val instanceof List and not exists(val.(List).getAnElt()))
  or exists(Call c |
    c = val and
    c.getFunc().(Name).getId() in ["dict", "set", "list", "deque"] and
    not exists(c.getAnArg())
  )
}

/** Holds if `node` populates/mutates `self.<name>` inside `fn`. */
predicate populatesSelfAttr(Class cls, Function fn, ControlFlowNode node, string name) {
  exists(AssignStmt assign, Attribute attr |
    node.getNode() = attr and
    selfAttrInMethod(cls, fn, attr, name) and
    assign.getATarget() = attr and
    not isPyClearValue(assign.getValue())
  )
  or
  exists(AnnAssign assign, Attribute attr |
    node.getNode() = attr and
    selfAttrInMethod(cls, fn, attr, name) and
    assign.getTarget() = attr and
    exists(assign.getValue()) and
    not isPyClearValue(assign.getValue())
  )
  or
  exists(AssignStmt assign, Subscript sub, Attribute attr |
    node.getNode() = sub and
    selfAttrInMethod(cls, fn, attr, name) and
    assign.getATarget() = sub and
    sub.getObject() = attr
  )
  or
  exists(Call call, Attribute mc, Attribute attr |
    node.getNode() = call and
    call.getFunc() = mc and
    selfAttrInMethod(cls, fn, attr, name) and
    mc.getObject() = attr and
    mc.getName() in ["add", "append", "appendleft", "extend", "insert", "put", "put_nowait", "setdefault", "update"]
  )
}

/** Holds if `node` clears or releases `self.<name>` inside `fn`. */
predicate clearsSelfAttr(Class cls, Function fn, ControlFlowNode node, string name) {
  exists(AssignStmt assign, Attribute attr |
    node.getNode() = attr and
    selfAttrInMethod(cls, fn, attr, name) and
    assign.getATarget() = attr and
    isPyClearValue(assign.getValue())
  )
  or
  exists(AnnAssign assign, Attribute attr |
    node.getNode() = attr and
    selfAttrInMethod(cls, fn, attr, name) and
    assign.getTarget() = attr and
    isPyClearValue(assign.getValue())
  )
  or
  exists(Call call, Attribute mc, Attribute attr |
    node.getNode() = call and
    call.getFunc() = mc and
    selfAttrInMethod(cls, fn, attr, name) and
    mc.getObject() = attr and
    mc.getName() in ["clear", "cancel", "close", "aclose", "terminate", "kill", "shutdown", "dispose", "pop", "popleft", "popitem", "remove", "discard"]
  )
  or
  exists(Delete del, Subscript sub, Attribute attr |
    node.getNode() = sub and
    selfAttrInMethod(cls, fn, attr, name) and
    del.getATarget() = sub and
    sub.getObject() = attr
  )
}

/** Holds if `node` performs a bulk/terminal release on `self.<name>`. */
predicate bulkClearsSelfAttr(Class cls, Function fn, ControlFlowNode node, string name) {
  exists(Call call, Attribute mc, Attribute attr |
    node.getNode() = call and
    call.getFunc() = mc and
    selfAttrInMethod(cls, fn, attr, name) and
    mc.getObject() = attr and
    mc.getName() in ["clear", "cancel", "close", "aclose", "terminate", "kill", "shutdown", "dispose"]
  )
}

/** Holds if `self.<name>` participates in a control-flow branch guard inside `fn`. */
predicate guardedSelfAttr(Class cls, Function fn, string name) {
  exists(Attribute attr |
    selfAttrInMethod(cls, fn, attr, name) and
    (
      exists(If ifs | ifs.getTest().getAChildNode*() = attr)
      or exists(While ws | ws.getTest().getAChildNode*() = attr)
      or exists(IfExp ie | ie.getTest().getAChildNode*() = attr)
      or exists(Assert a | a.getTest().getAChildNode*() = attr)
    )
  )
}

/** Holds if `name` is an active state-machine attribute on `cls`. */
predicate isActiveStateAttr(Class cls, string name) {
  exists(Function wf, ControlFlowNode w |
    not wf.getName() in ["__init__", "__post_init__"] and
    populatesSelfAttr(cls, wf, w, name)
  ) and
  (
    exists(Function gf | guardedSelfAttr(cls, gf, name))
    or exists(Function cf, ControlFlowNode c |
      not cf.getName() in ["__init__", "__post_init__"] and
      clearsSelfAttr(cls, cf, c, name)
    )
  )
}

/** Holds if `name` is a collection/handle resource attribute on `cls`. */
predicate isResourceAttr(Class cls, string name) {
  exists(Function fn, Call call, Attribute mc, Attribute attr |
    selfAttrInMethod(cls, fn, attr, name) and
    call.getFunc() = mc and
    mc.getObject() = attr and
    mc.getName() in ["add", "append", "update", "clear", "pop", "remove", "discard", "close", "aclose", "cancel", "terminate", "kill"]
  )
  or
  exists(Function fn, AssignStmt assign, Subscript sub, Attribute attr |
    selfAttrInMethod(cls, fn, attr, name) and
    assign.getATarget() = sub and
    sub.getObject() = attr
  )
}

/** Holds if `stmt` sits inside the body of a `try: ... finally: ...` block. */
predicate isProtectedByFinally(AstNode node) {
  exists(Try t |
    exists(t.getFinalbody().getAnItem()) and
    t.getBody().getAnItem().getAChildNode*() = node
  )
}

/** Holds if `ex` catches `BaseException`, `CancelledError`, or is a bare `except:`. */
predicate catchesCancelledError(ExceptStmt ex) {
  not exists(ex.getType())
  or ex.getType().toString().regexpMatch(".*\\b(BaseException|CancelledError)\\b.*")
}

/** Linear forward CFG reachability from a state-attribute write inside `fn` without clearing `self.<name>`. */
predicate reachesFromWriteWithoutClearing(
  Class cls, Function fn, ControlFlowNode cur, ControlFlowNode writeNode, string name
) {
  populatesSelfAttr(cls, fn, writeNode, name) and
  cur = writeNode.getASuccessor() and
  not clearsSelfAttr(cls, fn, cur, name)
  or
  exists(ControlFlowNode prev |
    reachesFromWriteWithoutClearing(cls, fn, prev, writeNode, name) and
    cur = prev.getASuccessor() and
    not clearsSelfAttr(cls, fn, cur, name)
  )
}

/** Linear forward CFG reachability from an `await` (reachable from a write) inside `fn` without clearing `self.<name>`. */
predicate reachesAfterAwaitWithoutClearing(
  Class cls, Function fn, ControlFlowNode cur, ControlFlowNode awaitNode, string name
) {
  exists(Await aw, ControlFlowNode writeNode |
    fn.isAsync() and
    aw.getScope() = fn and
    awaitNode.getNode() = aw and
    reachesFromWriteWithoutClearing(cls, fn, awaitNode, writeNode, name) and
    cur = awaitNode.getASuccessor()
  )
  or
  exists(ControlFlowNode prev |
    reachesAfterAwaitWithoutClearing(cls, fn, prev, awaitNode, name) and
    not clearsSelfAttr(cls, fn, prev, name) and
    cur = prev.getASuccessor()
  )
}
