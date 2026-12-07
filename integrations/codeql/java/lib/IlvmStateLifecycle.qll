/**
 * Shared state-machine lifecycle predicates for Java (`ilvm-ql`).
 *
 * Uses CodeQL's resolved class inheritance (`Class`), `FieldAccess` (`this.f` and unqualified `f`),
 * `super.*` calls, `TryStmt` / `finally`, and `ControlFlowNode` CFG reachability.
 */
import java

/** Holds if `fa` accesses instance field `f` of class `cls` (or a superclass) inside method `m`. */
predicate classFieldInMethod(Class cls, Method m, FieldAccess fa, Field f) {
  cls.inherits(m) and
  fa.getEnclosingCallable() = m and
  fa.getField() = f and
  not f.isStatic() and
  cls.getASupertype*() = f.getDeclaringType()
}

/** Holds if `rhs` clears or resets a Java field (`false`, `null`, `Optional.empty()`, empty collection). */
predicate isJavaClearRhs(Expr rhs) {
  rhs.(BooleanLiteral).getBooleanValue() = false
  or rhs instanceof NullLiteral
  or exists(MethodAccess ma |
    ma = rhs and
    ma.getMethod().hasName("empty") and
    ma.getMethod().getDeclaringType().hasQualifiedName("java.util", "Optional")
  )
  or exists(ClassInstanceExpr cie |
    cie = rhs and
    cie.getNumArgument() = 0 and
    cie.getType().(RefType).getASupertype*().hasQualifiedName("java.util", ["Collection", "Map"])
  )
}

/** Holds if `node` populates/mutates instance field `f` inside `m`. */
predicate populatesClassField(Class cls, Method m, ControlFlowNode node, Field f) {
  exists(AssignExpr assign, FieldAccess fa |
    node = assign and
    classFieldInMethod(cls, m, fa, f) and
    assign.getDest() = fa and
    not isJavaClearRhs(assign.getSource())
  )
  or
  exists(MethodAccess ma, FieldAccess fa |
    node = ma and
    classFieldInMethod(cls, m, fa, f) and
    ma.getQualifier() = fa and
    ma.getMethod().getName() in ["put", "putIfAbsent", "add", "addAll", "offer", "push", "set", "schedule", "submit", "lock"]
  )
}

/** Holds if `node` clears or releases instance field `f` inside `m`. */
predicate clearsClassField(Class cls, Method m, ControlFlowNode node, Field f) {
  exists(AssignExpr assign, FieldAccess fa |
    node = assign and
    classFieldInMethod(cls, m, fa, f) and
    assign.getDest() = fa and
    isJavaClearRhs(assign.getSource())
  )
  or
  exists(MethodAccess ma, FieldAccess fa |
    node = ma and
    classFieldInMethod(cls, m, fa, f) and
    ma.getQualifier() = fa and
    ma.getMethod().getName() in ["clear", "remove", "poll", "close", "cancel", "shutdown", "shutdownNow", "dispose", "destroy", "stop", "release", "unlock"]
  )
}

/** Holds if `node` performs a bulk/terminal release on field `f`. */
predicate bulkClearsClassField(Class cls, Method m, ControlFlowNode node, Field f) {
  exists(MethodAccess ma, FieldAccess fa |
    node = ma and
    classFieldInMethod(cls, m, fa, f) and
    ma.getQualifier() = fa and
    ma.getMethod().getName() in ["clear", "close", "cancel", "shutdown", "shutdownNow", "dispose", "destroy", "stop", "release", "unlock"]
  )
  or
  exists(AssignExpr assign, FieldAccess fa |
    node = assign and
    classFieldInMethod(cls, m, fa, f) and
    assign.getDest() = fa and
    assign.getSource() instanceof NullLiteral
  )
}

/** Holds if field `f` participates in a branch guard inside `m`. */
predicate guardedClassField(Class cls, Method m, Field f) {
  exists(FieldAccess fa |
    classFieldInMethod(cls, m, fa, f) and
    (
      exists(IfStmt ifs | ifs.getCondition().getAChildExpr*() = fa)
      or exists(ConditionalExpr ce | ce.getCondition().getAChildExpr*() = fa)
      or exists(WhileStmt ws | ws.getCondition().getAChildExpr*() = fa)
      or exists(SwitchStmt sw | sw.getExpr().getAChildExpr*() = fa)
    )
  )
}

/** Holds if `f` is an active state-machine field on `cls`. */
predicate isActiveStateField(Class cls, Field f) {
  exists(Method wm, ControlFlowNode w | populatesClassField(cls, wm, w, f)) and
  (
    exists(Method gm | guardedClassField(cls, gm, f))
    or exists(Method cm, ControlFlowNode c | clearsClassField(cls, cm, c, f))
  )
}

/** Holds if `f` holds a Java collection, timer, future, or closeable handle. */
predicate isResourceField(Class cls, Field f) {
  not f.isStatic() and
  cls.getASupertype*() = f.getDeclaringType() and
  f.getType().(RefType).getASupertype*().hasQualifiedName(
    ["java.util", "java.util.concurrent", "java.io", "java.lang", "java.net", "java.nio.channels"],
    ["Collection", "Map", "Future", "ScheduledFuture", "ExecutorService", "Timer", "AutoCloseable", "Closeable", "Socket", "Channel"]
  )
}

/** Holds if `node` sits inside the `try` block of a `try { ... } finally { ... }` statement. */
predicate isProtectedByFinally(ControlFlowNode node) {
  exists(TryStmt ts |
    exists(ts.getFinally()) and
    node.getEnclosingStmt().getEnclosingStmt*() = ts.getBlock()
  )
}

/** Holds if `m` is a pure sink-teardown method on `cls`. */
predicate isTeardownMethod(Class cls, Method m) {
  cls.inherits(m) and
  m.getReturnType() instanceof VoidType and
  exists(Field f, ControlFlowNode c | isResourceField(cls, f) and bulkClearsClassField(cls, m, c, f)) and
  not exists(Field f, ControlFlowNode w | isResourceField(cls, f) and populatesClassField(cls, m, w, f))
}
