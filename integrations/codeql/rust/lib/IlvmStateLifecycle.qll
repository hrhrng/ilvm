/**
 * Shared state-machine lifecycle predicates for Rust (`ilvm-ql`).
 *
 * Uses zero user-identifier wordlists: classification relies on Rust compiler-resolved
 * `Struct`, `StructField`, `FieldExpr`, `Impl`, `TryExpr`, `AwaitExpr`, and `CfgNode`
 * control-flow reachability.
 */
import rust
import codeql.rust.controlflow.ControlFlowGraph

/** Holds if `f` has a Rust standard/concurrency state-bearing type. */
predicate isStateBearingField(StructField f) {
  exists(string ty | ty = f.getTypeRepr().toString() |
    ty = "bool"
    or ty.regexpMatch(".*\\b(AtomicBool|Option|HashMap|BTreeMap|HashSet|BTreeSet|VecDeque|DashMap|IndexMap|JoinHandle|AbortHandle|Child|OwnedFd|RawFd|OnceLock|OnceCell)\\b.*")
  )
}

/** Holds if `f` owns a tracked resource container or handle (excludes pure bool flags). */
predicate isResourceField(StructField f) {
  exists(string ty | ty = f.getTypeRepr().toString() |
    ty.regexpMatch(".*\\b(Option|HashMap|BTreeMap|HashSet|BTreeSet|VecDeque|DashMap|IndexMap|JoinHandle|AbortHandle|Child|OwnedFd|RawFd)\\b.*")
  )
}

/** Holds if `f` is a collection field (`HashMap`, `BTreeMap`, `HashSet`, `BTreeSet`, `VecDeque`, `DashMap`). */
predicate isCollectionField(StructField f) {
  exists(string ty | ty = f.getTypeRepr().toString() |
    ty.regexpMatch(".*\\b(HashMap|BTreeMap|HashSet|BTreeSet|VecDeque|DashMap|IndexMap)\\b.*")
  )
}

/** Holds if `imp` is an `impl Drop for ...` block on struct `s`. */
predicate isDropImplFor(Impl imp, Struct s) {
  s.fromSource() and
  imp.fromSource() and
  imp.getTraitTy().toString().regexpMatch(".*\\bDrop\\b.*") and
  imp.getSelfTy().toString().regexpMatch(".*\\b" + s.getName().getText() + "\\b.*")
}

/** Holds if `expr` assigns to struct field `f` inside source callable `fn`. */
predicate writesField(Expr expr, StructField f, Function fn) {
  fn.fromSource() and
  (
    exists(AssignmentExpr assign, FieldExpr fe |
      assign = expr and
      fe = assign.getLhs() and
      fe.getStructField() = f and
      assign.getEnclosingCallable() = fn
    )
    or
    exists(MethodCallExpr mc, FieldExpr fe |
      mc = expr and
      fe = mc.getReceiver() and
      fe.getStructField() = f and
      mc.getIdentifier().getText() in [
        "insert", "push", "push_back", "replace", "set", "store", "swap", "get_or_insert",
        "get_or_insert_with"
      ] and
      mc.getEnclosingCallable() = fn
    )
  )
}

/** Holds if `expr` clears or releases struct field `f` inside source callable `fn`. */
predicate clearsField(Expr expr, StructField f, Function fn) {
  fn.fromSource() and
  (
    exists(AssignmentExpr assign, FieldExpr fe |
      assign = expr and
      fe = assign.getLhs() and
      fe.getStructField() = f and
      assign.getRhs().toString() in ["false", "None"] and
      assign.getEnclosingCallable() = fn
    )
    or
    exists(MethodCallExpr mc, FieldExpr fe |
      mc = expr and
      fe = mc.getReceiver() and
      fe.getStructField() = f and
      mc.getIdentifier().getText() in ["clear", "drain", "take", "remove", "abort"] and
      mc.getEnclosingCallable() = fn
    )
  )
}

/** Holds if `expr` performs a bulk/terminal release on collection or handle field `f`. */
predicate bulkClearsField(Expr expr, StructField f, Function fn) {
  fn.fromSource() and
  exists(MethodCallExpr mc, FieldExpr fe |
    mc = expr and
    fe = mc.getReceiver() and
    fe.getStructField() = f and
    mc.getIdentifier().getText() in ["clear", "drain", "abort"] and
    mc.getEnclosingCallable() = fn
  )
}

/** Holds if `f` participates in a control-flow branch guard (`if`/`while`/`match` condition). */
predicate guardedInFunction(StructField f, Function fn) {
  fn.fromSource() and
  exists(FieldExpr fe |
    fe.getStructField() = f and
    fe.getEnclosingCallable() = fn and
    (
      exists(IfExpr ie | fe.getParentNode*() = ie.getCondition())
      or exists(MatchExpr me | fe.getParentNode*() = me.getScrutinee())
      or exists(WhileExpr we | fe.getParentNode*() = we.getCondition())
    )
  )
}

/** Holds if `f` is an active state-machine variable (mutated AND guarded or toggled). */
predicate isActiveStateField(Struct s, StructField f) {
  s.fromSource() and
  s.getAStructField() = f and
  isStateBearingField(f) and
  exists(Expr w, Function wf | writesField(w, f, wf)) and
  (
    exists(Function gf | guardedInFunction(f, gf))
    or exists(Expr c, Function cf | clearsField(c, f, cf))
  )
}

/** Holds if `tryExpr` is guarded by an inline `.inspect_err`/`.map_err`/`.or_else` cleanup chain. */
predicate isGuardedTryExpr(TryExpr tryExpr) {
  exists(MethodCallExpr mc |
    mc.getParentNode*() = tryExpr.getExpr() and
    mc.getIdentifier().getText() in ["inspect_err", "map_err", "or_else"]
  )
}

/**
 * Linear forward CFG reachability from a state-field write `writeNode` inside `fn`
 * without passing through any node that clears `f`.
 */
predicate reachesFromWriteWithoutClearing(
  CfgNode cur, CfgNode writeNode, StructField f, Function fn
) {
  fn.fromSource() and
  isStateBearingField(f) and
  exists(Expr w |
    writesField(w, f, fn) and
    not clearsField(w, f, fn) and
    writeNode.getAstNode() = w and
    cur = writeNode.getASuccessor() and
    not clearsField(cur.getAstNode(), f, fn)
  )
  or
  exists(CfgNode prev |
    reachesFromWriteWithoutClearing(prev, writeNode, f, fn) and
    cur = prev.getASuccessor() and
    not clearsField(cur.getAstNode(), f, fn)
  )
}

/**
 * Linear forward CFG reachability from an `.await` node `awaitNode` (already reachable from a
 * state-field write) to a later node inside `fn` without clearing `f` in between.
 */
predicate reachesAfterAwaitWithoutClearing(
  CfgNode cur, CfgNode awaitNode, StructField f, Function fn
) {
  exists(AwaitExpr aw, CfgNode writeNode |
    aw.getEnclosingCallable() = fn and
    awaitNode.getAstNode() = aw and
    reachesFromWriteWithoutClearing(awaitNode, writeNode, f, fn) and
    cur = awaitNode.getASuccessor()
  )
  or
  exists(CfgNode prev |
    reachesAfterAwaitWithoutClearing(prev, awaitNode, f, fn) and
    not clearsField(prev.getAstNode(), f, fn) and
    cur = prev.getASuccessor()
  )
}
