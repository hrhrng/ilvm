/**
 * @name Missing teardown cleanup for effectfully released Rust collection
 * @description Detects collection fields populated by one method and whose removed elements
 *              are passed to a release call in another method, yet the owning struct defines
 *              neither `impl Drop` nor any bulk `.clear()` / `.drain()` teardown path.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/rust/missing-teardown-cleanup
 * @tags reliability
 *       state-machine
 *       resource-leak
 */

import rust
import lib.IlvmStateLifecycle

from Struct s, StructField col, MethodCallExpr rem
where
  s.fromSource() and
  s.getAStructField() = col and
  isCollectionField(col) and
  exists(Expr w, Function wf | writesField(w, col, wf)) and
  rem.getIdentifier().getText() in ["remove", "pop", "pop_front", "pop_back"] and
  exists(FieldExpr fe | fe = rem.getReceiver() and fe.getStructField() = col) and
  not exists(Impl dropImp | isDropImplFor(dropImp, s)) and
  not exists(Expr bc, Function bf | bulkClearsField(bc, col, bf))
select s,
  "Struct `" + s.getName().getText() + "` stores lifecycle resources in collection `" +
    col.getName().getText() + "` (insert + single-item remove) without `impl Drop` or bulk `.drain()`/`.clear()`."
