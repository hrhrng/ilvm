/**
 * @name Asymmetric resource cleanup in Rust teardown / Drop
 * @description Detects Rust structs whose `Drop` or bulk teardown releases at least one
 *              tracked resource field while leaving another populated lifecycle resource uncleaned.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/rust/asymmetric-teardown-cleanup
 * @tags reliability
 *       state-machine
 *       resource-leak
 */

import rust
import lib.IlvmStateLifecycle

predicate isTeardownFor(Function fn, Struct s) {
  exists(Impl imp |
    isDropImplFor(imp, s) and
    imp.getAssocItemList().getAnAssocItem() = fn
  )
  or
  exists(StructField cleared, Expr c |
    s.getAStructField() = cleared and
    isResourceField(cleared) and
    bulkClearsField(c, cleared, fn) and
    not exists(StructField pop, Expr p |
      s.getAStructField() = pop and
      isResourceField(pop) and
      writesField(p, pop, fn)
    )
  )
}

from Struct s, Function td, StructField leaked
where
  s.fromSource() and
  isTeardownFor(td, s) and
  s.getAStructField() = leaked and
  isResourceField(leaked) and
  isActiveStateField(s, leaked) and
  exists(StructField cleaned, Expr c |
    s.getAStructField() = cleaned and
    isResourceField(cleaned) and
    clearsField(c, cleaned, td)
  ) and
  not exists(Expr c | clearsField(c, leaked, td))
select td,
  "Teardown `" + td.getName().getText() + "` on `" + s.getName().getText() +
    "` releases some resources but never clears tracked field `" + leaked.getName().getText() + "`."
