module Lock {
  pure val PROCS: Set[int] = Set(1, 2)

  var lockFree: bool
  var pc: int -> str

  action init = all {
    lockFree' = true,
    pc' = PROCS.mapBy(_ => "l0"),
  }

  def inCs(p: int): bool = pc.get(p) == "cs" or pc.get(p) == "l2"

  action stepProc(p: int): bool = any {
    all { pc.get(p) == "l0", pc' = pc.set(p, "l1"), lockFree' = lockFree },
    all { pc.get(p) == "l1", lockFree, lockFree' = false, pc' = pc.set(p, "cs") },
    all { pc.get(p) == "cs", pc' = pc.set(p, "l2"), lockFree' = lockFree },
    all { pc.get(p) == "l2", lockFree' = true, pc' = pc.set(p, "l0") },
  }

  action step = {
    nondet p = PROCS.oneOf()
    stepProc(p)
  }

  val lockInv: bool =
    not(inCs(1) and inCs(2)) and ((inCs(1) or inCs(2)) implies not(lockFree))
}
