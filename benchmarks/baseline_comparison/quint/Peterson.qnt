module Peterson {
  pure val PROCS: Set[int] = Set(1, 2)

  var flag: int -> bool
  var turn: int
  var pc: int -> str

  action init = all {
    flag' = PROCS.mapBy(_ => false),
    turn' = 1,
    pc' = PROCS.mapBy(_ => "a0"),
  }

  def other(p: int): int = if (p == 1) 2 else 1
  def inCs(p: int): bool = pc.get(p) == "cs" or pc.get(p) == "a4"
  def flagActive(s: str): bool = Set("a2", "a3", "cs", "a4").contains(s)

  action stepProc(p: int): bool = any {
    all { pc.get(p) == "a0", pc' = pc.set(p, "a1"), flag' = flag, turn' = turn },
    all { pc.get(p) == "a1", flag' = flag.set(p, true), pc' = pc.set(p, "a2"), turn' = turn },
    all { pc.get(p) == "a2", turn' = other(p), pc' = pc.set(p, "a3"), flag' = flag },
    all {
      pc.get(p) == "a3",
      not(flag.get(other(p))) or turn == p,
      pc' = pc.set(p, "cs"),
      flag' = flag,
      turn' = turn,
    },
    all { pc.get(p) == "cs", pc' = pc.set(p, "a4"), flag' = flag, turn' = turn },
    all { pc.get(p) == "a4", flag' = flag.set(p, false), pc' = pc.set(p, "a0"), turn' = turn },
  }

  action step = {
    nondet p = PROCS.oneOf()
    stepProc(p)
  }

  val petersonInv: bool =
    (flag.get(1) == flagActive(pc.get(1)))
      and (flag.get(2) == flagActive(pc.get(2)))
      and (inCs(1) implies (turn == 1 or Set("a0", "a1", "a2").contains(pc.get(2))))
      and (inCs(2) implies (turn == 2 or Set("a0", "a1", "a2").contains(pc.get(1))))
      and not(inCs(1) and inCs(2))
}
