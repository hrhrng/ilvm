module EWD840 {
  pure val NODES: Set[int] = Set(0, 1, 2)

  var active: int -> bool
  var color: int -> str
  var tpos: int
  var tcolor: str

  action init = all {
    active' = NODES.mapBy(_ => true),
    color' = NODES.mapBy(_ => "white"),
    tpos' = 0,
    tcolor' = "black",
  }

  action initiateProbe: bool = all {
    tpos == 0,
    tcolor == "black" or color.get(0) == "black",
    tpos' = 2,
    tcolor' = "white",
    color' = color.set(0, "white"),
    active' = active,
  }

  action passToken(i: int): bool = all {
    i > 0,
    tpos == i,
    not(active.get(i)) or color.get(i) == "black" or tcolor == "black",
    tpos' = i - 1,
    tcolor' = if (color.get(i) == "black") "black" else tcolor,
    color' = color.set(i, "white"),
    active' = active,
  }

  action sendMsg(src: int, dst: int): bool = all {
    src != dst,
    active.get(src),
    active' = active.set(dst, true),
    color' = if (dst > src) color.set(src, "black") else color,
    tpos' = tpos,
    tcolor' = tcolor,
  }

  action deactivate(n: int): bool = all {
    active.get(n),
    active' = active.set(n, false),
    color' = color,
    tpos' = tpos,
    tcolor' = tcolor,
  }

  action step = {
    nondet src = NODES.oneOf()
    nondet dst = NODES.oneOf()
    any {
      initiateProbe,
      passToken(2),
      passToken(1),
      sendMsg(src, dst),
      deactivate(src),
    }
  }

  val terminationDetection: bool =
    (tpos == 0 and tcolor == "white" and color.get(0) == "white" and not(active.get(0)))
      implies NODES.forall(n => not(active.get(n)))
}
