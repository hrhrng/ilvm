module MissionariesAndCannibals {
  pure val LOADS: Set[(int, int)] = Set((1, 0), (2, 0), (0, 1), (0, 2), (1, 1))

  var boat: str
  var eastM: int
  var eastC: int

  action init = all {
    boat' = "East",
    eastM' = 3,
    eastC' = 3,
  }

  def bankSafe(m: int, c: int): bool = m == 0 or c <= m

  action crossEastToWest(m: int, c: int): bool = all {
    boat == "East",
    m <= eastM,
    c <= eastC,
    bankSafe(eastM - m, eastC - c),
    bankSafe(3 - eastM + m, 3 - eastC + c),
    eastM' = eastM - m,
    eastC' = eastC - c,
    boat' = "West",
  }

  action crossWestToEast(m: int, c: int): bool = all {
    boat == "West",
    m <= 3 - eastM,
    c <= 3 - eastC,
    bankSafe(eastM + m, eastC + c),
    bankSafe(3 - eastM - m, 3 - eastC - c),
    eastM' = eastM + m,
    eastC' = eastC + c,
    boat' = "East",
  }

  action step = {
    nondet load = LOADS.oneOf()
    any {
      crossEastToWest(load._1, load._2),
      crossWestToEast(load._1, load._2),
    }
  }

  val solutionNotFound: bool = eastM + eastC > 0
}
