module TCommit {
  type Rm = str
  type RmState = str

  pure val RMS: Set[Rm] = Set("r1", "r2", "r3")

  var rmState: Rm -> RmState

  action init = {
    rmState' = RMS.mapBy(_ => "working")
  }

  def canCommit: bool =
    RMS.forall(r => rmState.get(r) == "prepared" or rmState.get(r) == "committed")

  def notCommitted: bool =
    RMS.forall(r => rmState.get(r) != "committed")

  action prepare(r: Rm): bool = all {
    rmState.get(r) == "working",
    rmState' = rmState.set(r, "prepared"),
  }

  action decide(r: Rm): bool = any {
    all {
      rmState.get(r) == "prepared",
      canCommit,
      rmState' = rmState.set(r, "committed"),
    },
    all {
      rmState.get(r) == "working" or rmState.get(r) == "prepared",
      notCommitted,
      rmState' = rmState.set(r, "aborted"),
    },
  }

  action step = {
    nondet r = RMS.oneOf()
    any {
      prepare(r),
      decide(r),
    }
  }

  val tcConsistent: bool =
    RMS.forall(r1 =>
      RMS.forall(r2 =>
        not(rmState.get(r1) == "aborted" and rmState.get(r2) == "committed")
      )
    )
}
