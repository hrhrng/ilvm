module TwoPhase5RM {
  type Rm = str
  type RmState = str
  type TmState = str

  pure val RMS: Set[Rm] = Set("r1", "r2", "r3", "r4", "r5")

  var rmState: Rm -> RmState
  var tmState: TmState
  var tmPrepared: Set[Rm]
  var msgPrepared: Set[Rm]
  var msgCommit: bool
  var msgAbort: bool

  action init = all {
    rmState' = RMS.mapBy(_ => "working"),
    tmState' = "init",
    tmPrepared' = Set(),
    msgPrepared' = Set(),
    msgCommit' = false,
    msgAbort' = false,
  }

  action tmRcvPrepared(r: Rm): bool = all {
    tmState == "init",
    msgPrepared.contains(r),
    tmPrepared' = tmPrepared.union(Set(r)),
    rmState' = rmState,
    tmState' = tmState,
    msgPrepared' = msgPrepared,
    msgCommit' = msgCommit,
    msgAbort' = msgAbort,
  }

  action tmCommit: bool = all {
    tmState == "init",
    tmPrepared == RMS,
    tmState' = "committed",
    msgCommit' = true,
    rmState' = rmState,
    tmPrepared' = tmPrepared,
    msgPrepared' = msgPrepared,
    msgAbort' = msgAbort,
  }

  action tmAbort: bool = all {
    tmState == "init",
    tmState' = "aborted",
    msgAbort' = true,
    rmState' = rmState,
    tmPrepared' = tmPrepared,
    msgPrepared' = msgPrepared,
    msgCommit' = msgCommit,
  }

  action rmPrepare(r: Rm): bool = all {
    rmState.get(r) == "working",
    rmState' = rmState.set(r, "prepared"),
    msgPrepared' = msgPrepared.union(Set(r)),
    tmState' = tmState,
    tmPrepared' = tmPrepared,
    msgCommit' = msgCommit,
    msgAbort' = msgAbort,
  }

  action rmChooseToAbort(r: Rm): bool = all {
    rmState.get(r) == "working",
    rmState' = rmState.set(r, "aborted"),
    tmState' = tmState,
    tmPrepared' = tmPrepared,
    msgPrepared' = msgPrepared,
    msgCommit' = msgCommit,
    msgAbort' = msgAbort,
  }

  action rmRcvCommit(r: Rm): bool = all {
    msgCommit,
    rmState' = rmState.set(r, "committed"),
    tmState' = tmState,
    tmPrepared' = tmPrepared,
    msgPrepared' = msgPrepared,
    msgCommit' = msgCommit,
    msgAbort' = msgAbort,
  }

  action rmRcvAbort(r: Rm): bool = all {
    msgAbort,
    rmState' = rmState.set(r, "aborted"),
    tmState' = tmState,
    tmPrepared' = tmPrepared,
    msgPrepared' = msgPrepared,
    msgCommit' = msgCommit,
    msgAbort' = msgAbort,
  }

  action step = {
    nondet r = RMS.oneOf()
    any {
      tmCommit,
      tmAbort,
      tmRcvPrepared(r),
      rmPrepare(r),
      rmChooseToAbort(r),
      rmRcvCommit(r),
      rmRcvAbort(r),
    }
  }

  val tcConsistent: bool =
    RMS.forall(r1 =>
      RMS.forall(r2 =>
        not(rmState.get(r1) == "aborted" and rmState.get(r2) == "committed")
      )
    )
}
