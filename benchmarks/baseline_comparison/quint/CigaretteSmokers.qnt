module CigaretteSmokers {
  pure val OFFERS: Set[str] = Set("MatchesPaper", "MatchesTobacco", "PaperTobacco")

  var smokeMatches: bool
  var smokePaper: bool
  var smokeTobacco: bool
  var dealer: str

  action init = all {
    smokeMatches' = false,
    smokePaper' = false,
    smokeTobacco' = false,
    dealer' = "MatchesPaper",
  }

  action startSmoking: bool = all {
    dealer != "Empty",
    smokeMatches' = (dealer == "PaperTobacco"),
    smokePaper' = (dealer == "MatchesTobacco"),
    smokeTobacco' = (dealer == "MatchesPaper"),
    dealer' = "Empty",
  }

  action stopSmoking: bool = {
    nondet nextOffer = OFFERS.oneOf()
    all {
      dealer == "Empty",
      smokeMatches' = false,
      smokePaper' = false,
      smokeTobacco' = false,
      dealer' = nextOffer,
    }
  }

  action step = any { startSmoking, stopSmoking }

  val atMostOne: bool =
    not(smokeMatches and smokePaper)
      and not(smokeMatches and smokeTobacco)
      and not(smokePaper and smokeTobacco)
}
