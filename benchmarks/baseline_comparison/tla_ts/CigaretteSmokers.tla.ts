type Offer = "MatchesPaper" | "MatchesTobacco" | "PaperTobacco";
type Dealer = Offer | "Empty";

let smokeMatches = false;
let smokePaper = false;
let smokeTobacco = false;
let dealer: Dealer = "MatchesPaper";

export const startSmoking = () => {
  if (dealer === "Empty") return;
  smokeMatches = dealer === "PaperTobacco";
  smokePaper = dealer === "MatchesTobacco";
  smokeTobacco = dealer === "MatchesPaper";
  dealer = "Empty";
};

export const stopSmoking = (nextOffer: Offer) => {
  if (dealer !== "Empty") return;
  smokeMatches = false;
  smokePaper = false;
  smokeTobacco = false;
  dealer = nextOffer;
};

export const atMostOne = () =>
  !(smokeMatches && smokePaper) &&
  !(smokeMatches && smokeTobacco) &&
  !(smokePaper && smokeTobacco);
