type Bank = "East" | "West";
type Load = "1m" | "2m" | "1c" | "2c" | "1m1c";

let boat: Bank = "East";
let eastM = 3;
let eastC = 3;

const bankSafe = (m: number, c: number) => m === 0 || c <= m;

const loadM = (l: Load) => (l === "1m" || l === "1m1c" ? 1 : l === "2m" ? 2 : 0);
const loadC = (l: Load) => (l === "1c" || l === "1m1c" ? 1 : l === "2c" ? 2 : 0);

export const crossEastToWest = (l: Load) => {
  const m = loadM(l);
  const c = loadC(l);
  if (boat !== "East" || m > eastM || c > eastC) return;
  const newEastM = eastM - m;
  const newEastC = eastC - c;
  if (!bankSafe(newEastM, newEastC) || !bankSafe(3 - newEastM, 3 - newEastC)) return;
  eastM = newEastM;
  eastC = newEastC;
  boat = "West";
};

export const crossWestToEast = (l: Load) => {
  const m = loadM(l);
  const c = loadC(l);
  if (boat !== "West" || m > 3 - eastM || c > 3 - eastC) return;
  const newEastM = eastM + m;
  const newEastC = eastC + c;
  if (!bankSafe(newEastM, newEastC) || !bankSafe(3 - newEastM, 3 - newEastC)) return;
  eastM = newEastM;
  eastC = newEastC;
  boat = "East";
};

export const solutionNotFound = () => eastM + eastC > 0;
