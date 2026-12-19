type Proc = "p1" | "p2";
type Pc = "a0" | "a1" | "a2" | "a3" | "cs" | "a4";

let flag: Record<Proc, boolean> = { p1: false, p2: false };
let turn: Proc = "p1";
let pc: Record<Proc, Pc> = { p1: "a0", p2: "a0" };

const other = (p: Proc): Proc => (p === "p1" ? "p2" : "p1");
const inCs = (p: Proc) => pc[p] === "cs" || pc[p] === "a4";
const flagActive = (s: Pc) => s === "a2" || s === "a3" || s === "cs" || s === "a4";
const beforeA3 = (s: Pc) => s === "a0" || s === "a1" || s === "a2";

export const stepProc = (p: Proc) => {
  const s = pc[p];
  if (s === "a0") {
    pc[p] = "a1";
  } else if (s === "a1") {
    flag[p] = true;
    pc[p] = "a2";
  } else if (s === "a2") {
    turn = other(p);
    pc[p] = "a3";
  } else if (s === "a3") {
    if (flag[other(p)] && turn !== p) return;
    pc[p] = "cs";
  } else if (s === "cs") {
    pc[p] = "a4";
  } else {
    flag[p] = false;
    pc[p] = "a0";
  }
};

export const petersonInv = () =>
  flag.p1 === flagActive(pc.p1) &&
  flag.p2 === flagActive(pc.p2) &&
  (!inCs("p1") || turn === "p1" || beforeA3(pc.p2)) &&
  (!inCs("p2") || turn === "p2" || beforeA3(pc.p1)) &&
  !(inCs("p1") && inCs("p2"));
