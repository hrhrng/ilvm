type Proc = "p1" | "p2";
type Pc = "l0" | "l1" | "cs" | "l2";

let lockFree = true;
let pc: Record<Proc, Pc> = { p1: "l0", p2: "l0" };

const inCs = (p: Proc) => pc[p] === "cs" || pc[p] === "l2";

export const stepProc = (p: Proc) => {
  if (pc[p] === "l0") {
    pc[p] = "l1";
  } else if (pc[p] === "l1") {
    if (!lockFree) return;
    lockFree = false;
    pc[p] = "cs";
  } else if (pc[p] === "cs") {
    pc[p] = "l2";
  } else {
    lockFree = true;
    pc[p] = "l0";
  }
};

export const lockInv = () =>
  !(inCs("p1") && inCs("p2")) && (!(inCs("p1") || inCs("p2")) || !lockFree);
