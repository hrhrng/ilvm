type Rm = "r1" | "r2" | "r3";
type RmState = "working" | "prepared" | "committed" | "aborted";

const RMS: readonly Rm[] = ["r1", "r2", "r3"];

let rmState: Record<Rm, RmState> = {
  r1: "working",
  r2: "working",
  r3: "working",
};

const canCommit = () =>
  RMS.every((r) => rmState[r] === "prepared" || rmState[r] === "committed");

const notCommitted = () => RMS.every((r) => rmState[r] !== "committed");

export const prepare = (r: Rm) => {
  if (rmState[r] !== "working") return;
  rmState[r] = "prepared";
};

export const commit = (r: Rm) => {
  if (rmState[r] !== "prepared" || !canCommit()) return;
  rmState[r] = "committed";
};

export const abort = (r: Rm) => {
  if ((rmState[r] !== "working" && rmState[r] !== "prepared") || !notCommitted()) return;
  rmState[r] = "aborted";
};

export const tcConsistent = () =>
  RMS.every((r1) =>
    RMS.every((r2) => !(rmState[r1] === "aborted" && rmState[r2] === "committed")),
  );
