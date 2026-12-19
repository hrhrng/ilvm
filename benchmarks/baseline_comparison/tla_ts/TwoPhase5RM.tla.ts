type Rm = "r1" | "r2" | "r3" | "r4" | "r5";
type RmState = "working" | "prepared" | "committed" | "aborted";
type TmState = "init" | "committed" | "aborted";

const RMS: readonly Rm[] = ["r1", "r2", "r3", "r4", "r5"];

let rmState: Record<Rm, RmState> = {
  r1: "working",
  r2: "working",
  r3: "working",
  r4: "working",
  r5: "working",
};
let tmState: TmState = "init";
let tmPrepared: Record<Rm, boolean> = {
  r1: false,
  r2: false,
  r3: false,
  r4: false,
  r5: false,
};
let msgPrepared: Record<Rm, boolean> = {
  r1: false,
  r2: false,
  r3: false,
  r4: false,
  r5: false,
};
let msgCommit = false;
let msgAbort = false;

export const tmRcvPrepared = (r: Rm) => {
  if (tmState !== "init" || !msgPrepared[r]) return;
  tmPrepared[r] = true;
};

export const tmCommit = () => {
  if (tmState !== "init" || !RMS.every((r) => tmPrepared[r])) return;
  tmState = "committed";
  msgCommit = true;
};

export const tmAbort = () => {
  if (tmState !== "init") return;
  tmState = "aborted";
  msgAbort = true;
};

export const rmPrepare = (r: Rm) => {
  if (rmState[r] !== "working") return;
  rmState[r] = "prepared";
  msgPrepared[r] = true;
};

export const rmChooseToAbort = (r: Rm) => {
  if (rmState[r] !== "working") return;
  rmState[r] = "aborted";
};

export const rmRcvCommit = (r: Rm) => {
  if (!msgCommit) return;
  rmState[r] = "committed";
};

export const rmRcvAbort = (r: Rm) => {
  if (!msgAbort) return;
  rmState[r] = "aborted";
};

export const tcConsistent = () =>
  RMS.every((r1) =>
    RMS.every((r2) => !(rmState[r1] === "aborted" && rmState[r2] === "committed")),
  );
