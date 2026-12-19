type NodeId = 0 | 1 | 2;
type Color = "white" | "black";

let active: [boolean, boolean, boolean] = [true, true, true];
let color: [Color, Color, Color] = ["white", "white", "white"];
let tpos: NodeId = 0;
let tcolor: Color = "black";

export const initiateProbe = () => {
  if (tpos !== 0 || (tcolor !== "black" && color[0] !== "black")) return;
  tpos = 2;
  tcolor = "white";
  color[0] = "white";
};

export const passToken = (i: 1 | 2) => {
  if (tpos !== i) return;
  if (active[i] && color[i] !== "black" && tcolor !== "black") return;
  tpos = (i - 1) as NodeId;
  if (color[i] === "black") tcolor = "black";
  color[i] = "white";
};

export const sendMsg = (src: NodeId, dst: NodeId) => {
  if (src === dst || !active[src]) return;
  active[dst] = true;
  if (dst > src) color[src] = "black";
};

export const deactivate = (n: NodeId) => {
  if (!active[n]) return;
  active[n] = false;
};

export const terminationDetection = () =>
  !(tpos === 0 && tcolor === "white" && color[0] === "white" && !active[0]) ||
  (!active[0] && !active[1] && !active[2]);
