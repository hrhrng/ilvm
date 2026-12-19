let big = 0;
let small = 0;

export const fillSmall = () => {
  small = 3;
};

export const fillBig = () => {
  big = 5;
};

export const emptySmall = () => {
  small = 0;
};

export const emptyBig = () => {
  big = 0;
};

export const smallToBig = () => {
  const nb = big + small < 5 ? big + small : 5;
  small = small - (nb - big);
  big = nb;
};

export const bigToSmall = () => {
  const ns = big + small < 3 ? big + small : 3;
  big = big - (ns - small);
  small = ns;
};

export const typeOK = () => small >= 0 && small <= 3 && big >= 0 && big <= 5;
