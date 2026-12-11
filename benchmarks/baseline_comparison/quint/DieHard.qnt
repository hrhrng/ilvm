module DieHard {
  var big: int
  var small: int

  action init = all {
    big' = 0,
    small' = 0,
  }

  def min2(a: int, b: int): int = if (a < b) a else b

  action fillSmall: bool = all { small' = 3, big' = big }
  action fillBig: bool = all { big' = 5, small' = small }
  action emptySmall: bool = all { small' = 0, big' = big }
  action emptyBig: bool = all { big' = 0, small' = small }

  action smallToBig: bool = {
    val nb = min2(big + small, 5)
    all {
      small' = small - (nb - big),
      big' = nb,
    }
  }

  action bigToSmall: bool = {
    val ns = min2(big + small, 3)
    all {
      big' = big - (ns - small),
      small' = ns,
    }
  }

  action step = any {
    fillSmall,
    fillBig,
    emptySmall,
    emptyBig,
    smallToBig,
    bigToSmall,
  }

  val typeOK: bool = small >= 0 and small <= 3 and big >= 0 and big <= 5
}
