/**
 * @name Missing bulk teardown cleanup for resource collection in Python
 * @description Detects dict/set/list attributes that insert elements and release individual
 *              elements via `pop`/`remove` + `close`/`aclose`/`cancel`, yet the class defines
 *              neither `__del__`/`__exit__`/`__aexit__` nor any bulk `.clear()` teardown.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/python/missing-teardown-cleanup
 * @tags reliability
 *       state-machine
 *       resource-leak
 */

import python
import lib.IlvmStateLifecycle

from Class cls, string col
where
  exists(Function pm, ControlFlowNode p |
    not pm.getName() in ["__init__", "__post_init__"] and
    populatesSelfAttr(cls, pm, p, col)
  ) and
  exists(Function dm, Call remCall, Attribute mc, Attribute attr |
    selfAttrInMethod(cls, dm, attr, col) and
    remCall.getFunc() = mc and
    mc.getObject() = attr and
    mc.getName() in ["pop", "popleft", "popitem", "remove", "discard"] and
    exists(Call relCall, Attribute relAttr |
      relCall.getScope() = dm and
      relCall.getFunc() = relAttr and
      relAttr.getName() in ["close", "aclose", "cancel", "terminate", "kill", "shutdown", "dispose"]
    )
  ) and
  not exists(Function td |
    cls.getAMethod() = td and
    td.getName() in ["__del__", "__exit__", "__aexit__"]
  ) and
  not exists(Function cm, ControlFlowNode bc |
    bulkClearsSelfAttr(cls, cm, bc, col)
  )
select cls,
  "Class `" + cls.getName() + "` populates and individually releases entries in `" + col +
    "` without `__del__`/`__aexit__` or any bulk `.clear()` teardown."
