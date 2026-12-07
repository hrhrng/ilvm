/**
 * @name InterruptedException / blocking call cancel state tear in Java
 * @description Detects Java methods that mutate a state field before a blocking/interruptible
 *              call (`Future.get()`, `Thread.sleep()`, `BlockingQueue.take()`, `Condition.await()`)
 *              and clear it afterward without `try/finally` protection.
 * @kind problem
 * @problem.severity error
 * @precision high
 * @id ilvm/java/interrupt-cancel-unsafe
 * @tags reliability
 *       state-machine
 *       concurrency
 */

import java
import lib.IlvmStateLifecycle

from Class cls, Method m, ControlFlowNode w, MethodAccess blocking, ControlFlowNode c, Field f
where
  cls.fromSource() and
  populatesClassField(cls, m, w, f) and
  blocking.getEnclosingCallable() = m and
  blocking.getMethod().getAnException().getType().hasQualifiedName("java.lang", "InterruptedException") and
  not isProtectedByFinally(blocking) and
  w.getASuccessor+() = blocking and
  clearsClassField(cls, m, c, f) and
  blocking.getASuccessor+() = c
select blocking,
  "Java method `" + cls.getName() + "." + m.getName() + "()` mutates `" + f.getName() +
    "` before interruptible call `" + blocking.getMethod().getName() +
    "()` and restores afterward without `try/finally`."
