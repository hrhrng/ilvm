---- MODULE hw_async_close_race ----
\* Independent hand-written TLA+ reference model for concurrent async connect/close race.
\* `MAX_CONC = 1` (sequential): safe.
\* `MAX_CONC = 2` (concurrent): `connect()` suspends at `@await_dial`, `close()` races,
\* then `connect()` resumes and sets `has_conn = TRUE` while `closed = TRUE` -> violates INV_NO_ZOMBIE_CONN!

EXTENDS Naturals

CONSTANTS MAX_CONC

VARIABLES closed, has_conn, parked_dials

vars == <<closed, has_conn, parked_dials>>

Init ==
  /\ closed = FALSE
  /\ has_conn = FALSE
  /\ parked_dials = 0

ConnectStart ==
  /\ parked_dials < MAX_CONC
  /\ ~closed
  /\ parked_dials' = parked_dials + 1
  /\ UNCHANGED <<closed, has_conn>>

ConnectDialOk ==
  /\ parked_dials > 0
  /\ parked_dials' = parked_dials - 1
  /\ has_conn' = TRUE
  /\ UNCHANGED <<closed>>

ConnectDialFail ==
  /\ parked_dials > 0
  /\ parked_dials' = parked_dials - 1
  /\ UNCHANGED <<closed, has_conn>>

CloseCall ==
  /\ parked_dials < MAX_CONC
  /\ closed' = TRUE
  /\ has_conn' = FALSE
  /\ UNCHANGED <<parked_dials>>

Next == ConnectStart \/ ConnectDialOk \/ ConnectDialFail \/ CloseCall
Spec == Init /\ [][Next]_vars

INV_NO_ZOMBIE_CONN == closed => ~has_conn
====
