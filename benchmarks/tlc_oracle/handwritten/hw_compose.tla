---- MODULE hw_compose ----
\* Independent hand-written TLA+ cross-oracle for Assume-Guarantee Composition (`ilvm compose`).
\* Models synchronized RPC product automaton Client (A) x Store (B) with:
\*   - rpc_acquire -> Store::acquire_lock (requires ~b_locked)
\*   - rpc_write   -> Store::persist_data (requires b_locked)
\*   - Outcomes: Ok (synchronized), Rejected (callee unchanged),
\*               Ambiguous(applied=false) (callee unchanged),
\*               Ambiguous(applied=true)  (synchronized callee execution)
\*   - Independent Store transitions (matching `compose.rs` interleaving).
\*
\* Modes:
\*   "safe"           : client acquires lock then writes; Ambiguous on acq returns to Idle -> JointInv OK
\*   "safe_strict_ag" : client moves to Failed on Ambiguous acq (never retries acquire) -> JointInv & StrictAGInv OK
\*   "skip_lock"      : client calls rpc_write without acquiring lock -> StrictAGInv FAILS
\*   "amb_bug"        : client marks Committed on Ambiguous(applied=false) -> JointInv FAILS

EXTENDS Naturals

CONSTANT MODE

VARIABLES a_phase, a_has_lock, a_pc, b_locked, b_persisted

vars == <<a_phase, a_has_lock, a_pc, b_locked, b_persisted>>

Init ==
  /\ a_phase = "Idle"
  /\ a_has_lock = FALSE
  /\ a_pc = "Idle"
  /\ b_locked = FALSE
  /\ b_persisted = FALSE

\* --- Client independent flow start ---
A_Start ==
  /\ a_pc = "Idle"
  /\ a_phase = "Idle"
  /\ IF MODE = "skip_lock" THEN
       /\ a_phase' = "Idle"
       /\ a_pc' = "wr"
       /\ UNCHANGED <<a_has_lock, b_locked, b_persisted>>
     ELSE
       /\ a_phase' = "Locking"
       /\ a_pc' = "acq"
       /\ UNCHANGED <<a_has_lock, b_locked, b_persisted>>

\* --- Synchronized RPC: @acq rpc_acquire -> Store::acquire_lock ---
RPC_Acq_Ok ==
  /\ a_pc = "acq"
  /\ ~b_locked
  /\ b_locked' = TRUE
  /\ a_has_lock' = TRUE
  /\ a_pc' = "wr"
  /\ UNCHANGED <<a_phase, b_persisted>>

RPC_Acq_Rej ==
  /\ a_pc = "acq"
  /\ a_phase' = IF MODE = "safe_strict_ag" THEN "Failed" ELSE "Idle"
  /\ a_pc' = "Idle"
  /\ UNCHANGED <<a_has_lock, b_locked, b_persisted>>

RPC_Acq_Amb0 ==
  /\ a_pc = "acq"
  /\ a_phase' = IF MODE = "safe_strict_ag" THEN "Failed" ELSE "Idle"
  /\ a_pc' = "Idle"
  /\ UNCHANGED <<a_has_lock, b_locked, b_persisted>>

RPC_Acq_Amb1 ==
  /\ a_pc = "acq"
  /\ ~b_locked
  /\ b_locked' = TRUE
  /\ a_phase' = IF MODE = "safe_strict_ag" THEN "Failed" ELSE "Idle"
  /\ a_pc' = "Idle"
  /\ UNCHANGED <<a_has_lock, b_persisted>>

\* --- Synchronized RPC: @wr rpc_write -> Store::persist_data ---
RPC_Wr_Ok ==
  /\ a_pc = "wr"
  /\ b_locked
  /\ b_persisted' = TRUE
  /\ a_phase' = "Committed"
  /\ a_pc' = "Idle"
  /\ UNCHANGED <<a_has_lock, b_locked>>

RPC_Wr_Rej ==
  /\ a_pc = "wr"
  /\ a_pc' = "Idle"
  /\ UNCHANGED <<a_phase, a_has_lock, b_locked, b_persisted>>

RPC_Wr_Amb0 ==
  /\ a_pc = "wr"
  /\ a_phase' = IF MODE = "amb_bug" THEN "Committed" ELSE a_phase
  /\ a_pc' = "Idle"
  /\ UNCHANGED <<a_has_lock, b_locked, b_persisted>>

RPC_Wr_Amb1 ==
  /\ a_pc = "wr"
  /\ b_locked
  /\ b_persisted' = TRUE
  /\ a_phase' = IF MODE = "amb_bug" THEN "Committed" ELSE a_phase
  /\ a_pc' = "Idle"
  /\ UNCHANGED <<a_has_lock, b_locked>>

\* --- Store independent transitions (only when MODE does not restrict external callers) ---
B_Indep_Acq ==
  /\ MODE /= "safe_strict_ag"
  /\ ~b_locked
  /\ b_locked' = TRUE
  /\ UNCHANGED <<a_phase, a_has_lock, a_pc, b_persisted>>

B_Indep_Persist ==
  /\ MODE /= "safe_strict_ag"
  /\ b_locked
  /\ b_persisted' = TRUE
  /\ UNCHANGED <<a_phase, a_has_lock, a_pc, b_locked>>

Next ==
  \/ A_Start
  \/ RPC_Acq_Ok \/ RPC_Acq_Rej \/ RPC_Acq_Amb0 \/ RPC_Acq_Amb1
  \/ RPC_Wr_Ok \/ RPC_Wr_Rej \/ RPC_Wr_Amb0 \/ RPC_Wr_Amb1
  \/ B_Indep_Acq \/ B_Indep_Persist

Spec == Init /\ [][Next]_vars

JointInv ==
  (a_phase = "Committed") => (b_persisted /\ b_locked)

StrictAGInv ==
  /\ (a_pc = "acq") => ~b_locked
  /\ (a_pc = "wr")  => b_locked
====
