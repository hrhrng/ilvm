---- MODULE hw_hyper ----
\* Independent hand-written TLA+ 2-trace self-composition cross-oracle for `ilvm hyper-check`.
\* Covers all 3 hyperproperty modes:
\*   1. Multi-Tenant Non-Interference (`ni_clean`, `ni_leaky`, `ni_guard_leak`)
\*   2. Crash / Sleep Transparency    (`ct_clean`, `ct_buggy`)
\*   3. Core Refinement Equivalence   (`eq_clean`, `eq_divergent`)

EXTENDS Naturals

CONSTANT MODE

\* Dual-trace state variables (Left trace = 1, Right trace = 2)
VARIABLES
  a1, b1, d1, v1, c1, r1,
  a2, b2, d2, v2, c2, r2

vars == <<a1, b1, d1, v1, c1, r1, a2, b2, d2, v2, c2, r2>>

Init ==
  /\ a1 = 0 /\ b1 = 0 /\ d1 = FALSE /\ v1 = 0 /\ c1 = 0 /\ r1 = FALSE
  /\ a2 = 0 /\ b2 = 0 /\ d2 = FALSE /\ v2 = 0 /\ c2 = 0 /\ r2 = FALSE

\* =========================================================================
\* Mode 1: Multi-Tenant Non-Interference
\*   High event: tenant_b_secret_op (runs independently on Left OR Right)
\*   Low event:  tenant_a_step      (must run in lockstep with matching enabledness)
\* =========================================================================
NI_High_Left ==
  /\ MODE \in {"ni_clean", "ni_leaky", "ni_guard_leak"}
  /\ b1 < 2
  /\ b1' = b1 + 1
  /\ UNCHANGED <<a1, d1, v1, c1, r1, a2, b2, d2, v2, c2, r2>>

NI_High_Right ==
  /\ MODE \in {"ni_clean", "ni_leaky", "ni_guard_leak"}
  /\ b2 < 2
  /\ b2' = b2 + 1
  /\ UNCHANGED <<a1, b1, d1, v1, c1, r1, a2, d2, v2, c2, r2>>

NI_Low_Enabled1 ==
  IF MODE = "ni_guard_leak" THEN (a1 < 2 /\ b1 = 0) ELSE (a1 < 2)

NI_Low_Enabled2 ==
  IF MODE = "ni_guard_leak" THEN (a2 < 2 /\ b2 = 0) ELSE (a2 < 2)

NI_Low_Lockstep ==
  /\ MODE \in {"ni_clean", "ni_leaky", "ni_guard_leak"}
  /\ NI_Low_Enabled1
  /\ NI_Low_Enabled2
  /\ a1' = IF MODE = "ni_leaky" /\ b1 > 0 THEN a1 + 2 ELSE a1 + 1
  /\ a2' = IF MODE = "ni_leaky" /\ b2 > 0 THEN a2 + 2 ELSE a2 + 1
  /\ UNCHANGED <<b1, d1, v1, c1, r1, b2, d2, v2, c2, r2>>

\* =========================================================================
\* Mode 2: Crash / Sleep Transparency
\*   Crash event resets volatile field `v` to 0 on either trace independently.
\*   Flows `touch_cache`/`warm` and `finish` run in lockstep.
\* =========================================================================
CT_Crash_Left ==
  /\ MODE \in {"ct_clean", "ct_buggy"}
  /\ v1' = 0
  /\ UNCHANGED <<a1, b1, d1, c1, r1, a2, b2, d2, v2, c2, r2>>

CT_Crash_Right ==
  /\ MODE \in {"ct_clean", "ct_buggy"}
  /\ v2' = 0
  /\ UNCHANGED <<a1, b1, d1, v1, c1, r1, a2, b2, d2, c2, r2>>

CT_Warm_Lockstep ==
  /\ MODE \in {"ct_clean", "ct_buggy"}
  /\ IF MODE = "ct_clean" THEN
       /\ v1' = IF v1 < 2 THEN v1 + 1 ELSE v1
       /\ v2' = IF v2 < 2 THEN v2 + 1 ELSE v2
     ELSE
       /\ v1 = 0 /\ v2 = 0
       /\ v1' = 1 /\ v2' = 1
  /\ UNCHANGED <<a1, b1, d1, c1, r1, a2, b2, d2, c2, r2>>

CT_Finish_Lockstep ==
  /\ MODE \in {"ct_clean", "ct_buggy"}
  /\ ~d1 /\ ~d2
  /\ IF MODE = "ct_clean" THEN
       /\ d1' = TRUE /\ d2' = TRUE
     ELSE
       /\ d1' = IF v1 = 1 THEN TRUE ELSE d1
       /\ d2' = IF v2 = 1 THEN TRUE ELSE d2
  /\ UNCHANGED <<a1, b1, v1, c1, r1, a2, b2, v2, c2, r2>>

\* =========================================================================
\* Mode 3: Reference vs Optimized Core Equivalence
\*   Left = reference core (`bump`: count+1; if count==2 then ready:=TRUE)
\*   Right = optimized core (`eq_clean`: same; `eq_divergent`: ready:=TRUE at count==1)
\* =========================================================================
EQ_Bump_Lockstep ==
  /\ MODE \in {"eq_clean", "eq_divergent"}
  /\ c1 < 2 /\ c2 < 2
  /\ c1' = c1 + 1
  /\ r1' = IF c1 + 1 = 2 THEN TRUE ELSE r1
  /\ c2' = c2 + 1
  /\ r2' = IF (MODE = "eq_divergent" /\ c2 + 1 = 1) \/ (c2 + 1 = 2) THEN TRUE ELSE r2
  /\ UNCHANGED <<a1, b1, d1, v1, a2, b2, d2, v2>>

Next ==
  \/ NI_High_Left \/ NI_High_Right \/ NI_Low_Lockstep
  \/ CT_Crash_Left \/ CT_Crash_Right \/ CT_Warm_Lockstep \/ CT_Finish_Lockstep
  \/ EQ_Bump_Lockstep

Spec == Init /\ [][Next]_vars

\* Hyperproperty Invariants:
\* 1. Non-Interference: low obs equal AND low enabledness identical
NonInterferenceInv ==
  (MODE \in {"ni_clean", "ni_leaky", "ni_guard_leak"}) =>
    /\ a1 = a2
    /\ NI_Low_Enabled1 = NI_Low_Enabled2

\* 2. Crash Transparency: durable obs equal AND enabledness of `warm`/`finish` matches
CrashTransparencyInv ==
  (MODE \in {"ct_clean", "ct_buggy"}) =>
    /\ d1 = d2
    /\ (MODE = "ct_buggy" => (v1 = 0) = (v2 = 0))

\* 3. Refinement Equivalence: observable fields (count, ready) equal
RefinementEquivInv ==
  (MODE \in {"eq_clean", "eq_divergent"}) =>
    /\ c1 = c2
    /\ r1 = r2

HyperInv == NonInterferenceInv /\ CrashTransparencyInv /\ RefinementEquivInv
====
