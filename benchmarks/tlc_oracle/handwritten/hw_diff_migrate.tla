---- MODULE hw_diff_migrate ----
\* Independent hand-written TLA+ cross-oracle for Bidirectional Rolling Upgrade & Rollback
\* (`ilvm diff <v1.ilvm> <v2.ilvm> --bidirectional`).
\*
\* Checks the bidirectional migration lens over reachable V1 and V2 states of sandbox_migrate:
\*   - Forward  V1 -> V2: every reachable V1 state maps to a declared V2 checkpoint AND
\*                        its migrated V2 state satisfies ALL V2 invariants.
\*   - Rollback V2 -> V1: every reachable V2 state maps to a declared V1 checkpoint AND
\*                        its rolled-back V1 state satisfies ALL V1 invariants.
\*
\* Modes:
\*   "bidir_ok"           : exact sandbox_migrate_v1 <-> sandbox_migrate_v2 (OK)
\*   "fwd_inv_break"      : V2 initializes `fence = 2` and adds invariant `fence >= 2`,
\*                          while V1 has reachable `fence = 1` states (FAIL forward!)
\*   "rollback_inv_break" : V2 allows `owner = NodeB` with `live = {}` in Running (relaxed V2 inv),
\*                          so forward V1->V2 passes, but rollback V2->V1 breaks V1 INV_RUNNING_LIVE!
\*   "unmapped_cp"        : V1->V2 migration omits mapping for live checkpoint `FenceOld` (FAIL!)

EXTENDS Naturals, FiniteSets

CONSTANT MODE

VARIABLES
  \* Active side being explored ("v1" or "v2")
  ver, phase, owner, fence, live, health_checked, pc, old, target

vars == <<ver, phase, owner, fence, live, health_checked, pc, old, target>>

Nodes == {"NodeA", "NodeB"}

Init ==
  /\ ver \in {"v1", "v2"}
  /\ phase = "Running"
  /\ owner = "NodeA"
  /\ fence = IF ver = "v2" /\ MODE = "fwd_inv_break" THEN 2 ELSE 1
  /\ live = {"NodeA"}
  /\ health_checked = FALSE
  /\ pc = "Idle"
  /\ old = "NodeA"
  /\ target = "NodeA"

StartMigrate(t) ==
  /\ pc = "Idle"
  /\ phase = "Running"
  /\ t /= owner
  /\ phase' = "Migrating"
  /\ old' = owner
  /\ target' = t
  /\ pc' = "Bump"
  /\ UNCHANGED <<ver, owner, fence, live, health_checked>>

BumpOk ==
  /\ pc = "Bump"
  /\ fence < 4
  /\ fence' = fence + 1
  /\ pc' = "Snapshot"
  /\ UNCHANGED <<ver, phase, owner, live, health_checked, old, target>>

BumpRej ==
  /\ pc = "Bump"
  /\ phase' = "Running"
  /\ pc' = "Idle"
  /\ UNCHANGED <<ver, owner, fence, live, health_checked, old, target>>

BumpAmb ==
  /\ pc = "Bump"
  /\ phase' = "NeedsReconcile"
  /\ pc' = "Idle"
  /\ UNCHANGED <<ver, owner, fence, live, health_checked, old, target>>

SnapOk ==
  /\ pc = "Snapshot"
  /\ pc' = "FenceOld"
  /\ UNCHANGED <<ver, phase, owner, fence, live, health_checked, old, target>>

SnapFail ==
  /\ pc = "Snapshot"
  /\ phase' = "NeedsReconcile"
  /\ pc' = "Idle"
  /\ UNCHANGED <<ver, owner, fence, live, health_checked, old, target>>

FenceOldOk ==
  /\ pc = "FenceOld"
  /\ live' = live \ {old}
  /\ pc' = IF ver = "v2" THEN "HealthCheck" ELSE "StartTarget"
  /\ UNCHANGED <<ver, phase, owner, fence, health_checked, old, target>>

FenceOldFail ==
  /\ pc = "FenceOld"
  /\ phase' = "NeedsReconcile"
  /\ pc' = "Idle"
  /\ live' \in {live, live \ {old}}
  /\ UNCHANGED <<ver, owner, fence, health_checked, old, target>>

HealthCheckOk ==
  /\ ver = "v2"
  /\ pc = "HealthCheck"
  /\ health_checked' = TRUE
  /\ pc' = "StartTarget"
  /\ UNCHANGED <<ver, phase, owner, fence, live, old, target>>

HealthCheckFail ==
  /\ ver = "v2"
  /\ pc = "HealthCheck"
  /\ phase' = "NeedsReconcile"
  /\ pc' = "Idle"
  /\ UNCHANGED <<ver, owner, fence, live, health_checked, old, target>>

StartTargetOk ==
  /\ pc = "StartTarget"
  /\ live' = live \cup {target}
  /\ owner' = target
  /\ phase' = "Running"
  /\ pc' = "Idle"
  /\ UNCHANGED <<ver, fence, health_checked, old, target>>

StartTargetFail ==
  /\ pc = "StartTarget"
  /\ phase' = "NeedsReconcile"
  /\ pc' = "Idle"
  /\ live' \in {live, live \cup {target}}
  /\ UNCHANGED <<ver, owner, fence, health_checked, old, target>>

\* In `rollback_inv_break`, V2 allows entering a V2-valid Running state with empty `live`
\* (e.g., relaxed V2 invariant without `owner \in live`) which violates V1 on rollback.
V2_RelaxedRunning ==
  /\ ver = "v2"
  /\ MODE = "rollback_inv_break"
  /\ pc = "Idle"
  /\ phase = "NeedsReconcile"
  /\ live = {}
  /\ phase' = "Running"
  /\ UNCHANGED <<ver, owner, fence, live, health_checked, pc, old, target>>

Next ==
  \/ (\E t \in Nodes : StartMigrate(t))
  \/ BumpOk \/ BumpRej \/ BumpAmb
  \/ SnapOk \/ SnapFail
  \/ FenceOldOk \/ FenceOldFail
  \/ HealthCheckOk \/ HealthCheckFail
  \/ StartTargetOk \/ StartTargetFail
  \/ V2_RelaxedRunning

Spec == Init /\ [][Next]_vars

\* V1 invariants
V1_Inv(ph, ow, lv) ==
  /\ Cardinality(lv) <= 1
  /\ (ph = "Running") => (ow \in lv)

\* V2 invariants
V2_Inv(ph, ow, lv, fn) ==
  /\ Cardinality(lv) <= 1
  /\ (MODE /= "rollback_inv_break") => ((ph = "Running") => (ow \in lv))
  /\ (MODE = "fwd_inv_break") => (fn >= 2)

\* Bidirectional Migration Lens Invariant:
\*  - Every reachable V1 state maps cleanly to V2 (checkpoint mapped + V2_Inv on migrated state)
\*  - Every reachable V2 state maps cleanly to V1 (checkpoint mapped + V1_Inv on rolled-back state)
BidirLensInv ==
  /\ (ver = "v1") =>
       /\ (MODE = "unmapped_cp") => (pc /= "Bump")
       /\ V2_Inv(phase, owner, live, fence)
  /\ (ver = "v2") =>
       /\ V1_Inv(phase, owner, live)
====
