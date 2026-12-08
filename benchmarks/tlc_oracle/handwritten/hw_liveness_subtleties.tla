---- MODULE hw_liveness_subtleties ----
\* Independent hand-written TLA+ anchor verifying the 2 subtle liveness properties
\* where `ilvm-core/src/liveness.rs` was audited against Lamport's `<A>_vars` semantics:
\*   1. ADVERSARIAL_STALL (`MODE = "stall"`): only an adversarial `@clock` transition escapes `!Q`.
\*      Must FAIL under both WF and SF (adversary is never required to fire).
\*   2. STUTTERING_SELF_LOOP (`MODE = "stutter"`): `Finish` is a no-op when `~ready` and completes
\*      when `ready`. Under WF -> FAIL; under SF -> PASS because `<Finish>_vars` is FALSE when `~ready`.

EXTENDS Naturals

CONSTANTS MODE

VARIABLES ready, done

vars == <<ready, done>>

Init ==
  /\ ready = FALSE
  /\ done = FALSE

\* Adversarial clock transition (NOT in WF/SF!)
AdversarialEscape ==
  /\ MODE = "stall"
  /\ ~done
  /\ done' = TRUE
  /\ UNCHANGED <<ready>>

Toggle ==
  /\ MODE = "stutter"
  /\ ~done
  /\ ready' = ~ready
  /\ UNCHANGED <<done>>

Finish ==
  /\ MODE = "stutter"
  /\ ~done
  /\ IF ready THEN done' = TRUE /\ UNCHANGED <<ready>>
     ELSE UNCHANGED <<ready, done>>

Next == AdversarialEscape \/ Toggle \/ Finish

SpecWF == Init /\ [][Next]_vars /\ WF_vars(Toggle) /\ WF_vars(Finish)
SpecSF == Init /\ [][Next]_vars /\ SF_vars(Toggle) /\ SF_vars(Finish)

LIVE_DONE == <>(done = TRUE)
====
