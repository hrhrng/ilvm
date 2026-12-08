---- MODULE hw_raft_3node_election ----
\* Independent hand-written TLA+ reference model for 3-node Raft Section 5.2 leader election
\* over an adversarial network (drop, duplicate, reorder, bipartition, crash-restart).
\*
\* `DURABLE_VOTE = TRUE`: at most 1 leader in term 1 even across crashes and partitions.
\* `DURABLE_VOTE = FALSE`: volatile `voted_in_term` wiped on crash -> double-vote split-brain!

EXTENDS Naturals, FiniteSets

CONSTANTS DURABLE_VOTE

VARIABLES role, term, voted_in_term, crashed, part, msgs

vars == <<role, term, voted_in_term, crashed, part, msgs>>
Nodes == {1, 2, 3}

Init ==
  /\ role = [n \in Nodes |-> "Follower"]
  /\ term = [n \in Nodes |-> 0]
  /\ voted_in_term = [n \in Nodes |-> 0]
  /\ crashed = [n \in Nodes |-> FALSE]
  /\ part = [n \in Nodes |-> FALSE]
  /\ msgs = {}

StartElection(n) ==
  /\ ~crashed[n]
  /\ role[n] = "Follower"
  /\ term[n] = 0
  /\ term' = [term EXCEPT ![n] = 1]
  /\ voted_in_term' = [voted_in_term EXCEPT ![n] = 1]
  /\ role' = [role EXCEPT ![n] = "Candidate"]
  /\ msgs' = msgs \cup {[type |-> "Req", from |-> n, to |-> m, t |-> 1] : m \in Nodes \ {n}}
  /\ UNCHANGED <<crashed, part>>

RecvVoteReq(m) ==
  /\ m \in msgs /\ m.type = "Req"
  /\ ~crashed[m.to]
  /\ part[m.from] = part[m.to]
  /\ m.t > voted_in_term[m.to]
  /\ term' = [term EXCEPT ![m.to] = m.t]
  /\ voted_in_term' = [voted_in_term EXCEPT ![m.to] = m.t]
  /\ role' = [role EXCEPT ![m.to] = "Follower"]
  /\ msgs' = msgs \cup {[type |-> "Grant", from |-> m.to, to |-> m.from, t |-> m.t]}
  /\ UNCHANGED <<crashed, part>>

RecvVoteGrant(m) ==
  /\ m \in msgs /\ m.type = "Grant"
  /\ ~crashed[m.to]
  /\ part[m.from] = part[m.to]
  /\ role[m.to] = "Candidate"
  /\ term[m.to] = m.t
  /\ role' = [role EXCEPT ![m.to] = "Leader"]
  /\ UNCHANGED <<term, voted_in_term, crashed, part, msgs>>

Crash(n) ==
  /\ ~crashed[n]
  /\ crashed' = [crashed EXCEPT ![n] = TRUE]
  /\ UNCHANGED <<role, term, voted_in_term, part, msgs>>

Restart(n) ==
  /\ crashed[n]
  /\ crashed' = [crashed EXCEPT ![n] = FALSE]
  /\ role' = [role EXCEPT ![n] = "Follower"]
  /\ voted_in_term' = IF DURABLE_VOTE THEN voted_in_term ELSE [voted_in_term EXCEPT ![n] = 0]
  /\ UNCHANGED <<term, part, msgs>>

TogglePartition(n) ==
  /\ part' = [part EXCEPT ![n] = ~part[n]]
  /\ UNCHANGED <<role, term, voted_in_term, crashed, msgs>>

Next ==
  \/ (\E n \in Nodes : StartElection(n) \/ Crash(n) \/ Restart(n) \/ TogglePartition(n))
  \/ (\E m \in msgs : RecvVoteReq(m) \/ RecvVoteGrant(m))

Spec == Init /\ [][Next]_vars

INV_ONE_LEADER_T1 ==
  Cardinality({n \in Nodes : ~crashed[n] /\ role[n] = "Leader" /\ term[n] = 1}) <= 1
INV_LEADER_HAS_TERM ==
  \A n \in Nodes : (~crashed[n] /\ role[n] = "Leader") => (term[n] >= 1 /\ voted_in_term[n] = term[n])
====
