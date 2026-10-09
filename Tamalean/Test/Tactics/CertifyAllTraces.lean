import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# `certify_all_traces`: a lemma proved over every trace

`certify` searches and checks over the traces the model's redundancy criteria keep, and takes a
lemma over every trace there through the bridge.  `certify_all_traces` proves a lemma over every
trace without the bridge and without the criteria: its search runs with no criteria, and the
kernel checks its plan, with an explicit leaf for every case, with the data of no criteria
(`checkLeafPlan_sound_all`); its leaves are closed in Lean's context.  It is there for a lemma the bridge
does not apply to, such as one that mentions `KU`.  Such a lemma is stated explicitly against the
registry's attacker (`ModuloTheory.Holds registry (tamarinFormula …)`): the bridge from the full
attacker, against which `tamarinProperty` states a lemma, does not take `KU` either.  What is
checked here, on MinimalPSK:

* a lemma that mentions `KU`, proved over every trace of the registry's attacker, modulo the
  equations and over normalized traces, and what its proof goes through;
* a lemma against the full attacker, which the tactic takes to the registry's attacker through
  the bridge, and proves there over every trace;
* that the tactic only proves: an exists-trace lemma, the negation of a lemma and a statement
  over non-redundant traces are refused, with a pointer to `certify`.

Its report on a lemma that is probably false, which points back to `certify`, is in
`Tamalean/Test/Redundancy/Merges.lean`.
-/

namespace Tamalean.Test.Tactics.CertifyAllTraces

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK

private abbrev S := protocolSig

/-! ## A lemma that mentions `KU` -/

set_option maxRecDepth 8000 in
/-- A first-message payload the attacker knows as a pair: he built it from the nonce, or took it
out of an initiator's first message.  Over every trace of the registry's attacker, modulo the
equations. -/
theorem first_payload_pair :
    ModuloTheory.Holds registry (tamarinFormula
      All x #i. KU(⟨"1", x⟩) @ #i
        ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j)) := by
  certify_all_traces

set_option maxRecDepth 8000 in
/-- The same over every normalized trace (`TraceFormula.Holds`). -/
theorem first_payload_pair_normalized :
    (tamarinFormula
      All x #i. KU(⟨"1", x⟩) @ #i
        ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) :
      TraceFormula S).Holds registry := by
  certify_all_traces

set_option maxRecDepth 8000 in
/-- A lemma the bridge to non-redundant traces applies to is proved over every trace all the
same, without it.  It is stated against the full attacker, as `tamarinProperty` states a lemma:
the tactic takes it to the registry's attacker through the bridge from the full one. -/
theorem running_implies_fresh :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  certify_all_traces

/-! ### What the proofs go through

The plan checker over every trace, and neither the bridge to non-redundant traces nor the
criteria; for the lemma against the full attacker, the bridge from it. -/

open Lean Meta in
/-- The constants the proof of `thm` mentions, through the auxiliary declarations it made. -/
private partial def proofConstants (thm : Name) : MetaM NameSet := do
  let rec go (n : Name) (acc : NameSet) : MetaM NameSet := do
    let some info := (← getEnv).find? n | return acc
    let some v := info.value? (allowOpaque := true) | return acc
    let mut acc := acc
    for c in v.getUsedConstants do
      unless acc.contains c do
        acc := acc.insert c
        if thm.isPrefixOf c then acc ← go c acc
    return acc
  go thm {}

run_meta do
  for thm in [``first_payload_pair, ``first_payload_pair_normalized, ``running_implies_fresh] do
    let consts ← proofConstants thm
    unless consts.contains ``checkLeafPlan_sound_all do
      throwError "the proof of {thm} does not mention checkLeafPlan_sound_all"
    for c in [``RedundancyCriteria.NonRedundant, ``checkLeafPlan_sound,
        ``ModuloTheory.holds_iff_holdsNonRedundant, ``RedundancyCriteria.holds_iff] do
      if consts.contains c then throwError "the proof of {thm} mentions {c}"
  unless (← proofConstants ``running_implies_fresh).contains
      ``ModuloTheory.holds_withDestructorConstructions_iff do
    throwError "the lemma against the full attacker is not taken through the bridge from it"

/--
info: 'Tamalean.Test.Tactics.CertifyAllTraces.first_payload_pair' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms first_payload_pair

/--
info: 'Tamalean.Test.Tactics.CertifyAllTraces.first_payload_pair_normalized' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_payload_pair_normalized

/-! ## It only proves

A goal that a trace proves, and a statement over non-redundant traces, are `certify`'s. -/

/--
error: certify_all_traces: this tactic proves an all-traces lemma over every trace
(`ModuloTheory.Holds registry φ`, `TraceFormula.Holds registry φ`) and nothing else, and this goal
is an exists-trace lemma, which a trace proves: use `certify`
-/
#guard_msgs in
example : ModuloTheory.Sat registry
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩))) := by
  certify_all_traces

/--
error: certify_all_traces: this tactic proves an all-traces lemma over every trace
(`ModuloTheory.Holds registry φ`, `TraceFormula.Holds registry φ`) and nothing else, and this goal
is the negation of a lemma, which a trace proves: use `certify`
-/
#guard_msgs in
-- A lemma on `KU`: stated explicitly against the registry's attacker.  An attack on it there is
-- one against the full attacker too, by the inclusion (`Tamalean/Test/FullAttacker/Frontend.lean`).
example : ¬ (ModuloTheory.Holds registry
    (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j)) := by
  certify_all_traces

/--
error: certify_all_traces: this tactic proves an all-traces lemma over every trace
(`ModuloTheory.Holds registry φ`, `TraceFormula.Holds registry φ`) and nothing else, and this goal
is stated over non-redundant traces: use `certify`
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  certify_all_traces

/--
error: certify_all_traces: this tactic proves an all-traces lemma over every trace
(`ModuloTheory.Holds registry φ`, `TraceFormula.Holds registry φ`) and nothing else, and this goal
is stated over non-redundant traces: use `certify`
-/
#guard_msgs in
example : ModuloTheory.SatNonRedundant registry
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩))) := by
  certify_all_traces

end Tamalean.Test.Tactics.CertifyAllTraces
