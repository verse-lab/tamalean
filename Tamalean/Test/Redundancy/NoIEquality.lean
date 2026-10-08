import Tamalean.Examples.Minimal.MinimalPSK
import Tamalean.Core.NonRedundant.TraceSurgery
import Tamalean.Core.Proof.Checker.RedundancyPatternsSound
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Core

/-!
# A redundancy criterion end to end: no equality checks

The template for a criterion a model's author adds, a custom theory's say.  The attacker's
equality check `iequality` (`[KU x, KD x] --> []`) matters only for observational equivalence:
Tamarin adds it in diff mode alone.  So a trace-mode proof search may ignore traces that use it:
`noIEquality` is the criterion "no step fires `iequality`", and its redundancy elimination drops
those steps.

What its author proves is about traces only, from `TraceSurgery`:
* the step concludes nothing, so dropping it keeps a run a run
  (`GRuleRegistry.DetailedTraces.filter`);
* it logs nothing, so dropping it keeps `kuFreeLabels` (`GDetailedTrace.kuFreeLabels_filter`), and
  with them fresh-name uniqueness (`GRuleRegistry.ValidTrace.of_kuFreeLabels`);
* the elimination is a filter, so it establishes the criterion (`StepLocal.filter`) and keeps
  every earlier criterion that survives dropping steps;
* a context that names an equality check (`ruleAt iequality j`) is a forbidden pattern
  (`ForbiddenPattern.ofStep`), which the checker over non-redundant traces closes.

No formula appears: the bridge to the traces the criterion keeps is proved once, for every
criteria (`RedundancyCriteria.holds_iff`).

What is checked here, on MinimalPSK:
* the elimination on a concrete trace with an equality check, by `decide`: the check is gone, the
  other steps are unchanged and still replay, the labels are the same, and the result meets the
  criterion while the input does not;
* the model declaring the criterion on top of its built-in criteria (pairing, fresh names, the
  merges and deconstruction before construction), the composition obligation discharged because
  the built-in criteria survive dropping steps, and a bridgeable lemma refuted over the traces
  without coerced pairs, deconstructed messages without fresh names, repeated derivations,
  deconstruction after construction and equality checks, through the bridge for all criteria;
* a witness with an equality check turned into a non-redundant one by the elimination
  (`RedundancyCriteria.eliminate_witness`), the step a completeness argument over non-redundant
  traces takes to reach every trace;
* the criterion's pattern closing a leaf that the checker over every trace cannot close.
-/

namespace Tamalean.Test.Redundancy.NoIEquality

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Examples.Minimal.MinimalPSK

section Criterion

variable {Sig : GProtocolSignature}

/-- The step fires the attacker's equality check. -/
def FiresIEquality (st : GStep Sig) : Prop := st.lawfulRule = AttackerRules.iequality Sig

/-- An equality check concludes nothing. -/
theorem not_mem_conclusion {st : GStep Sig} (h : FiresIEquality st) (f : GFact Sig) :
    f ∉ st.conclusion := by
  simp [FiresIEquality] at h
  simp [GStep.conclusion, h, AttackerRules.iequality]

/-- An equality check logs nothing. -/
theorem not_mem_label {st : GStep Sig} (h : FiresIEquality st) (a : GAction Sig) :
    a ∉ st.label := by
  simp [FiresIEquality] at h
  simp [GStep.label, h, AttackerRules.iequality]

/-- **The criterion "no equality checks"**, on top of earlier criteria `Pre` that survive dropping
steps. -/
def noIEquality (registry : GRuleRegistry Sig) (Pre : GDetailedTrace Sig → Prop)
    (hPre : ∀ dt dt', List.Sublist dt' dt → Pre dt → Pre dt') : RedundancyStep registry Pre where
  criterion := StepLocal fun st => ¬ FiresIEquality st
  eliminate := List.filter fun st => st.lawfulRule != AttackerRules.iequality Sig
  labels dt _ _ := GDetailedTrace.kuFreeLabels_filter fun st _ hk a ha =>
    absurd ha (not_mem_label (by simpa [FiresIEquality] using hk) a)
  valid dt hv _ := hv.of_kuFreeLabels
    (hv.1.filter fun st _ hk f => not_mem_conclusion (by simpa [FiresIEquality] using hk) f)
    (GDetailedTrace.kuFreeLabels_filter fun st _ hk a ha =>
      absurd ha (not_mem_label (by simpa [FiresIEquality] using hk) a))
  establishes dt _ _ st hst := by
    simpa [FiresIEquality] using StepLocal.filter _ dt st hst
  preserves dt _ hpre := hPre _ _ List.filter_sublist hpre
  patterns := [ForbiddenPattern.ofStep "iequality" (fun r _ _ => r == AttackerRules.iequality Sig)
    fun hn st hst _ _ _ _ hbad hm => hn.2 st hst (hm.1.trans (by simpa using hbad))]

end Criterion

/-- MinimalPSK's criteria with the template: the built-in ones the model declares (pairing, fresh
names, the merges and deconstruction before construction), then no equality checks, on top of
them.  The built-in criteria survive dropping steps (`Builtin.nonRedundant_sublist`). -/
def criteria : RedundancyCriteria registry :=
  (HasRedundancyCriteria.criteria (registry := registry)).extend
    (noIEquality registry _ fun _ _ hs h => Builtin.nonRedundant_sublist hs h)

/-- The traces they keep: those the built-in criteria keep, without an equality check. -/
example (dt : GDetailedTrace protocolSig) :
    criteria.NonRedundant dt ↔ (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt
      ∧ StepLocal (fun st => ¬ FiresIEquality st) dt := Iff.rfl

/-! ## The elimination on a concrete trace -/

private abbrev S := protocolSig

private def A : Term := .const "A"
private def B : Term := .const "B"
private def psk : Term := .fresh 0

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals (ts : List Term) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- A key registered and revealed; the attacker receives it, coerces it, checks it against itself
and sends it. -/
private def withCheck : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.fr S, vals [psk]),
   (registerPsk, vals [psk, A, B]),
   (revealPsk, vals [A, B, psk]),
   (AttackerRules.irecv S, vals [psk]),
   (AttackerRules.coerce S, vals [psk]),
   (AttackerRules.iequality S, vals [psk]),
   (AttackerRules.isend S, vals [psk])]

/-- The same run without the check. -/
private def withoutCheck : List (GLawfulProtocolRule S × S.TermValuation) :=
  withCheck.filter fun r => r.1 != AttackerRules.iequality S

private def dt : GDetailedTrace S := registry.traceOf withCheck

/-- The run is a run of MinimalPSK… -/
example : (registry.replay withCheck).isSome = true := by decide

/-- …and it is not non-redundant: it checks an equality. -/
example : ¬ StepLocal (fun st => ¬ FiresIEquality st) dt := by
  unfold StepLocal FiresIEquality; decide

/-- **The elimination drops the check**, and keeps the other steps in order… -/
example : (criteria.eliminate dt).map (·.lawfulRule) =
    (registry.traceOf withoutCheck).map (·.lawfulRule) := by decide

example : (criteria.eliminate dt).length = 6 := by decide

/-- …which still replay… -/
example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by decide

/-- …with the same labels once `KU` actions and silent steps are dropped… -/
example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide

/-- …and meet the criterion. -/
example : StepLocal (fun st => ¬ FiresIEquality st) (criteria.eliminate dt) := by
  unfold StepLocal FiresIEquality; decide

/-- The same, from the elimination's specification. -/
example : criteria.NonRedundant (criteria.eliminate dt) :=
  (criteria.eliminate_spec dt ⟨GRuleRegistry.replay_traces (by decide),
    GDetailedTrace.freshUnique_of_occ (by decide)⟩).2.1

/-! ## The model declares the criterion -/

section Declared

local instance (priority := high) declared : HasRedundancyCriteria registry := ⟨criteria⟩

set_option maxRecDepth 8000 in
/-- **A bridgeable lemma, refuted over the traces without equality checks**: the tactics cross the
bridge for these criteria, whose elimination changes traces. -/
theorem running_implies_fresh :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  refute_enter
  have _hn : criteria.NonRedundant _ := hnonredundant
  certify_leaf

set_option maxRecDepth 8000 in
/-- The same by `certify`, which crosses the same bridge and has its plan checked over the same
traces. -/
theorem running_implies_fresh_certify :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  certify

set_option maxRecDepth 8000 in
/-- A hand-written statement over the traces without equality checks… -/
theorem running_implies_fresh_nonRedundant :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  refute_enter
  certify_leaf

/-- …carried over every trace by the bridge, in term mode. -/
example : (tamarinFormula All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j : TraceFormula S).Holds
    registry :=
  (criteria.holds_iff (by decide)).mpr running_implies_fresh_nonRedundant

end Declared

/-! ## A witness becomes a non-redundant witness -/

/-- `∃ A #i. Reveal(A) @ #i`, as an exists-trace lemma states it. -/
private def someReveal : TraceFormula S :=
  .exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Reveal [.metaVar ⟨0⟩]) ⟨0⟩))

example : someReveal.bridgeableB = true := by decide

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

private theorem dt_reveals :
    someReveal.evalT registry.theory dt (TraceFormula.dummyTV S) TraceFormula.dummyIV :=
  ⟨A, trivial, 2, by simp only [TraceFormula.evalT, GDetailedTrace.actionAtIdx]; decide⟩

/-- **The witness, run through the elimination**, is a non-redundant witness. -/
example : someReveal.SatNonRedundant registry criteria :=
  let ⟨hv, hn, hφ⟩ := criteria.eliminate_witness (by decide) dt_valid dt_reveals
  ⟨_, hv, hn, hφ⟩

/-- The same through the bridge for witnesses. -/
example : someReveal.SatNonRedundant registry criteria :=
  (criteria.sat_iff (by decide)).mp ⟨dt, dt_valid.1, dt_valid.2, dt_reveals⟩

/-! ## The criterion's pattern closes a leaf -/

/-- A leaf whose context names an equality check. -/
private def checkCtx : Ctx S := [.ruleAt (AttackerRules.iequality S) ⟨0⟩]

/-- The search over every trace cannot close it… -/
example : checkPlan registry [] checkCtx (.close .contra) = false := by decide

/-- …the search over the traces without equality checks can, by the criterion's pattern. -/
example : checkPlanR registry [] criteria.checkerData checkCtx (.close .contra) = true := by
  decide

example : criteria.patterns.map (·.name) = ["illegalCoerce", "kdFresh", "iequality"] := rfl

/-- The plan checker closes it by that pattern, the reflected closer the leaf's hint names. -/
example : checkLeafPlan registry [] criteria.checkerData checkCtx (.leaf (.closer (.pattern 2))) =
    some [] := by
  decide

/-- So no trace without equality checks realizes the context. -/
theorem checkCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt checkCtx :=
  checkLeafPlan_sound registry [] criteria (fun _ h => nomatch h) hv hn
    (.leaf (.closer (.pattern 2))) checkCtx [] (by decide) (by simp)

/-! ## Which proofs go through the bridge -/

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
  let consts ← proofConstants ``running_implies_fresh
  for c in [``Tamalean.Core.ModuloTheory.holds_iff_holdsNonRedundant, ``criteria,
      ``checkLeafPlan_sound] do
    unless consts.contains c do throwError "the proof of running_implies_fresh does not mention {c}"
  let consts ← proofConstants ``running_implies_fresh_certify
  for c in [``Tamalean.Core.ModuloTheory.holds_iff_holdsNonRedundant, ``declared,
      ``checkLeafPlan_sound] do
    unless consts.contains c do
      throwError "the proof of running_implies_fresh_certify does not mention {c}"

-- Lean's axioms only.
run_meta do
  for thm in [``running_implies_fresh, ``running_implies_fresh_certify,
      ``running_implies_fresh_nonRedundant, ``dt_valid, ``dt_reveals, ``checkCtx_not_realized] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms running_implies_fresh

end Tamalean.Test.Redundancy.NoIEquality
