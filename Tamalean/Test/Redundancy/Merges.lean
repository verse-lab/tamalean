import Tamalean.Test.Redundancy.Pairing
import Tamalean.Test.Frontend.GroundEquations

/-!
# The merges end to end

Every generated model declares, after pairing and fresh names, the merges among its built-in
redundancy criteria (`Builtin.criteria`): Tamarin's normal-form conditions N5↑ and N5↓, no step
derives a `KU` or a `KD` fact that an earlier step concluded.  A second derivation of known
knowledge adds nothing, since knowledge is persistent; their redundancy elimination drops it.
Every model also registers the checker's evidence for them, so that the checker over its
non-redundant traces merges two slots that log one `KU` (`Reduction.kuUnique`) or conclude one
`KD` (`Reduction.kdUnique`), and the search does so as soon as both are there, as Tamarin's
simplifier does (`enforceNodeUniqueness`).

What is checked here:

* the model's criteria and evidence, and those of a Diffie-Hellman model and of a model with a
  ground equation, which have the merges too;
* the elimination on a concrete trace, by `decide`: an attacker who coerces a revealed key twice
  and decrypts one ciphertext twice has the second coercion and the second decryption dropped;
  the result replays, has the same labels once `KU` actions and silent steps are dropped, and
  meets both merges, where the input meets neither;
* the branches of the two merges, by `rfl`: the checker over non-redundant traces adds the
  equality of the slots, the checker over every trace rejects both, and so do criteria without
  the evidence;
* `KU(x) @ #i & KU(x) @ #j ⇒ #i = #j`, Tamarin's N5↑ read as a lemma, proved by `certify` as an
  explicit statement over non-redundant traces, in one merge; over every trace it is false (the
  attacker may build a term twice), and `certify` fails there, saying how to state Tamarin's
  reading, and so does `certify_all_traces`, whose report points back to `certify`;
* the proofs' axioms.
-/

namespace Tamalean.Test.Redundancy.Merges

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Test.Reuse.Lemmas

private abbrev S := protocolSig

/-! ## The model's criteria -/

/-- MinimalPSK's criteria, as the frontend declares them. -/
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The traces they keep: no coerced pair, no step concluding `KD` of a term without a fresh name
(`FreshNames`), no step deriving a `KU` or a `KD` fact an earlier step concluded, and
deconstruction before construction (`DeconstructionFirst`). -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔ pairingCriterion registry [registryPairingHead] dt ∧
      freshNamesCriterion dt ∧ MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead]) dt :=
  Builtin.nonRedundant_iff_order

/-- The model's rules derive the knowledge they conclude alone, so on its traces the merges say
what Tamarin's N5↑ and N5↓ say: no two steps conclude one `KU` fact, nor one `KD` fact. -/
example : registry.kuDerivesB = true := by decide +kernel
example : registry.kdDerivesB = true := by decide +kernel

example {dt : GDetailedTrace S} (htr : registry.DetailedTraces dt) :
    MergedBy GFact.isKU dt ↔ ∀ (i j : Nat) (hi : i < dt.length) (hj : j < dt.length)
      (u : Term), GFact.KU u ∈ (dt[i]'hi).conclusion → GFact.KU u ∈ (dt[j]'hj).conclusion →
        i = j :=
  kuMerged_iff (by decide +kernel) htr

/-- The checker's evidence the model registers enables both merges, besides eager splitting. -/
example : ReductionEvidence.kuUnique (R := criteria) = true := by decide
example : ReductionEvidence.kdUnique (R := criteria) = true := by decide

/-- The registry's rules derive the `KU` they log alone: the evidence's requirement, with
`kdDerivesB`. -/
example : registry.kuLogDerivesB = true := by decide +kernel

/-- A Diffie-Hellman model has the merges too, and their evidence: no normalizer decides a fact's
identity.  So does one with a ground equation over Diffie-Hellman, which also splits eagerly
(`NormalConstruction`). -/
example : ReductionEvidence.kuUnique (R := HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.Builtins.FbDHG.registry)) = true := by decide
example : ReductionEvidence.kdUnique (R := HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.Builtins.FbDHG.registry)) = true := by decide
example : ReductionEvidence.kuUnique (R := HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.GroundEquations.GrDH.registry)) = true := by decide
example : ReductionEvidence.transparent (R := HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.GroundEquations.GrDH.registry)) = [(.pair, 2)] := by decide

/-- So does a model with a ground equation, `verify(sign(m, k), pk(k)) = true`. -/
example : ReductionEvidence.kuUnique (R := HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.GroundEquations.GrPair.registry)) = true := by decide

/-! ## The elimination on a concrete trace -/

private def A : Term := .const "A"
private def B : Term := .const "B"
private def psk : Term := .fresh 0
private def sid : Term := .fresh 1
private def n : Term := .fresh 2
private def one : Term := .const "1"

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals (ts : List Term) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- An initiator sends `senc(<'1', ~n>, ~psk)`; the key is revealed; the attacker receives it and
coerces it, receives the message and decrypts it, decrypts it again, coerces the key again, and
sends it. -/
private def repeated : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.fr S, vals [psk]),
   (registerPsk, vals [psk, A, B]),
   (AttackerRules.fr S, vals [sid]),
   (initA, vals [sid, A, B, psk]),
   (AttackerRules.fr S, vals [n]),
   (i1Send, vals [A, sid, B, psk, n]),
   (revealPsk, vals [A, B, psk]),
   (AttackerRules.irecv S, vals [psk]),
   (AttackerRules.coerce S, vals [psk]),
   (AttackerRules.irecv S, vals [sencT (pairT one n) psk]),
   (AttackerRules.kdApply S sdecAxiom, vals [pairT one n, psk]),
   (AttackerRules.kdApply S sdecAxiom, vals [pairT one n, psk]),
   (AttackerRules.coerce S, vals [psk]),
   (AttackerRules.isend S, vals [psk])]

private def dt : GDetailedTrace S := registry.traceOf repeated

/-- The run is a run of MinimalPSK… -/
example : (registry.replay repeated).isSome = true := by decide

/-- …that derives `KU(~psk)` twice and `KD(<'1', ~n>)` twice, so it meets neither merge. -/
example : ¬ MergedBy GFact.isKU dt := by decide
example : ¬ MergedBy GFact.isKD dt := by decide

/-- **The elimination drops the second coercion and the second decryption**, and keeps every other
step in order… -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "registerPsk", "fr", "initA", "fr", "i1Send", "revealPsk", "irecv", "coerce",
      "irecv", "kd_sdec", "isend"] := by
  decide

/-- …which still replay… -/
example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by decide

/-- …with the same labels once `KU` actions and silent steps are dropped (the `K` of the sent
key among them)… -/
example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide

/-- …and meet both merges. -/
example : MergedBy GFact.isKU (criteria.eliminate dt) := by decide
example : MergedBy GFact.isKD (criteria.eliminate dt) := by decide

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

/-- The same from the elimination's specification: a valid, non-redundant trace. -/
theorem eliminate_dt : registry.ValidTrace (criteria.eliminate dt) ∧
    criteria.NonRedundant (criteria.eliminate dt) :=
  let ⟨hv, hn, _⟩ := criteria.eliminate_spec dt dt_valid
  ⟨hv, hn⟩

/-! ## The branches of the merges -/

private def x : S.GTermPattern := .metaVar ⟨0⟩

/-- `KU(?0)` logged at `#0` and at `#1`. -/
private def kuCtx : Ctx S := [Constraint.observed (.KU x) ⟨0⟩, Constraint.observed (.KU x) ⟨1⟩]

/-- **Over non-redundant traces the two loggings are one step**: one branch, which adds
`#0 = #1`. -/
example : checkReductionR registry [] criteria.checkerData kuCtx (.kuUnique x ⟨0⟩ ⟨1⟩) =
    some [Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: kuCtx] := rfl

/-- The checker over every trace rejects the merge… -/
example : checkReduction registry [] kuCtx (.kuUnique x ⟨0⟩ ⟨1⟩) = none := rfl

/-- …and so does the checker over the traces of criteria without the evidence… -/
example : checkReductionR registry [] (RedundancyCriteria.none (registry := registry)).checkerData
    kuCtx (.kuUnique x ⟨0⟩ ⟨1⟩) = none := rfl

/-- …and a merge of a slot with itself, or with a slot the context does not log `KU(?0)` at. -/
example : checkReductionR registry [] criteria.checkerData kuCtx (.kuUnique x ⟨0⟩ ⟨0⟩) = none :=
  rfl
example : checkReductionR registry [] criteria.checkerData kuCtx (.kuUnique x ⟨0⟩ ⟨2⟩) = none :=
  rfl

/-- Two steps at `#0` and at `#1` that both conclude `KD(?0)`. -/
private def kdCtx : Ctx S := [.conclusionAt (.KD x) ⟨0⟩, .conclusionAt (.KD x) ⟨1⟩]

/-- **Over non-redundant traces they are one step**… -/
example : checkReductionR registry [] criteria.checkerData kdCtx (.kdUnique x ⟨0⟩ ⟨1⟩) =
    some [Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: kdCtx] := rfl

/-- …and the checker over every trace rejects the merge. -/
example : checkReduction registry [] kdCtx (.kdUnique x ⟨0⟩ ⟨1⟩) = none := rfl

/-- Both merges need non-redundant traces. -/
example : (Plan.reduce (.kuUnique x ⟨0⟩ ⟨1⟩) [] : Plan S).needsNonRedundant = true := rfl
example : (Plan.reduce (.kdUnique x ⟨0⟩ ⟨1⟩) [] : Plan S).needsNonRedundant = true := rfl

/-- With `#0 ≠ #1` on top, the merge's branch is contradictory: two steps that log one `KU`
would be a second derivation.  The branch closes syntactically, so the merge's node has no
case left. -/
private def distinctCtx : Ctx S := Constraint.neIdx ⟨0⟩ ⟨1⟩ :: kuCtx

theorem distinctCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt distinctCtx :=
  checkPlanR_sound registry [] (fun _ h => nomatch h) criteria hv hn
    (.reduce (.kuUnique x ⟨0⟩ ⟨1⟩) []) distinctCtx (by decide)

/-- Over every trace no plan of this shape checks. -/
example : checkPlan registry [] distinctCtx (.reduce (.kuUnique x ⟨0⟩ ⟨1⟩) []) = false := by
  decide

/-! ## Tamarin's N5↑, read as a lemma -/

set_option maxRecDepth 8000 in
/-- **A `KU` is logged once, over non-redundant traces**: Tamarin's reading of the lemma, where the
attacker derives each `KU` fact once.  `certify` merges the two loggings, and the equality of
their slots contradicts the negated consequent: a plan of one step. -/
theorem ku_once :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j) := by
  certify

set_option maxRecDepth 8000 in
/-- The search's plan is the merge, alone. -/
example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j) := by
  refute_enter
  guard_plan_exactly "kuUnique"
  certify_leaf

/-!
Over every trace the lemma is false: the attacker may build a term twice, a public name with two
`pub` steps say.  `certify` fails there: with the merge out of reach, the two `KU` are trivial
goals, as in Tamarin, and nothing is left to do on the branch, a candidate attack.  The trace
`certify` builds from the leaf is no attack: it derives each message once, and the counterexample
is a repeated derivation, which the construction never makes.  The failure says so, and why the
bridge does not apply (the lemma mentions `KU`) and how to state Tamarin's reading.
-/

/--
error: certify: nothing left to do on this branch: no goal the search tracks is open or blocked, so the lemma is probably false (a candidate attack)
  trivial goals left, as in Tamarin: KU(?0) at #0, KU(?0) at #1
note: the search ran over all traces, because the bridge to non-redundant traces does not apply: the lemma mentions `KU`.  Tamarin reads such a lemma over its normal dependency graphs, where it may hold although it fails over all traces.  To prove that reading, state the theorem as `ModuloTheory.HoldsNonRedundant registry (tamarinFormula …)`; or restate the lemma without `KU`, e.g. with `K`, the action logged when the attacker sends a message.
attack extraction: the trace built from this leaf is no attack: the trace does not satisfy the formula: no value of ?0 satisfies (∃?0. (∃#0. (∃#1. ((KU(?0) @ #0 ∧ KU(?0) @ #1) ∧ #0 ≠ #1)))) (its candidates: [~0])
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #0  KU(?0)
■ #1  KU(?0)
constraints: #0 ≠ #1
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
set_option maxRecDepth 8000 in
example : tamarinProperty All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j := by
  certify

/-!
`certify_all_traces`, which proves a lemma over every trace, fails there too, at the same leaf.
It builds no trace, and says so: its report points back to `certify`, on the negated goal or on
the lemma stated over non-redundant traces (`ku_once` above, where it holds).
-/

/--
error: certify_all_traces: nothing left to do on this branch: no goal the search tracks is open or
blocked, so the lemma is probably false (a candidate attack)
  trivial goals left, as in Tamarin: KU(?0) at #0, KU(?0) at #1
note: `certify_all_traces` only proves, and builds no trace.  `certify` builds one, from a search
over non-redundant traces, and has the kernel check it: run it on the negated goal (`¬
ModuloTheory.Holds registry φ`), or on the lemma stated over non-redundant traces
(`ModuloTheory.HoldsNonRedundant registry φ`), where it may hold although it fails over every trace.
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #0  KU(?0)
■ #1  KU(?0)
constraints: #0 ≠ #1
(there are no step tactics over every trace: to continue by hand, state the lemma over non-redundant
traces and enter it with `refute_enter`.)
-/
#guard_msgs in
set_option maxRecDepth 8000 in
example : tamarinProperty All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j := by
  certify_all_traces

/-- The counterexample over every trace: `pub` twice. -/
private def twice : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.pub S, vals [A]), (AttackerRules.pub S, vals [A])]

example : (registry.replay twice).isSome = true := by decide

/-- It derives `KU('A')` twice, which the merges drop to once. -/
example : (registry.traceOf twice).map (·.label) = [{GAction.KU A}, {GAction.KU A}] := by decide
example : (criteria.eliminate (registry.traceOf twice)).length = 1 := by decide

/-! ## Axioms -/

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
  let consts ← proofConstants ``ku_once
  for c in [``checkPlanR_sound, ``Reduction.kuUnique] do
    unless consts.contains c do throwError "the proof of ku_once does not mention {c}"

-- Lean's axioms only.
run_meta do
  for thm in [``ku_once, ``eliminate_dt, ``dt_valid, ``distinctCtx_not_realized,
      ``Tamalean.Core.mergeEliminate_valid, ``Tamalean.Core.mergeEliminate_traces,
      ``Tamalean.Core.mergeEliminate_mergedBy, ``Tamalean.Core.kuFreeLabels_mergeEliminate,
      ``Tamalean.Core.mergeEliminate_sublist, ``Tamalean.Core.MergedBy.conclusionOnly,
      ``Tamalean.Core.MergedBy.eq_of_derives, ``Tamalean.Core.GStep.derives_of_kuLogged,
      ``Tamalean.Core.GStep.derives_of_kdConcluded, ``Tamalean.Core.kuLogged_unique,
      ``Tamalean.Core.kdConcluded_unique, ``Tamalean.Core.mergedBy_iff_unique,
      ``Tamalean.Core.kuMerged_iff, ``Tamalean.Core.kdMerged_iff,
      ``Tamalean.Core.GStep.derives_of_concluded, ``Tamalean.Core.Builtin.kuUnique,
      ``Tamalean.Core.Builtin.kdUnique, ``Tamalean.Core.Builtin.nonRedundant_iff,
      ``Tamalean.Core.Builtin.nonRedundant_sublist,
      ``Tamalean.Core.Refutation.Checker.Constraint.eqIdx_holds,
      ``Tamalean.Core.Refutation.Checker.checkKuUniqueReduction_sound,
      ``Tamalean.Core.Refutation.Checker.checkKdUniqueReduction_sound,
      ``Tamalean.Core.Refutation.Checker.checkReductionR_sound,
      ``Tamalean.Core.Refutation.Checker.checkPlanR_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms ku_once
#print axioms Tamalean.Core.mergeEliminate_valid
#print axioms Tamalean.Core.mergeEliminate_mergedBy
#print axioms Tamalean.Core.kuLogged_unique
#print axioms Tamalean.Core.kdConcluded_unique
#print axioms Tamalean.Core.Refutation.Checker.checkKuUniqueReduction_sound
#print axioms Tamalean.Core.Refutation.Checker.checkKdUniqueReduction_sound

end Tamalean.Test.Redundancy.Merges
