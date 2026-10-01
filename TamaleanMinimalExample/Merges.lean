import TamaleanMinimalExample.Pairing
import TamaleanMinimalExample.FrontendGround

/-!
# The merges end to end

Every generated model declares, after pairing and fresh names, the merges among its built-in
redundancy criteria (`Builtin.criteria`): Tamarin's normal-form conditions N5↑ and N5↓, no step
derives a `KU` or a `KD` fact that an earlier step concluded.  A second derivation of known
knowledge adds nothing, since knowledge is persistent; their redundancy elimination drops it.
Every model also registers the checker's evidence for them, so that the checker over its
non-redundant traces merges two slots that log one `KU` (`Reduction.kuUnique`) or conclude one
`KD` (`Reduction.kdUnique`), as Tamarin's simplifier does (`enforceNodeUniqueness`).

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
* the proofs' axioms.
-/

namespace TamaleanMinimalExample.Merges

open TamaleanCore TamaleanCore.Refutation TamaleanCore.Refutation.Checker
open TamaleanMinimalExample.MinimalPSK TamaleanMinimalExample.LemmaReuse

private abbrev S := protocolSig

/-! ## The model's criteria -/

/-- MinimalPSK's criteria, as the frontend declares them. -/
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The traces they keep: no coerced pair, no step concluding `KD` of a term without a fresh name
(`FreshNames`), and no step deriving a `KU` or a `KD` fact an earlier step concluded. -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔ pairingCriterion registry [registryPairingHead] dt ∧
      freshNamesCriterion dt ∧ MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt :=
  Builtin.nonRedundant_iff_fresh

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
identity.  It has no eager splitting (`Pairing`). -/
example : ReductionEvidence.kuUnique
    (R := HasRedundancyCriteria.criteria (registry := Dh.registry)) = true := by decide
example : ReductionEvidence.kdUnique
    (R := HasRedundancyCriteria.criteria (registry := Dh.registry)) = true := by decide
example : ReductionEvidence.transparent
    (R := HasRedundancyCriteria.criteria (registry := Dh.registry)) = [] := by decide

/-- So does a model with a ground equation, `verify(sign(m, k), pk(k)) = true`. -/
example : ReductionEvidence.kuUnique (R := HasRedundancyCriteria.criteria
    (registry := FrontendGround.GrPair.registry)) = true := by decide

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

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``eliminate_dt, ``dt_valid, ``distinctCtx_not_realized,
      ``TamaleanCore.mergeEliminate_valid, ``TamaleanCore.mergeEliminate_traces,
      ``TamaleanCore.mergeEliminate_mergedBy, ``TamaleanCore.kuFreeLabels_mergeEliminate,
      ``TamaleanCore.mergeEliminate_sublist, ``TamaleanCore.MergedBy.conclusionOnly,
      ``TamaleanCore.MergedBy.eq_of_derives, ``TamaleanCore.GStep.derives_of_kuLogged,
      ``TamaleanCore.GStep.derives_of_kdConcluded, ``TamaleanCore.kuLogged_unique,
      ``TamaleanCore.kdConcluded_unique, ``TamaleanCore.mergedBy_iff_unique,
      ``TamaleanCore.kuMerged_iff, ``TamaleanCore.kdMerged_iff,
      ``TamaleanCore.GStep.derives_of_concluded, ``TamaleanCore.Builtin.kuUnique,
      ``TamaleanCore.Builtin.kdUnique, ``TamaleanCore.Builtin.nonRedundant_iff,
      ``TamaleanCore.Builtin.nonRedundant_sublist,
      ``TamaleanCore.Refutation.Checker.Constraint.eqIdx_holds,
      ``TamaleanCore.Refutation.Checker.checkKuUniqueReduction_sound,
      ``TamaleanCore.Refutation.Checker.checkKdUniqueReduction_sound,
      ``TamaleanCore.Refutation.Checker.checkReductionR_sound,
      ``TamaleanCore.Refutation.Checker.checkPlanR_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms TamaleanCore.mergeEliminate_valid
#print axioms TamaleanCore.mergeEliminate_mergedBy
#print axioms TamaleanCore.kuLogged_unique
#print axioms TamaleanCore.kdConcluded_unique
#print axioms TamaleanCore.Refutation.Checker.checkKuUniqueReduction_sound
#print axioms TamaleanCore.Refutation.Checker.checkKdUniqueReduction_sound

end TamaleanMinimalExample.Merges
