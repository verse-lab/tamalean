import Tamalean.Core.Proof.Checker.RedundancyCheckerSound

/-!
# The reductions for a leaf that is not yet a trace: regression examples

Regression examples for the reductions of the plan checker
(`Tamalean/Engine/Proof/Checker/RefutationChecker.lean`) that a leaf of a failed search needs
before it is a trace, each on small contexts: where the checker accepts it, with its cases, and
where it must refuse.

* `producerAt`: the producer of a fact at a named slot, where `producer` takes the frontmost
  occurrence of the fact;
-/

namespace Tamalean.Test.Checker.LeafReductions

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

/-! ## The producer of a fact at a slot -/

section ProducerAt

variable {Sig : GProtocolSignature}

/-- `In(m)` is in the state at `#0` and at `#3`: `producer` asks for the producer of the
frontmost occurrence, at `#0`, and `producerAt` for the one at the slot it names. -/
example :
    let t : Sig.GTermPattern := .concrete (.const "m")
    let F : GFactPattern Sig := .In t
    let ctx : Ctx Sig := [.factInState F ⟨0⟩, .factInState F ⟨3⟩]
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.isend Sig] }
    checkReduction registry [] ctx (.producerAt F ⟨3⟩) =
      some [[.ltIdx ⟨4⟩ ⟨3⟩, .ruleAt (AttackerRules.isend Sig) ⟨4⟩,
        .observed (.K t) ⟨4⟩, .factInState (.KU t) ⟨4⟩, .premiseAt (.KU t) ⟨4⟩,
        .factInState F ⟨0⟩, .factInState F ⟨3⟩]] := by
  rfl

example :
    let t : Sig.GTermPattern := .concrete (.const "m")
    let F : GFactPattern Sig := .In t
    let ctx : Ctx Sig := [.factInState F ⟨0⟩, .factInState F ⟨3⟩]
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.isend Sig] }
    checkReduction registry [] ctx (.producer F) =
      some [[.ltIdx ⟨4⟩ ⟨0⟩, .ruleAt (AttackerRules.isend Sig) ⟨4⟩,
        .observed (.K t) ⟨4⟩, .factInState (.KU t) ⟨4⟩, .premiseAt (.KU t) ⟨4⟩,
        .factInState F ⟨0⟩, .factInState F ⟨3⟩]] := by
  rfl

/-- At the frontmost occurrence the two are one reduction. -/
example (registry : GRuleRegistry Sig) (F : GFactPattern Sig) (s : TimeMetaId)
    (rest : Ctx Sig) :
    checkReduction registry [] (.factInState F s :: rest) (.producerAt F s) =
      checkReduction registry [] (.factInState F s :: rest) (.producer F) := by
  simp [checkReduction, checkProducerAtReduction, checkProducerReduction, consumedSlot?]

/-- It is refused at a slot where the context does not place the fact. -/
example :
    let F : GFactPattern Sig := .In (.concrete (.const "m"))
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.isend Sig] }
    checkReduction registry [] [.factInState F ⟨0⟩, .premiseAt F ⟨3⟩] (.producerAt F ⟨3⟩) =
      none := by
  rfl

end ProducerAt

/-! ## Axioms

The soundness of the reductions above, and of the two checkers that dispatch to them. -/

/--
info: 'Tamalean.Core.Refutation.Checker.producerAt_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms producerAt_sound

/--
info: 'Tamalean.Core.Refutation.Checker.checkPlan_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkPlan_sound

/--
info: 'Tamalean.Core.Refutation.Checker.checkPlanR_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkPlanR_sound

end Tamalean.Test.Checker.LeafReductions
