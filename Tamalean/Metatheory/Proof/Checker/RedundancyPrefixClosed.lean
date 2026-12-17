module

public import Tamalean.Metatheory.NonRedundant.Prefixes
public import Tamalean.Metatheory.Proof.Checker.RedundancyBuiltin
public import Tamalean.Metatheory.Proof.Checker.RedundancyCommutativeSound
public import Tamalean.Metatheory.Proof.Checker.RedundancyUnion
public import Tamalean.Metatheory.Proof.Checker.RedundancyDeductionCriteria
public import Tamalean.Metatheory.Proof.Checker.RedundancyForbidden

/-!
# The built-in criteria keep the prefixes of the traces they keep

Every built-in criterion is a condition on single steps (`StepLocal`: normal construction,
pairing, fresh names, deconstruction at the first argument of a commutative symbol, one element
out), on ordered pairs of steps (`PairwiseOrdered`: the merges, deconstruction before
construction), on both (normal deduction, no forbidden deconstruction), or on the steps before a
step (union elements, `ElementsFirst`; the product split, `GroupSplit.criterion`).  The first three
kinds hold of every sublist of a trace, so of every prefix; the last holds of every prefix
(`elementsFirst_take`, `GroupSplit.criterion_take`).  So the built-in criteria
(`Builtin.criteria`), each of their parts, and the criteria of a model over multiset union
(`Builtin.unionCriteria`) are prefix-closed (`RedundancyCriteria.PrefixClosed`), which Tamarin's
induction over the traces they keep reads.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **Union elements refer only to earlier steps**: a prefix keeps them. -/
theorem elementsFirst_take {u : Sig.FunSym} {dt : GDetailedTrace Sig}
    (h : Refutation.Checker.ElementsFirst u dt) (n : Nat) :
    Refutation.Checker.ElementsFirst u (dt.take n) := by
  intro j hj t ht e he
  have hjd : j < dt.length := by simp at hj; omega
  rw [List.getElem_take] at ht
  obtain ⟨k, hk, hkj, hke⟩ := h j hjd t ht e he
  refine ⟨k, by simp at hj ⊢; omega, hkj, ?_⟩
  rw [List.getElem_take]
  exact hke

/-- **Pairing and the merges, below union elements, keep prefixes.** -/
instance {heads : List (TransparentHead registry)} :
    (UnionElements.below registry heads).PrefixClosed :=
  ⟨fun dt _ h n => by
    have hs := List.take_sublist n dt
    obtain ⟨h₁, h₂, h₃⟩ := UnionElements.below_iff.mp h
    exact UnionElements.below_iff.mpr ⟨StepLocal.sublist h₁ hs, h₂.sublist hs, h₃.sublist hs⟩⟩

instance {heads : List (TransparentHead registry)} {u : Sig.FunSym}
    {req : UnionElements.Requirements registry heads u}
    {fresh : Option (FreshNames.Requirements registry)} :
    (Builtin.unionCriteria registry heads u req fresh).PrefixClosed := by
  have one : (UnionElements.belowOne registry heads u req).PrefixClosed :=
    RedundancyCriteria.PrefixClosed.extend fun dt _ _ h n =>
      StepLocal.sublist h (List.take_sublist n dt)
  have base : ((UnionElements.belowOne registry heads u req).extend
      (unionElementsStep registry heads u req)).PrefixClosed :=
    RedundancyCriteria.PrefixClosed.extend fun _ _ _ h n => elementsFirst_take h n
  cases fresh with
  | none => exact base
  | some hr =>
      exact RedundancyCriteria.PrefixClosed.extend fun dt _ _ h n =>
        StepLocal.sublist h (List.take_sublist n dt)

instance {heads : List (TransparentHead registry)} {hr : NormalDeduction.Requirements registry}
    {hc : CommutativeDeconstruction.Requirements registry} :
    (Builtin.deductionCriteria registry heads hr hc).PrefixClosed :=
  ⟨fun dt _ h n => by
    have hs := List.take_sublist n dt
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := Builtin.nonRedundant_iff_deduction.mp h
    exact Builtin.nonRedundant_iff_deduction.mpr ⟨StepLocal.sublist h₁ hs, h₂.sublist hs,
      StepLocal.sublist h₃ hs, h₄.sublist hs, h₅.sublist hs, StepLocal.sublist h₆ hs⟩⟩

instance {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads} :
    (Builtin.deductionOrderCriteria registry heads R).PrefixClosed :=
  ⟨fun dt _ h n => by
    have hs := List.take_sublist n dt
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := Builtin.nonRedundant_iff_deductionOrder.mp h
    exact Builtin.nonRedundant_iff_deductionOrder.mpr ⟨StepLocal.sublist h₁ hs, h₂.sublist hs,
      StepLocal.sublist h₃ hs, h₄.sublist hs, h₅.sublist hs, StepLocal.sublist h₆ hs,
      PairwiseOrdered.sublist h₇ hs⟩⟩

instance {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction} :
    (Builtin.freshOrderCriteria registry heads R F).PrefixClosed :=
  ⟨fun dt _ h n => by
    have hs := List.take_sublist n dt
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := Builtin.nonRedundant_iff_freshOrder.mp h
    exact Builtin.nonRedundant_iff_freshOrder.mpr ⟨StepLocal.sublist h₁ hs,
      h₂.sublist hs, StepLocal.sublist h₃ hs, h₄.sublist hs, h₅.sublist hs,
      StepLocal.sublist h₆ hs, PairwiseOrdered.sublist h₇ hs, StepLocal.sublist h₈ hs⟩⟩

/-- **The product split refers only to earlier steps**: the criteria up to it keep prefixes. -/
instance {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction} :
    (Builtin.splitCriteria registry heads R F).PrefixClosed :=
  RedundancyCriteria.PrefixClosed.extend fun _ _ _ h n => GroupSplit.criterion_take h n

/-- **No forbidden deconstruction reads single steps**: the built-in criteria keep prefixes. -/
instance {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction} :
    (Builtin.criteria registry heads R F).PrefixClosed :=
  RedundancyCriteria.PrefixClosed.extend fun _ _ _ h n =>
    ForbiddenDeconstruction.criterion_take h n

end Tamalean.Metatheory
