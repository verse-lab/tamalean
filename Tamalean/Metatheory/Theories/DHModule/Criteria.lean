module

public import Tamalean.Metatheory.Theories.DHModule.OrderKept
public import Tamalean.Metatheory.Theories.DHModule.Construction
public import Tamalean.Metatheory.Theories.Builtins

/-!
# The criteria the module enables

At a model over `diffie-hellman-additive` that passes the module's check (`DHModule.okB`): normal
deduction with deconstruction before construction, from the module's closures, and fresh names,
from the carrier's construction laws (`DeductionRequirements.enabledOfCheck`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Engine.Theories.DHModule

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature}

/-- **The module's check at a model**: the checks of the criteria's requirements beyond normal
construction (`DeductionRequirements`), that the theory's symbols are the module's
(`DeductionRequirements.symbolsOkB`), and those of the carrier's construction laws: the module's
symbols are constructors (`symbolsConstructorsB`), and the layer's right-hand sides at
constructors are ground (`DestructorRules.rhsConstructorB`). -/
def okB (M : OverTheory Spec.Theories.DHModule.theory registry S) : Bool :=
  registry.rules.all (NormalDeduction.readerOkB registry M.normal.inT) &&
    (notFollows S).all (fun p => (M.normal.inT p.1 && decide (0 < Sig.funArity p.1)) &&
      (M.normal.inT p.2 && decide (0 < Sig.funArity p.2))) &&
    CommutativeDeconstruction.okB registry && registry.theory.commutative.all M.normal.inT &&
    FreshNames.constructOkB registry &&
    Sig.funSymbols.all (fun g => M.normal.inT g == decide (g ∈ modSymbols S)) &&
    symbolsConstructorsB S && M.layer.rhsConstructorB

variable {M : OverTheory Spec.Theories.DHModule.theory registry S} (h : okB M = true)

/-- The criteria's requirements, from the check. -/
def requirements : DeductionRequirements registry S where
  normal := M.normal
  readers := by simp only [okB, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1
  notFollows := by simp only [okB, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.2
  commutative := ⟨by simp only [okB, Bool.and_eq_true] at h; exact h.1.1.1.1.1.2⟩
  commutativeTheory := by simp only [okB, Bool.and_eq_true] at h; exact h.1.1.1.1.2
  construction := by simp only [okB, Bool.and_eq_true] at h; exact h.1.1.1.2

include h in
theorem constructionLaws : registry.theory.ConstructionLaws := by
  simp only [okB, Bool.and_eq_true] at h
  exact M.carrier ▸ constructionLaws_withDestructors S h.1.2 M.layer M.disjoint h.2

/-- **The criteria the module enables**, at a model that passes its check. -/
instance criteria : TheoryCriteria Spec.Theories.DHModule.theory where
  okB := okB
  enabled M h _ heads := (requirements h).enabledOfCheck
    ⟨_, M.carrier, (table_overAll _).withDestructors _ _ _⟩ heads
    (by simp only [okB, Bool.and_eq_true] at h; exact h.1.1.2) (constructionLaws h)
  upTo M h :=
    let E := (requirements h).enabledOfCheck
      ⟨_, M.carrier, (table_overAll _).withDestructors _ _ _⟩ []
      (by simp only [okB, Bool.and_eq_true] at h; exact h.1.1.2) (constructionLaws h)
    ⟨E.order.deduction, E.order.commutative⟩

end Tamalean.Metatheory.Theories.DHModule
