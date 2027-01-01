module

public import Tamalean.Metatheory.Theories.Xor.DeductionOrder
public import Tamalean.Metatheory.Theories.Xor.FreshNames
public import Tamalean.Metatheory.Theories.Builtins
public import Tamalean.Metatheory.Theories.TheoryCriteria

/-!
# The criteria xor enables

At a model over `xor` that passes xor's check (`Xor.okB`): normal deduction with deconstruction
before construction, and, where it passes fresh names' check too (`Xor.fullB`), fresh names.  The
carrier's laws are xor's with the model's equations on it, read off the model's carrier.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Theories.Xor

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature}

/-- **Xor's check at a model**: the commutative criterion's, that the theory's symbols are `⊕` and
`zero` (`symbolsOkB`), that every rule that reads `KD` is one normal deduction's elimination covers
(`readerOkB`), and that the carrier's commutative symbols are xor's. -/
def okB (M : OverTheory Spec.Theories.Xor.theory registry S) : Bool :=
  CommutativeDeconstruction.okB registry && symbolsOkB S.xor S.zero M.normal.inT &&
    registry.rules.all (NormalDeduction.readerOkB registry M.normal.inT) &&
    registry.theory.commutative.all M.normal.inT

/-- **Fresh names' check at a model**: that of the rules (`FreshNames.constructOkB`), and those of
the carrier's construction laws (`xorSymbolsB`, `DestructorRules.rhsConstructorB`). -/
def fullB (M : OverTheory Spec.Theories.Xor.theory registry S) : Bool :=
  FreshNames.constructOkB registry && xorSymbolsB S.xor S.zero && M.layer.rhsConstructorB

/-- The checks the model fails, in words, in the order the criteria's requirements read them. -/
def failures (M : OverTheory Spec.Theories.Xor.theory registry S) : List String :=
  let readers := (registry.rules.filter fun lr =>
    !NormalDeduction.readerOkB registry M.normal.inT lr).map (·.name)
  (if CommutativeDeconstruction.okB registry then [] else ["the commutative criterion's \
    requirements: a symbol the carrier records as commutative is no constructor with two \
    arguments and its deconstruction rule at the first"]) ++
  (if symbolsOkB S.xor S.zero M.normal.inT then [] else ["normal deduction's requirements: the \
    symbols of its theory are not `⊕` and `zero` alone"]) ++
  (if readers.isEmpty then [] else [s!"normal deduction's requirements: these of its rules read \
    `KD` in a way the criterion's elimination does not cover: {quoteNames readers}"]) ++
  (if registry.theory.commutative.all M.normal.inT then [] else ["deconstruction before \
    construction's requirements: the carrier's commutative symbols are not xor's"])

variable {M : OverTheory Spec.Theories.Xor.theory registry S} (h : okB M = true)

/-- Normal deduction's requirements, from the check. -/
def requirements : DeductionRequirements registry S.xor S.zero where
  normal := M.normal
  carrier := M.carrier ▸ deductionCarrier_withDestructors S.xor S.zero M.layer _ M.disjoint
  symbols := by simp only [okB, Bool.and_eq_true] at h; exact h.1.1.2
  readers := by simp only [okB, Bool.and_eq_true] at h; exact h.1.2

/-- **The criteria xor enables**, at a model that passes its check. -/
instance criteria : TheoryCriteria Spec.Theories.Xor.theory where
  okB := okB
  fullB := fullB
  enabled M h hf heads :=
    ⟨(requirements h).order heads
        ⟨(by simp only [okB, Bool.and_eq_true] at h; exact h.1.1.1)⟩
        (by simp only [okB, Bool.and_eq_true] at h; exact h.2),
      (requirements h).freshOrder (.ofCheck
      (by simp only [fullB, Bool.and_eq_true] at hf; exact hf.1.1)
      (by
        simp only [fullB, Bool.and_eq_true] at hf
        exact M.carrier ▸ constructionLaws_withDestructors hf.1.2 M.layer _ M.disjoint hf.2))⟩
  upTo M h :=
    let o := (requirements h).order (heads := [])
      ⟨(by simp only [okB, Bool.and_eq_true] at h; exact h.1.1.1)⟩
      (by simp only [okB, Bool.and_eq_true] at h; exact h.2)
    ⟨o.deduction, o.commutative⟩
  failures := failures

end Tamalean.Metatheory.Theories.Xor
