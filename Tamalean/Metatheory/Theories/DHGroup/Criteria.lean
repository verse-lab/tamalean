module

public import Tamalean.Metatheory.Theories.DHGroup.ForbiddenExp
public import Tamalean.Metatheory.Theories.DHGroup.FreshNames
public import Tamalean.Metatheory.Theories.DHGroup.Chains
public import Tamalean.Metatheory.Theories.Builtins
public import Tamalean.Metatheory.Theories.TheoryCriteria

/-!
# The criteria Diffie–Hellman enables

At a model over `diffie-hellman` that passes the group's check (`DHGroup.okB`): normal deduction
with deconstruction before construction and its forbidden exponentiations, and fresh names; with
the DH table of heads for the impossible-chain closer where the model passes its check of the
destructions too (`chainReadersB`).  The carrier's laws are the group's with the model's equations
on it, read off the model's carrier.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Theories.DHGroup

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature}

/-- **The group's check at a model**: the commutative criterion's, the multiplication restriction
on every rule (`multRestrictedB`), that the theory's symbols are the group's five (`symbolsOkB`),
that every rule that reads `KD` is one normal deduction's elimination covers (`readerOkB`), and
that the carrier's commutative symbols are the group's. -/
def okB (M : OverTheory Spec.Theories.DHGroup.theory registry S) : Bool :=
  CommutativeDeconstruction.okB registry && multRestrictedB S registry &&
    symbolsOkB S M.normal.inT &&
    registry.rules.all (NormalDeduction.readerOkB registry M.normal.inT) &&
    registry.theory.commutative.all M.normal.inT

/-- **Fresh names' check at a model**: that of the rules (`FreshNames.constructOkB`), and those of
the carrier's construction laws (`groupSymbolsB`, `DestructorRules.rhsConstructorB`). -/
def fullB (M : OverTheory Spec.Theories.DHGroup.theory registry S) : Bool :=
  FreshNames.constructOkB registry && groupSymbolsB S && M.layer.rhsConstructorB

/-- The checks the model fails, in words, in the order the criteria's requirements read them. -/
def failures (M : OverTheory Spec.Theories.DHGroup.theory registry S) : List String :=
  let unrestricted := unrestrictedRules S registry
  let readers := (registry.rules.filter fun lr =>
    !NormalDeduction.readerOkB registry M.normal.inT lr).map (·.name)
  (if CommutativeDeconstruction.okB registry then [] else ["the commutative criterion's \
    requirements: a symbol the carrier records as commutative is no constructor with two \
    arguments and its deconstruction rule at the first"]) ++
  (if unrestricted.isEmpty then [] else [s!"normal deduction's requirements: these of its rules \
    fail the multiplication restriction: {quoteNames unrestricted} (outside the exponents of a \
    conclusion, a product or a variable that no premise exposes and that is no product of terms \
    the attacker knows)"]) ++
  (if symbolsOkB S M.normal.inT then [] else ["normal deduction's requirements: the symbols of \
    its theory are not the five of the DH group alone"]) ++
  (if readers.isEmpty then [] else [s!"normal deduction's requirements: these of its rules read \
    `KD` in a way the criterion's elimination does not cover: {quoteNames readers}"]) ++
  (if registry.theory.commutative.all M.normal.inT then [] else ["deconstruction before \
    construction's requirements: the carrier's commutative symbols are not the group's"])

/-- **The check of the destructions** for the DH table of heads (`chainReadersB`). -/
def strongerB (M : OverTheory Spec.Theories.DHGroup.theory registry S) : Bool :=
  chainReadersB S registry M.normal.inT

variable {M : OverTheory Spec.Theories.DHGroup.theory registry S} (h : okB M = true)

/-- Normal deduction's requirements, from the check. -/
def requirements : DeductionRequirements registry S where
  normal := M.normal
  factors := ⟨M.carrier ▸ FactorCarrier.withDestructors S M.layer _ M.disjoint,
    by simp only [okB, Bool.and_eq_true] at h; exact h.1.1.1.2⟩
  symbols := by simp only [okB, Bool.and_eq_true] at h; exact h.1.1.2
  readers := by simp only [okB, Bool.and_eq_true] at h; exact h.1.2

/-- Deconstruction before construction's requirements, from the check. -/
def order (heads : List (TransparentHead registry)) : DeductionOrder.Requirements registry heads :=
  (requirements h).order ⟨by simp only [okB, Bool.and_eq_true] at h; exact h.1.1.1.1⟩
    (by simp only [okB, Bool.and_eq_true] at h; exact h.2) heads

variable (hf : fullB M = true)

/-- Fresh names' requirements, from their check and the carrier's construction laws. -/
def fresh : DeductionOrder.FreshRequirements registry (requirements h).tests :=
  (requirements h).freshOrder (.ofCheck
    (by simp only [fullB, Bool.and_eq_true] at hf; exact hf.1.1)
    (by
      simp only [fullB, Bool.and_eq_true] at hf
      exact M.carrier ▸ constructionLaws_withDestructors S hf.1.2 M.layer M.disjoint hf.2))

/-- The requirements with the DH table of heads, where the model passes the check of the
destructions too. -/
def chained (hc : strongerB M = true) (heads : List (TransparentHead registry)) :
    Enabled registry heads :=
  ⟨(order h heads).withChains ((requirements h).chainHeads hc
    (M.carrier ▸ headsLaw_withDestructors S M.layer _ M.disjoint)), fresh h hf⟩

/-- **The criteria Diffie–Hellman enables**, at a model that passes its check; with the DH table
of heads where the model passes the check of the destructions (`chainReadersB`). -/
instance criteria : TheoryCriteria Spec.Theories.DHGroup.theory where
  okB := okB
  fullB := fullB
  enabled _ h hf heads := ⟨order h heads, fresh h hf⟩
  upTo _ h := ⟨(order h []).deduction, (order h []).commutative⟩
  strongerB := strongerB
  stronger _ h hf hc heads := chained h hf hc heads
  failures := failures

end Tamalean.Metatheory.Theories.DHGroup
