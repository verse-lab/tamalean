import TamaleanCore.Syntax.Pattern

/-!
# Equational theories and equality modulo `E`

An equational theory `E` is a list of pattern pairs: metavariables are the equation's
variables, and an instance is both sides evaluated at one valuation.  `EquationalEq E` is
its equational closure: reflexivity, symmetry, transitivity, congruence, and the instances
of `E`.  `NormalizationSpec.lean` says what a normalizer must satisfy to decide it.
-/

namespace TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-! ## Equational theories and their closure -/

/-- An equational theory: pairs of patterns.  Metavariables are the equation's
variables; the instances are the two sides evaluated at a common valuation. -/
abbrev Equations (TSig : GTermSignature) : Type :=
  List (GTermPattern TSig × GTermPattern TSig)

mutual

/-- Equality modulo `E`: the congruence closure of `E`'s instances. -/
inductive EquationalEq (E : Equations TSig) : GTerm TSig → GTerm TSig → Prop where
  | refl (t : GTerm TSig) : EquationalEq E t t
  | symm {s t : GTerm TSig} : EquationalEq E s t → EquationalEq E t s
  | trans {r s t : GTerm TSig} :
      EquationalEq E r s → EquationalEq E s t → EquationalEq E r t
  | congr {f : TSig.FunSym} {as bs : List (GTerm TSig)} :
      EquationalEqList E as bs → EquationalEq E (.func f as) (.func f bs)
  | equation {lhs rhs : GTermPattern TSig} (h : (lhs, rhs) ∈ E) (tv : TermValuation TSig) :
      EquationalEq E (lhs.eval tv) (rhs.eval tv)

/-- Pointwise `EquationalEq`, for the congruence rule's argument lists. -/
inductive EquationalEqList (E : Equations TSig) :
    List (GTerm TSig) → List (GTerm TSig) → Prop where
  | nil : EquationalEqList E [] []
  | cons {a b : GTerm TSig} {as bs : List (GTerm TSig)} :
      EquationalEq E a b → EquationalEqList E as bs →
        EquationalEqList E (a :: as) (b :: bs)

end

/-- Enlarging the theory only adds equalities.  Needed whenever a normalizer is
certified against *one* declaration's equations and then installed in a spec that
carries several (`AC.acTop_implies_eq_of_noAC`). -/
theorem EquationalEq.mono {E E' : Equations TSig} (hsub : E ⊆ E') {s t : GTerm TSig}
    (h : EquationalEq E s t) : EquationalEq E' s t := by
  induction h using EquationalEq.rec
    (motive_2 := fun as bs _ => EquationalEqList E' as bs) with
  | refl t => exact .refl t
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr _ ih => exact .congr ih
  | equation hmem tv => exact .equation (hsub hmem) tv
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂

end TamaleanCore.Normalization
