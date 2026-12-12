module

public import Tamalean.Spec.Syntax.Pattern

/-!
# Equations and equality modulo equations

A theory's equations (`Normalization.Equations`): a list of pairs of term patterns.  Two terms are
equal modulo the equations (`Normalization.EquationalEq`) when they are related by the smallest
congruence that contains every instance of every equation.  Moved from
`Engine/ModuloE/Equations.lean`, which keeps its module doc.
-/

public section

namespace Tamalean.Core.Normalization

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

end Tamalean.Core.Normalization
