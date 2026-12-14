module

public import Tamalean.Spec.Syntax.Pattern

/-!
# Equations and equality modulo equations

A theory's equations (`Normalization.Equations`): a list of pairs of term patterns.  Two terms are
equal modulo the equations (`Normalization.EquationalEq`) when they are related by the smallest
congruence that contains every instance of every equation.

## Facts and actions equal modulo the equations

Two facts, or two actions, are equal modulo `E` when they have the same head and pairwise
`E`-equal arguments (`GFact.EqModE`, `GAction.EqModE`).  Their classes are the facts and
actions modulo `E` (`QFact`, `QAction`).
-/

@[expose] public section

namespace Tamalean.Core.Normalization

/-! ## Equational theories and their closure -/

/-- An equational theory: pairs of patterns.  Metavariables are the equation's
variables; the instances are the two sides evaluated at a common valuation. -/
abbrev Equations (TSig : GTermSignature) : Type :=
  List (GTermPattern TSig × GTermPattern TSig)

namespace Equations

/-- Shorthand for the first variable of an equation. -/
abbrev x {TSig : GTermSignature} : GTermPattern TSig := .metaVar ⟨0⟩

/-- Shorthand for the second variable of an equation. -/
abbrev y {TSig : GTermSignature} : GTermPattern TSig := .metaVar ⟨1⟩

/-- Shorthand for the third variable of an equation. -/
abbrev z {TSig : GTermSignature} : GTermPattern TSig := .metaVar ⟨2⟩

end Equations

mutual

/-- Equality modulo `E`: the congruence closure of `E`'s instances. -/
inductive EquationalEq {TSig : GTermSignature} (E : Equations TSig) :
    GTerm TSig → GTerm TSig → Prop where
  | refl (t : GTerm TSig) : EquationalEq E t t
  | symm {s t : GTerm TSig} : EquationalEq E s t → EquationalEq E t s
  | trans {r s t : GTerm TSig} :
      EquationalEq E r s → EquationalEq E s t → EquationalEq E r t
  | congr {f : TSig.FunSym} {as bs : List (GTerm TSig)} :
      EquationalEqList E as bs → EquationalEq E (.func f as) (.func f bs)
  | equation {lhs rhs : GTermPattern TSig} (h : (lhs, rhs) ∈ E) (tv : TermValuation TSig) :
      EquationalEq E (lhs.eval tv) (rhs.eval tv)

/-- Pointwise `EquationalEq`, for the congruence rule's argument lists. -/
inductive EquationalEqList {TSig : GTermSignature} (E : Equations TSig) :
    List (GTerm TSig) → List (GTerm TSig) → Prop where
  | nil : EquationalEqList E [] []
  | cons {a b : GTerm TSig} {as bs : List (GTerm TSig)} :
      EquationalEq E a b → EquationalEqList E as bs →
        EquationalEqList E (a :: as) (b :: bs)

end

end Tamalean.Core.Normalization

namespace Tamalean.Core

open Normalization

/-- Two facts are equal modulo `E`: they have the same head (built-in constructor, or the
same protocol fact symbol) and pairwise `E`-equal arguments. -/
inductive GFact.EqModE {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) :
    GFact Sig → GFact Sig → Prop
  | In {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.In s) (.In t)
  | Out {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.Out s) (.Out t)
  | Fr {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.Fr s) (.Fr t)
  | KD {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.KD s) (.KD t)
  | KU {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.KU s) (.KU t)
  | K {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.K s) (.K t)
  | ProtoFact (f : Sig.FactSym) {as bs : List Sig.GTerm} :
      EquationalEqList E as bs → GFact.EqModE E (.ProtoFact f as) (.ProtoFact f bs)

/-- Two actions are equal modulo `E`: same head, pairwise `E`-equal arguments. -/
inductive GAction.EqModE {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) :
    GAction Sig → GAction Sig → Prop
  | Fresh {s t : Sig.GTerm} : EquationalEq E s t → GAction.EqModE E (.Fresh s) (.Fresh t)
  | K {s t : Sig.GTerm} : EquationalEq E s t → GAction.EqModE E (.K s) (.K t)
  | KU {s t : Sig.GTerm} : EquationalEq E s t → GAction.EqModE E (.KU s) (.KU t)
  | ProtoAction (a : Sig.ActionSym) {as bs : List Sig.GTerm} :
      EquationalEqList E as bs → GAction.EqModE E (.ProtoAction a as) (.ProtoAction a bs)

/-- Facts modulo `E`: the classes of `GFact.EqModE E`.  (`Quot` takes the classes of the
smallest equivalence that contains the relation, which is the relation itself: it is reflexive,
symmetric and transitive, `GFact.EqModE.refl`, `.symm` and `.trans`.) -/
abbrev QFact {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) : Type :=
  Quot (GFact.EqModE (Sig := Sig) E)

/-- Actions modulo `E`: the classes of `GAction.EqModE E` (`GAction.EqModE.refl`, `.symm` and
`.trans`). -/
abbrev QAction {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) : Type :=
  Quot (GAction.EqModE (Sig := Sig) E)

end Tamalean.Core
