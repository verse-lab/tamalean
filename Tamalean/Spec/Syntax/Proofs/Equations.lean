module

public import Tamalean.Spec.Syntax.Equations

/-!
# Equations and equality modulo equations: the proofs

Pointwise `E`-equality of lists of terms, and `E`-equality of facts and of actions
(`Tamalean/Spec/Syntax/Equations.lean`), are reflexive, symmetric and transitive, and `E`-equal
facts agree on persistence: the persistence of a fact class in `Tamalean/Spec/Traces.lean` uses
this.  The facts and the actions modulo `E` are also given as setoids, for the lemmas about
`Quotient`.  Proofs only: a reader of the specification need not read this file.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

namespace Normalization

/-- Pointwise `E`-equality is reflexive. -/
theorem EquationalEqList.reflList {TSig : GTermSignature} {E : Equations TSig} :
    ∀ (as : List (GTerm TSig)), EquationalEqList E as as
  | [] => .nil
  | a :: as => .cons (.refl a) (reflList as)

/-- Pointwise `E`-equality is symmetric. -/
theorem EquationalEqList.symmList {TSig : GTermSignature} {E : Equations TSig}
    {as bs : List (GTerm TSig)} (h : EquationalEqList E as bs) : EquationalEqList E bs as := by
  induction as generalizing bs with
  | nil => cases h; exact .nil
  | cons a as ih =>
      cases h with
      | cons hab hrest => exact .cons hab.symm (ih hrest)

/-- Pointwise `E`-equality is transitive. -/
theorem EquationalEqList.transList {TSig : GTermSignature} {E : Equations TSig}
    {as bs cs : List (GTerm TSig)}
    (h₁ : EquationalEqList E as bs) (h₂ : EquationalEqList E bs cs) :
    EquationalEqList E as cs := by
  induction as generalizing bs cs with
  | nil => cases h₁; cases h₂; exact .nil
  | cons a as ih =>
      cases h₁ with
      | cons hab hrest =>
          cases h₂ with
          | cons hbc hrest' => exact .cons (hab.trans hbc) (ih hrest hrest')

end Normalization

protected theorem GFact.EqModE.refl {Sig : GProtocolSignature}
    {E : Equations Sig.toGTermSignature} : ∀ f : GFact Sig, GFact.EqModE E f f
  | .In t => .In (.refl t)
  | .Out t => .Out (.refl t)
  | .Fr t => .Fr (.refl t)
  | .KD t => .KD (.refl t)
  | .KU t => .KU (.refl t)
  | .K t => .K (.refl t)
  | .ProtoFact f as => .ProtoFact f (EquationalEqList.reflList as)

protected theorem GFact.EqModE.symm {Sig : GProtocolSignature}
    {E : Equations Sig.toGTermSignature} {f g : GFact Sig} :
    GFact.EqModE E f g → GFact.EqModE E g f
  | .In h => .In h.symm
  | .Out h => .Out h.symm
  | .Fr h => .Fr h.symm
  | .KD h => .KD h.symm
  | .KU h => .KU h.symm
  | .K h => .K h.symm
  | .ProtoFact f h => .ProtoFact f h.symmList

protected theorem GFact.EqModE.trans {Sig : GProtocolSignature}
    {E : Equations Sig.toGTermSignature} {f g h : GFact Sig} :
    GFact.EqModE E f g → GFact.EqModE E g h → GFact.EqModE E f h
  | .In h₁, .In h₂ => .In (h₁.trans h₂)
  | .Out h₁, .Out h₂ => .Out (h₁.trans h₂)
  | .Fr h₁, .Fr h₂ => .Fr (h₁.trans h₂)
  | .KD h₁, .KD h₂ => .KD (h₁.trans h₂)
  | .KU h₁, .KU h₂ => .KU (h₁.trans h₂)
  | .K h₁, .K h₂ => .K (h₁.trans h₂)
  | .ProtoFact f h₁, .ProtoFact _ h₂ => .ProtoFact f (h₁.transList h₂)

/-- Persistence is decided by the head, so `E`-equal facts agree on it. -/
theorem GFact.EqModE.isPersistent_eq {Sig : GProtocolSignature}
    {E : Equations Sig.toGTermSignature} {f g : GFact Sig} :
    GFact.EqModE E f g → f.isPersistent = g.isPersistent
  | .In _ | .Out _ | .Fr _ | .KD _ | .KU _ | .K _ => rfl
  | .ProtoFact _ _ => rfl

protected theorem GAction.EqModE.refl {Sig : GProtocolSignature}
    {E : Equations Sig.toGTermSignature} : ∀ a : GAction Sig, GAction.EqModE E a a
  | .Fresh t => .Fresh (.refl t)
  | .K t => .K (.refl t)
  | .KU t => .KU (.refl t)
  | .ProtoAction a as => .ProtoAction a (EquationalEqList.reflList as)

protected theorem GAction.EqModE.symm {Sig : GProtocolSignature}
    {E : Equations Sig.toGTermSignature} {a b : GAction Sig} :
    GAction.EqModE E a b → GAction.EqModE E b a
  | .Fresh h => .Fresh h.symm
  | .K h => .K h.symm
  | .KU h => .KU h.symm
  | .ProtoAction a h => .ProtoAction a h.symmList

protected theorem GAction.EqModE.trans {Sig : GProtocolSignature}
    {E : Equations Sig.toGTermSignature} {a b c : GAction Sig} :
    GAction.EqModE E a b → GAction.EqModE E b c → GAction.EqModE E a c
  | .Fresh h₁, .Fresh h₂ => .Fresh (h₁.trans h₂)
  | .K h₁, .K h₂ => .K (h₁.trans h₂)
  | .KU h₁, .KU h₂ => .KU (h₁.trans h₂)
  | .ProtoAction a h₁, .ProtoAction _ h₂ => .ProtoAction a (h₁.transList h₂)

/-- Facts up to `E`, as a setoid: `Quotient (factSetoid E)` is `QFact E`. -/
def factSetoid {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) :
    Setoid (GFact Sig) where
  r := GFact.EqModE E
  iseqv := ⟨GFact.EqModE.refl, GFact.EqModE.symm, GFact.EqModE.trans⟩

/-- Actions up to `E`, as a setoid: `Quotient (actionSetoid E)` is `QAction E`. -/
def actionSetoid {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) :
    Setoid (GAction Sig) where
  r := GAction.EqModE E
  iseqv := ⟨GAction.EqModE.refl, GAction.EqModE.symm, GAction.EqModE.trans⟩

end Tamalean.Core
