module

public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Set.Basic
public import Tamalean.Spec.Syntax.Rule
public import Tamalean.Spec.Syntax.Formula
public import Tamalean.Spec.Syntax.Equations
public import Tamalean.Spec.Syntax.Proofs.Equations

/-!
# Traces modulo the equations

The states, steps and traces of a list of rules over the facts and actions modulo a theory's
equations (`QState`, `QStep`, `QTransition`, `QTraces`; the classes `QFact` and `QAction`
are in `Tamalean/Spec/Syntax/Equations.lean`), the condition that every fresh name is drawn once
(`QTrace.FreshUniqueE`), and the value of a trace formula on a trace
(`TraceFormula.evalE`).
-/

@[expose] public section

namespace Tamalean.Spec

open Tamalean.Spec.Syntax

/-- Persistence of a fact class: read off any representative. -/
def Syntax.QFact.isPersistent {Sig : GProtocolSignature} {E : Equations Sig.toGTermSignature} :
    QFact E → Bool :=
  Quot.lift GFact.isPersistent fun _ _ h => GFact.EqModE.isPersistent_eq h

/-! ## Side conditions modulo `E` -/

/-- A side condition, read modulo `E`: `isFresh p` holds when the `E`-class of `p`'s
instance contains a fresh name, `isConst p` when it contains a public constant.  No
normal form is consulted. -/
def Syntax.GTermCondition.evalE {TSig : GTermSignature} (E : Equations TSig)
    (c : GTermCondition TSig) (tv : TermValuation TSig) : Prop :=
  match c with
  | .isFresh p => ∃ t : GTerm TSig, EquationalEq E t (p.eval tv) ∧ t.IsFresh
  | .isConst p => ∃ t : GTerm TSig, EquationalEq E t (p.eval tv) ∧ t.IsConst

/-! ## States -/

/-- The persistent facts of a multiset of fact classes, as a set. -/
def qFilterPersistent {Sig : GProtocolSignature} {E : Equations Sig.toGTermSignature}
    (s : Multiset (QFact E)) : Set (QFact E) :=
  {f | f ∈ s ∧ f.isPersistent = true}

/-- The linear fact classes of a multiset. -/
def qFilterLinear {Sig : GProtocolSignature} {E : Equations Sig.toGTermSignature}
    (s : Multiset (QFact E)) : Multiset (QFact E) :=
  s.filter fun f => f.isPersistent = false

/-- A protocol state modulo `E`: a multiset of linear fact classes and a set of persistent
ones.  A `Set` and not a `Finset`, because a `Finset` would need decidable `E`-equality.
This is undecidable in general, but decidable for certified normalizers, which covers all
our built-in theories. -/
structure QState {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) where
  linear : Multiset (QFact E)
  persistent : Set (QFact E)

/-- The empty state. -/
def qInitialState {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) : QState E :=
  ⟨0, ∅⟩

/-! ## Steps -/

/-- A step modulo `E`: we call an instantiated rule a step, so QStep is a pair of a lawful
rule and a valuation.  The step represents the rule that fired and the raw valuation it
fired with. -/
structure QStep (Sig : GProtocolSignature) where
  lawfulRule : GLawfulProtocolRule Sig
  valuation : Sig.TermValuation

namespace QStep

/-- The premises: the class of each premise pattern under the valuation. -/
def premise {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) (st : QStep Sig) :
    Multiset (QFact E) :=
  ↑(st.lawfulRule.rule.premises.map fun F =>
    Quot.mk (GFact.EqModE E) (F.eval st.valuation))

/-- The action label: the class of each action pattern under the valuation. -/
def label {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) (st : QStep Sig) :
    Multiset (QAction E) :=
  ↑(st.lawfulRule.rule.actions.map fun A =>
    Quot.mk (GAction.EqModE E) (A.eval st.valuation))

/-- The conclusions: the class of each conclusion pattern under the valuation. -/
def conclusion {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) (st : QStep Sig) :
    Multiset (QFact E) :=
  ↑(st.lawfulRule.rule.conclusions.map fun F =>
    Quot.mk (GFact.EqModE E) (F.eval st.valuation))

/-- The rule's side conditions, modulo `E`. -/
def sideConditionsHold {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature)
    (st : QStep Sig) : Prop :=
  ∀ c ∈ st.lawfulRule.rule.sideConditions, c.evalE E st.valuation

end QStep

/-- One step modulo `E`, with Tamarin's persistent-fact discipline — `GTransition` with
fact classes (as opposed to normalized facts):

* persistent premises are checked by set membership (not consumed);
* linear premises are consumed from the state;
* facts that remain in the state are explicitly stated as the frame;
* persistent conclusions are added by set union;
* linear conclusions are added to the multiset. -/
inductive QTransition {Sig : GProtocolSignature} (rules : List (GLawfulProtocolRule Sig))
    (E : Equations Sig.toGTermSignature) : QState E → QStep Sig → QState E → Prop where
  | mk (step : QStep Sig) (frame : QState E)
      (hmem : step.lawfulRule ∈ rules)
      (hside : step.sideConditionsHold E)
      (hpers : qFilterPersistent (step.premise E) ⊆ frame.persistent) :
      QTransition rules E
        ⟨frame.linear + qFilterLinear (step.premise E), frame.persistent⟩ step
        ⟨frame.linear + qFilterLinear (step.conclusion E),
         frame.persistent ∪ qFilterPersistent (step.conclusion E)⟩

/-- A trace modulo `E`: a sequence of steps. -/
abbrev QTrace (Sig : GProtocolSignature) := List (QStep Sig)

/-- Runs: finite sequences of transitions (appended at the end, as `GSteps`). -/
inductive QSteps {Sig : GProtocolSignature} (rules : List (GLawfulProtocolRule Sig))
    (E : Equations Sig.toGTermSignature) :
    QState E → QTrace Sig → QState E → Prop where
  | refl (s : QState E) : QSteps rules E s [] s
  | ext {s s' s'' : QState E} {t : QTrace Sig} {step : QStep Sig} :
      QSteps rules E s t s' → QTransition rules E s' step s'' →
      QSteps rules E s (t ++ [step]) s''

/-- The traces of the protocol `rules` modulo `E`: runs from the empty state. -/
def QTraces {Sig : GProtocolSignature} (rules : List (GLawfulProtocolRule Sig))
    (E : Equations Sig.toGTermSignature) (t : QTrace Sig) : Prop :=
  ∃ s', QSteps rules E (qInitialState E) t s'

/-- The action class `a` occurs in the label at index `i`. -/
def QTrace.actionAtIdx {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature)
    (t : QTrace Sig) (a : QAction E) (i : Nat) : Prop :=
  ∃ h : i < t.length, a ∈ (t[i]).label E

/-- Freshness discipline modulo `E`: a fresh name is generated at most once, that is, two
steps whose labels contain (the class of) the same built-in `Fresh x` are the same step. -/
def QTrace.FreshUniqueE {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature)
    (t : QTrace Sig) : Prop :=
  ∀ (x : Sig.GTerm) (i j : Nat),
    t.actionAtIdx E (Quot.mk (GAction.EqModE E) (.Fresh x)) i →
    t.actionAtIdx E (Quot.mk (GAction.EqModE E) (.Fresh x)) j → i = j

/-- Interpret a formula on a trace modulo `E`.  An action atom is membership of the
atom's class in the label, `mEq` is `EquationalEq E`, and message quantifiers
range over raw terms of the requested sort. -/
def Syntax.TraceFormula.evalE {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature)
    (t : QTrace Sig) :
    TraceFormula Sig → Sig.TermValuation → TimeValuation → Prop
  | .tt, _, _ => True
  | .ff, _, _ => False
  | .action F i, tv, iv => t.actionAtIdx E (Quot.mk (GAction.EqModE E) (F.eval tv)) (iv i)
  | .tLt i j, _, iv => iv i < iv j
  | .tEq i j, _, iv => iv i = iv j
  | .mEq a b, tv, _ => EquationalEq E (a.eval tv) (b.eval tv)
  | .neg ψ, tv, iv => ¬ ψ.evalE E t tv iv
  | .and a b, tv, iv => a.evalE E t tv iv ∧ b.evalE E t tv iv
  | .or a b, tv, iv => a.evalE E t tv iv ∨ b.evalE E t tv iv
  | .imp a b, tv, iv => a.evalE E t tv iv → b.evalE E t tv iv
  | .allM s x ψ, tv, iv => ∀ y, s.ok y → ψ.evalE E t (tv.set x y) iv
  | .exM s x ψ, tv, iv => ∃ y, s.ok y ∧ ψ.evalE E t (tv.set x y) iv
  | .allT i ψ, tv, iv => ∀ k, ψ.evalE E t tv (iv.set i k)
  | .exT i ψ, tv, iv => ∃ k, ψ.evalE E t tv (iv.set i k)

end Tamalean.Spec
