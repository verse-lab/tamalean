module

public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Set.Basic
public import Tamalean.Engine.Syntax.Rule
public import Tamalean.Engine.Syntax.Formula
import Tamalean.Metatheory.ModuloE.EquationsSound
public import Tamalean.Engine.ModuloE.Equations
public import Tamalean.Spec.Traces

/-!
# The protocol semantics modulo an equational theory, with no normalizer in it

`Semantics.lean` gives a protocol its meaning *through a normalizer*: every fact a step
produces is `T.normFact` of the rule instance, and message equality is equality of normal
forms.  That is the semantics the checker computes with, and it is the right one to compute
with.  As a *definition of what a theorem means* it has a gap: it mentions no equational
theory at all.  Until the normalizer is shown faithful to some `E`, a theorem proved
against it is a theorem about that normalizer, not about the protocol modulo `E`.

This module states the meaning directly in terms of the equations `E`, and nothing else:

* terms, facts and actions are taken up to `E`-equality.  `QTerm E`, `QFact E` and
  `QAction E` are quotients by the congruence closure `EquationalEq E`; two facts (actions)
  are identified when they have the same head and pairwise `E`-equal arguments;
* a state (`QState E`) holds a multiset of linear fact classes and a *set* of persistent
  ones.  It is a `Set`, not a `Finset`: a `Finset` needs decidable `E`-equality, and that is
  exactly a normalizer;
* a step (`QStep`) is a registered rule and a *raw* valuation.  Its premises, label and
  conclusions are the classes of the rule's patterns under the valuation, and its side
  conditions are read modulo `E`: `isFresh p` holds when the class of `p` contains a fresh
  name (`isConst p` likewise with a public constant);
* transitions (`QTransition`), runs (`QSteps`), traces (`QTraces`), the freshness
  discipline (`QTrace.FreshUniqueE`) and the trace-formula interpreter
  (`TraceFormula.evalE`, `HoldsE`, `SatE`) mirror `Semantics.lean` and `TraceFormula.lean`
  one for one.  In formulas an action atom is class membership in a label, `mEq` is
  `EquationalEq E`, and message quantifiers range over raw terms of the right sort.

`QuotientTransfer.lean` proves that this semantics coincides with the normalized one
whenever the normalizer is faithful, `IsNormalizingFor E T.normTerm`.  So the statement
`TraceFormula.HoldsE rules E φ` ("φ holds of the protocol modulo `E`") is reached from the
checker's `TraceFormula.Holds` only through a faithfulness proof, never from a normalizer
alone.

This module is a specification, not a procedure: nothing in it is meant to be run, and
`E`-equality is not assumed decidable.  (The recursions are structural all the same.)

**One inherited difference from Tamarin.**  Time quantifiers (`allT`, `exT`) range over all
of `Nat`, exactly as in `TraceFormula.eval`/`evalT`, not over the trace's positions.  An
*unguarded* formula such as `Ex #i. True` therefore holds on the empty trace here but not
in Tamarin.  Tamarin rejects unguarded formulas, and in a guarded one every quantified
timepoint is pinned by an action atom (which forces `#i < length`), so the two readings
agree on the formulas Tamarin accepts.  Bounding the quantifiers would have to change
`TraceFormula.lean` as well, so it is left for a separate change.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Engine
variable {TSig : GTermSignature} {E : Equations TSig}

/-! ## `E`-equality on argument lists -/

/-- Two maps over one list are pointwise `E`-equal when they agree modulo `E` on each
element. -/
theorem EquationalEqList.ofMap {α : Type _} (f g : α → GTerm TSig) :
    ∀ (l : List α), (∀ x ∈ l, EquationalEq E (f x) (g x)) →
      EquationalEqList E (l.map f) (l.map g)
  | [], _ => .nil
  | x :: xs, h =>
      .cons (h x (List.mem_cons_self ..))
        (ofMap f g xs fun y hy => h y (List.mem_cons_of_mem _ hy))

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

/-! ## Terms modulo `E` -/

section Terms

variable {TSig : GTermSignature}

/-- `E`-equality of terms, as a setoid. -/
@[no_expose] def termSetoid (E : Equations TSig) : Setoid (GTerm TSig) where
  r := EquationalEq E
  iseqv := ⟨EquationalEq.refl, EquationalEq.symm, EquationalEq.trans⟩

/-- Terms modulo `E`: the `E`-equivalence classes. -/
abbrev QTerm (E : Equations TSig) : Type := Quotient (termSetoid E)

variable {E : Equations TSig}

theorem QTerm.mk_eq_mk_iff {s t : GTerm TSig} :
    (Quotient.mk (termSetoid E) s) = Quotient.mk (termSetoid E) t ↔ EquationalEq E s t :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

end Terms
end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
section Terms
variable {TSig : GTermSignature}
variable {E : Equations TSig}

/-- Pattern evaluation is a congruence: valuations that agree modulo `E` evaluate every
pattern to `E`-equal terms. -/
theorem GTermPattern.eval_equationalEq {tv₁ tv₂ : TermValuation TSig}
    (h : ∀ x, EquationalEq E (tv₁ x) (tv₂ x)) :
    ∀ p : GTermPattern TSig, EquationalEq E (p.eval tv₁) (p.eval tv₂) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => exact h id
  | fresh n => exact .refl _
  | const c => exact .refl _
  | func f args ih =>
      rw [GTermPattern.eval_func, GTermPattern.eval_func]
      exact .congr (EquationalEqList.ofMap _ _ args ih)

/-- Updating two `E`-equal valuations at one variable with `E`-equal terms keeps them
`E`-equal. -/
theorem TermValuation.set_equationalEq {Sig : GProtocolSignature}
    {E : Equations Sig.toGTermSignature} {tv₁ tv₂ : Sig.TermValuation}
    (h : ∀ y, EquationalEq E (tv₁ y) (tv₂ y)) (x : TermMetaId)
    {t₁ t₂ : Sig.GTerm} (ht : EquationalEq E t₁ t₂) :
    ∀ y, EquationalEq E (tv₁.set x t₁ y) (tv₂.set x t₂ y) := by
  intro y
  unfold TermValuation.set
  split
  · exact ht
  · exact h y

end Terms
end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature}

/-- Facts up to `E`, as a setoid. -/
def factSetoid (E : Equations Sig.toGTermSignature) : Setoid (GFact Sig) where
  r := GFact.EqModE E
  iseqv := ⟨GFact.EqModE.refl, GFact.EqModE.symm, GFact.EqModE.trans⟩

/-- Actions up to `E`, as a setoid. -/
def actionSetoid (E : Equations Sig.toGTermSignature) : Setoid (GAction Sig) where
  r := GAction.EqModE E
  iseqv := ⟨GAction.EqModE.refl, GAction.EqModE.symm, GAction.EqModE.trans⟩

/-! ## Facts and actions modulo `E`: same head, pairwise `E`-equal arguments -/

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature}

section Classes

variable {E : Equations Sig.toGTermSignature}

theorem QFact.mk_eq_mk_iff {f g : GFact Sig} :
    (Quot.mk (GFact.EqModE E) f) = Quot.mk (GFact.EqModE E) g ↔ GFact.EqModE E f g :=
  ⟨fun h => Quotient.exact (s := factSetoid E) h, fun h => Quot.sound h⟩

theorem QAction.mk_eq_mk_iff {a b : GAction Sig} :
    (Quot.mk (GAction.EqModE E) a) = Quot.mk (GAction.EqModE E) b ↔
      GAction.EqModE E a b :=
  ⟨fun h => Quotient.exact (s := actionSetoid E) h, fun h => Quot.sound h⟩

@[simp] theorem QFact.isPersistent_mk (f : GFact Sig) :
    QFact.isPersistent (Quot.mk (GFact.EqModE E) f) = f.isPersistent := rfl

/-- Fact-pattern evaluation respects `E`: valuations that agree modulo `E` give
`E`-equal facts. -/
theorem GFactPattern.eval_eqModE {tv₁ tv₂ : Sig.TermValuation}
    (h : ∀ x, EquationalEq E (tv₁ x) (tv₂ x)) (F : GFactPattern Sig) :
    GFact.EqModE E (F.eval tv₁) (F.eval tv₂) := by
  cases F with
  | In p => exact .In (GTermPattern.eval_equationalEq h p)
  | Out p => exact .Out (GTermPattern.eval_equationalEq h p)
  | Fr p => exact .Fr (GTermPattern.eval_equationalEq h p)
  | KD p => exact .KD (GTermPattern.eval_equationalEq h p)
  | KU p => exact .KU (GTermPattern.eval_equationalEq h p)
  | K p => exact .K (GTermPattern.eval_equationalEq h p)
  | ProtoFact f args =>
      exact .ProtoFact f
        (EquationalEqList.ofMap _ _ args fun p _ => GTermPattern.eval_equationalEq h p)

/-- Action-pattern evaluation respects `E`. -/
theorem GActionPattern.eval_eqModE {tv₁ tv₂ : Sig.TermValuation}
    (h : ∀ x, EquationalEq E (tv₁ x) (tv₂ x)) (A : GActionPattern Sig) :
    GAction.EqModE E (A.eval tv₁) (A.eval tv₂) := by
  cases A with
  | Fresh p => exact .Fresh (GTermPattern.eval_equationalEq h p)
  | K p => exact .K (GTermPattern.eval_equationalEq h p)
  | KU p => exact .KU (GTermPattern.eval_equationalEq h p)
  | ProtoAction a args =>
      exact .ProtoAction a
        (EquationalEqList.ofMap _ _ args fun p _ => GTermPattern.eval_equationalEq h p)

end Classes

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature}

/-! ## Transitions, runs, traces -/

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature}

/-- `QTransition.mk` with the two states given, and their shapes as equations. -/
theorem QTransition.mk' {rules : List (GLawfulProtocolRule Sig)}
    {E : Equations Sig.toGTermSignature} (ra : QStep Sig) (frame : QState E)
    (hmem : ra.lawfulRule ∈ rules) (hside : ra.sideConditionsHold E)
    (hpers : qFilterPersistent (ra.premise E) ⊆ frame.persistent) {s s' : QState E}
    (hpre : s = ⟨frame.linear + qFilterLinear (ra.premise E), frame.persistent⟩)
    (hpost : s' = ⟨frame.linear + qFilterLinear (ra.conclusion E),
        frame.persistent ∪ qFilterPersistent (ra.conclusion E)⟩) :
    QTransition rules E s ra s' := by
  subst hpre hpost
  exact .mk ra frame hmem hside hpers

/-- The freshness discipline, read with two representatives: `Fresh` actions whose
arguments are `E`-equal occur at one index. -/
theorem QTrace.freshUniqueE_iff {E : Equations Sig.toGTermSignature}
    {dt : QTrace Sig} :
    dt.FreshUniqueE E ↔
      ∀ (t t' : Sig.GTerm) (i j : Nat), EquationalEq E t t' →
        dt.actionAtIdx E (Quot.mk (GAction.EqModE E) (.Fresh t)) i →
        dt.actionAtIdx E (Quot.mk (GAction.EqModE E) (.Fresh t')) j → i = j := by
  constructor
  · intro h t t' i j htt' hi hj
    have hcls : Quot.mk (GAction.EqModE E) (GAction.Fresh t') =
        Quot.mk (GAction.EqModE E) (.Fresh t) :=
      Quot.sound (GAction.EqModE.Fresh htt'.symm)
    rw [hcls] at hj
    exact h t i j hi hj
  · intro h t i j hi hj
    exact h t t i j (.refl t) hi hj

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature}

/-- Properties over all traces modulo `E`, relative to validity. -/
@[no_expose] def forallTracesE (rules : List (GLawfulProtocolRule Sig)) (E : Equations Sig.toGTermSignature)
    (P : QTrace Sig → Prop) : Prop :=
  ∀ dt, QTraces rules E dt → dt.FreshUniqueE E → P dt

/-- Existential trace properties modulo `E` need a valid witness. -/
def existsTraceE (rules : List (GLawfulProtocolRule Sig)) (E : Equations Sig.toGTermSignature)
    (P : QTrace Sig → Prop) : Prop :=
  ∃ dt, QTraces rules E dt ∧ dt.FreshUniqueE E ∧ P dt

/-! ## Trace formulas modulo `E` -/

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature}

/-- `all-traces φ` modulo `E`. -/
def TraceFormula.HoldsE (rules : List (GLawfulProtocolRule Sig))
    (E : Equations Sig.toGTermSignature) (φ : TraceFormula Sig) : Prop :=
  ∀ dt, QTraces rules E dt → dt.FreshUniqueE E →
    φ.evalE E dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

/-- `exists-trace φ` modulo `E`. -/
def TraceFormula.SatE (rules : List (GLawfulProtocolRule Sig))
    (E : Equations Sig.toGTermSignature) (φ : TraceFormula Sig) : Prop :=
  ∃ dt, QTraces rules E dt ∧ dt.FreshUniqueE E ∧
    φ.evalE E dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

theorem TraceFormula.holdsE_iff_forallTracesE {rules : List (GLawfulProtocolRule Sig)}
    {E : Equations Sig.toGTermSignature} {φ : TraceFormula Sig} :
    φ.HoldsE rules E ↔
      forallTracesE rules E (φ.evalE E · (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) :=
  Iff.rfl

theorem TraceFormula.satE_iff_existsTraceE {rules : List (GLawfulProtocolRule Sig)}
    {E : Equations Sig.toGTermSignature} {φ : TraceFormula Sig} :
    φ.SatE rules E ↔
      existsTraceE rules E (φ.evalE E · (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) :=
  Iff.rfl

/-- A satisfiable negation refutes an all-traces claim — the modulo-`E` twin of
`TraceFormula.not_Holds_of_Sat_neg`. -/
theorem TraceFormula.not_HoldsE_of_SatE_neg {rules : List (GLawfulProtocolRule Sig)}
    {E : Equations Sig.toGTermSignature} {φ : TraceFormula Sig}
    (h : (φ.neg).SatE rules E) : ¬ φ.HoldsE rules E := by
  obtain ⟨dt, htr, hvalid, hne⟩ := h
  intro hall
  exact hne (hall dt htr hvalid)

/-- **Representatives do not matter.**  Evaluation modulo `E` depends on the message
valuation only up to `E`. -/
theorem TraceFormula.evalE_congr {E : Equations Sig.toGTermSignature}
    (dt : QTrace Sig) (φ : TraceFormula Sig) :
    ∀ {tv₁ tv₂ : Sig.TermValuation} (iv : TimeValuation),
      (∀ x, EquationalEq E (tv₁ x) (tv₂ x)) →
      (φ.evalE E dt tv₁ iv ↔ φ.evalE E dt tv₂ iv) := by
  induction φ with
  | tt | ff | tLt _ _ | tEq _ _ => intro _ _ _ _; exact Iff.rfl
  | action F i =>
      intro tv₁ tv₂ iv h
      simp only [TraceFormula.evalE]
      rw [Quot.sound (GActionPattern.eval_eqModE h F)]
  | mEq a b =>
      intro tv₁ tv₂ iv h
      simp only [TraceFormula.evalE]
      have ha := GTermPattern.eval_equationalEq h a
      have hb := GTermPattern.eval_equationalEq h b
      exact ⟨fun hab => ha.symm.trans (hab.trans hb),
        fun hab => ha.trans (hab.trans hb.symm)⟩
  | neg φ ih =>
      intro tv₁ tv₂ iv h
      exact not_congr (ih iv h)
  | and a b iha ihb =>
      intro tv₁ tv₂ iv h
      exact and_congr (iha iv h) (ihb iv h)
  | or a b iha ihb =>
      intro tv₁ tv₂ iv h
      exact or_congr (iha iv h) (ihb iv h)
  | imp a b iha ihb =>
      intro tv₁ tv₂ iv h
      exact imp_congr (iha iv h) (ihb iv h)
  | allM s x ψ ih =>
      intro tv₁ tv₂ iv h
      exact forall_congr' fun t => imp_congr_right fun _ =>
        ih iv (TermValuation.set_equationalEq h x (.refl t))
  | exM s x ψ ih =>
      intro tv₁ tv₂ iv h
      exact exists_congr fun t => and_congr_right fun _ =>
        ih iv (TermValuation.set_equationalEq h x (.refl t))
  | allT i ψ ih =>
      intro tv₁ tv₂ iv h
      exact forall_congr' fun k => ih (iv.set i k) h
  | exT i ψ ih =>
      intro tv₁ tv₂ iv h
      exact exists_congr fun k => ih (iv.set i k) h

end Tamalean.Spec
