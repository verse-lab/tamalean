module

public import Tamalean.Metatheory.Normalized.Semantics
public import Tamalean.Metatheory.ModuloE.QuotientSemantics

/-!
# No `K` fact below the textbook attacker

`K` (`GFact.K`) is the knowledge fact of the textbook attacker, the top layer
(`Tamalean/Metatheory/Textbook/`).  The split attacker of the layers below has `KU` and `KD` instead,
and the bridges map every `K` fact to a `KU` fact (`TextbookAttacker.toSplit`).  No rule of a
registry below the top concludes `K` (`GRuleRegistry.noKB`): this is proved once for every
registry the frontend builds (`GRuleRegistry.noKB_of_default`, from the split the frontend proves
of every model, `KnowledgeInvariant.ProtocolSplit.noKB`) and for the registry with a construction
rule for every destructor (`GRuleRegistry.noKB_withDestructorConstructions`).  An
instance of a conclusion pattern that is not `K` is no `K` fact, so the absence of `K` facts is an
invariant of such a registry's traces: no reachable state holds one, over normal forms
(`GRuleRegistry.noK_of_reachable`) and modulo the equations (`GRuleRegistry.qNoK_of_reachable`).
Tamarin's implementation has no fact `K` at all (`FactTag`,
`lib/theory/src/Theory/Model/Fact.hs`:137-148).

The checker's and the search's arms on a `K` fact are kept: they hold for every registry, so the
soundness theorems need no hypothesis about `K`.  None of them treats `K` as knowledge below the
top; the knowledge invariant fails a rule that concludes `K` (`InvariantCover.concCheck`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Over normal forms -/

@[simp] theorem GFact.isK_mapTerms (nrm : Sig.GTerm → Sig.GTerm) (f : GFact Sig) :
    (f.mapTerms nrm).isK = f.isK := by
  cases f <;> rfl

/-- A normalized instance of a fact pattern is `K` exactly when the pattern is. -/
@[simp] theorem GFactPattern.isK_evalT (T : GTheory Sig) (F : GFactPattern Sig)
    (ρ : Sig.TermValuation) : (F.evalT T ρ).isK = F.isK := by
  simp [GFactPattern.evalT, T.normFact_eq]

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A state holds no `K` fact.** -/
def GState.NoK (s : GState Sig) : Prop := ∀ f ∈ s, f.isK = false

theorem initialState_noK : (initialState : GState Sig).NoK := by
  rintro f (hf | hf) <;> simp at hf

/-- A step of a rule that concludes no `K` concludes no `K` fact. -/
theorem GStep.conclusion_noK {st : GStep Sig} (h : st.lawfulRule.rule.noKB = true) :
    ∀ f ∈ st.conclusion, f.isK = false := by
  intro f hf
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hf)
  simpa using List.all_eq_true.mp h F hF

/-- **One step keeps the absence of `K` facts**, for a registry none of whose rules concludes
`K`. -/
theorem GTransition.noK {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hK : registry.noKB = true)
    {s s' : GState Sig} {ra : GStep Sig} (h : GTransition registry s ra s') (hs : s.NoK) :
    s'.NoK := by
  cases h with
  | mk ra frame hmem _ _ _ =>
    have hc := GStep.conclusion_noK (List.all_eq_true.mp hK _ hmem)
    rintro f (hf | hf)
    · rcases Multiset.mem_add.mp hf with hf | hf
      · exact hs f (.inl (Multiset.mem_add.mpr (.inl hf)))
      · exact hc f (Multiset.mem_filter.mp hf).1
    · rcases Finset.mem_union.mp hf with hf | hf
      · exact hs f (.inr hf)
      · rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
        exact hc f hf.1

/-- Runs keep the absence of `K` facts. -/
theorem GSteps.noK {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hK : registry.noKB = true)
    {s₀ s : GState Sig} {dt : GDetailedTrace Sig} (h : GSteps registry s₀ dt s) (h₀ : s₀.NoK) :
    s.NoK := by
  induction h with
  | refl => exact h₀
  | ext _ hlast ih => exact hlast.noK hK ih

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A registry none of whose rules concludes `K` reaches no state with a `K` fact.** -/
theorem GRuleRegistry.noK_of_reachable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hK : registry.noKB = true) {s : GState Sig} {dt : GDetailedTrace Sig}
    (h : GSteps registry initialState dt s) : s.NoK :=
  h.noK hK initialState_noK

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Modulo the equations -/

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Facts equal modulo the equations are both `K` or both not. -/
theorem GFact.EqModE.isK_eq {E : Equations Sig.toGTermSignature} {f g : GFact Sig}
    (h : GFact.EqModE E f g) : f.isK = g.isK := by
  cases h <;> rfl

/-- Whether a fact class is the class of a `K` fact. -/
def QFact.isK {E : Equations Sig.toGTermSignature} : QFact E → Bool :=
  Quot.lift GFact.isK fun _ _ h => GFact.EqModE.isK_eq h

@[simp] theorem QFact.isK_mk {E : Equations Sig.toGTermSignature} (f : GFact Sig) :
    QFact.isK (Quot.mk (GFact.EqModE E) f) = f.isK := rfl

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A state modulo the equations holds no `K` fact.** -/
def QState.NoK {E : Equations Sig.toGTermSignature} (s : QState E) : Prop :=
  (∀ f ∈ s.linear, f.isK = false) ∧ ∀ f ∈ s.persistent, f.isK = false

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem qInitialState_noK {E : Equations Sig.toGTermSignature} :
    (qInitialState (Sig := Sig) E).NoK :=
  ⟨fun f hf => by simp [qInitialState] at hf, fun f hf => by simp [qInitialState] at hf⟩

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A step of a rule that concludes no `K` concludes no `K` fact class. -/
theorem QStep.conclusion_noK {E : Equations Sig.toGTermSignature} {st : QStep Sig}
    (h : st.lawfulRule.rule.noKB = true) : ∀ f ∈ st.conclusion E, f.isK = false := by
  intro f hf
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hf)
  simpa using List.all_eq_true.mp h F hF

/-- One step modulo the equations keeps the absence of `K` facts. -/
theorem QTransition.noK {rules : List (GLawfulProtocolRule Sig)}
    {E : Equations Sig.toGTermSignature} (hK : rules.all (·.rule.noKB) = true)
    {s s' : QState E} {ra : QStep Sig} (h : QTransition rules E s ra s') (hs : s.NoK) :
    s'.NoK := by
  cases h with
  | mk ra frame hmem _ _ =>
    have hc := QStep.conclusion_noK (E := E) (List.all_eq_true.mp hK _ hmem)
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · rcases Multiset.mem_add.mp hf with hf | hf
      · exact hs.1 f (Multiset.mem_add.mpr (.inl hf))
      · exact hc f (Multiset.mem_filter.mp hf).1
    · rcases hf with hf | hf
      · exact hs.2 f hf
      · exact hc f hf.1

/-- Runs modulo the equations keep the absence of `K` facts. -/
theorem QSteps.noK {rules : List (GLawfulProtocolRule Sig)}
    {E : Equations Sig.toGTermSignature} (hK : rules.all (·.rule.noKB) = true)
    {s₀ s : QState E} {dt : QTrace Sig} (h : QSteps rules E s₀ dt s) (h₀ : s₀.NoK) :
    s.NoK := by
  induction h with
  | refl => exact h₀
  | ext _ hlast ih => exact hlast.noK hK ih

end Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A registry none of whose rules concludes `K` reaches no state with a `K` fact modulo the
equations.** -/
theorem GRuleRegistry.qNoK_of_reachable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {E : Equations Sig.toGTermSignature} (hK : registry.noKB = true) {s : QState E}
    {dt : QTrace Sig} (h : QSteps registry.rules E (qInitialState E) dt s) : s.NoK :=
  h.noK hK qInitialState_noK

end Tamalean.Engine
