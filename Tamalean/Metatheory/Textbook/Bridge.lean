module

public import Tamalean.Metatheory.Textbook.Unions
public import Tamalean.Metatheory.Textbook.DestructorConstructions.Bridge
public import Tamalean.Metatheory.NonRedundant.Restrictions
import Tamalean.Metatheory.NonRedundant.TraceSurgery

/-!
# The bridge between the textbook attacker and the split attacker with destructor constructions

The textbook registry (`GRuleRegistry.textbook`) and the registry with destructor constructions
(`GRuleRegistry.withDestructorConstructions`) have the same lemmas, for every formula that
mentions no `KU` action, guards its time quantifiers and is closed (`TraceFormula.bridgeableB`):

* **a lemma over every trace holds against the one exactly when it holds against the other**
  (`TraceFormula.holds_textbook_iff`, `ModuloTheory.holds_textbook_iff`), and
* **an exists-trace lemma has a witness against the one exactly when it has one against the
  other** (`TraceFormula.sat_textbook_iff`, `ModuloTheory.sat_textbook_iff`);

and the same under restrictions (`ModuloTheory.holdsUnder_textbook_iff`,
`ModuloTheory.satUnder_textbook_iff`).  For the formulas the bridge of the split attacker with
destructor constructions covers (`TraceFormula.stuckInvariantB`), the chain goes on to the
registry's attacker, the one the prover searches (`ModuloTheory.holds_textbook_iff_registry`,
`ModuloTheory.sat_textbook_iff_registry`).

The proof puts the two simulations together (`Simulation.lean`, and `Unions.lean` for a model over
a union, which has to meet the union laws, `TextbookAttacker.UnionLaws`): each side's traces are
matched by traces of the other with the same labels once `KU` actions and silent steps are dropped
(`GDetailedTrace.kuFreeLabels`), and such a formula, as well as fresh-name uniqueness, reads only
those labels (`TraceFormula.corresponds_of_kuFreeLabels`, `TraceFormula.evalT_congr_kuFreeLabels`,
`GDetailedTrace.freshUnique_iff_kuFreeLabels`).

The class keeps each of its clauses for a reason.  A formula with a `KU` action tells the two apart:
`Ex #i. KU('a') @ #i` holds on a trace of the registry with destructor constructions (`pub` logs
`KU('a')`) and on none of the textbook registry, which logs no `KU`.  An unguarded time quantifier
can count the steps a simulation adds or drops.  A model has to meet `TextbookAttacker.okB`, decided
once per model (`Requirements.lean`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The bridge, over normalized traces -/

namespace TraceFormula

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry]
  {E : Equations Sig.toGTermSignature} {φ : TraceFormula Sig}

/-- **Traces with the same labels once `KU` actions and silent steps are dropped correspond** for
a bridgeable formula (Lemma 19), over the same carrier. -/
theorem corresponds_of_kuFreeLabels {registry registry' : GRuleRegistry Sig}
    [RegistryCarrier registry] [RegistryCarrier registry'] (hb : φ.bridgeableB = true)
    (hsim : ∀ {dt}, registry.DetailedTraces dt →
      ∃ dt', registry'.DetailedTraces dt' ∧ dt'.kuFreeLabels = dt.kuFreeLabels)
    (hT : registry'.theory = registry.theory := by rfl) :
    φ.Corresponds registry registry' := fun _ htr hfu =>
  let ⟨dt', htr', hlab⟩ := hsim htr
  ⟨dt', htr', GDetailedTrace.freshUnique_of_kuFreeLabels hlab hfu,
    by rw [hT]; exact (evalT_congr_kuFreeLabels hb hlab _ _ _).symm⟩

/-- **A bridgeable lemma that holds against the textbook attacker holds against the split attacker
with destructor constructions**, for every model that meets the requirement, over a union too. -/
theorem holds_of_holds_textbook (hok : TextbookAttacker.Ok registry E)
    (hE : IsNormalizingFor E registry.theory.normTerm) (hb : φ.bridgeableB = true)
    (h : φ.Holds registry.textbook) : φ.Holds registry.withDestructorConstructions :=
  (corresponds_of_kuFreeLabels hb (TextbookAttacker.simulate_full hok hE)).holds h

/-- **The bridge for lemmas over every trace**: a bridgeable lemma holds against the textbook
attacker exactly when it holds against the split attacker with destructor constructions. -/
theorem holds_textbook_iff (hok : TextbookAttacker.Ok registry E)
    (hu : TextbookAttacker.UnionLaws registry)
    (hE : IsNormalizingFor E registry.theory.normTerm) (hb : φ.bridgeableB = true) :
    φ.Holds registry.textbook ↔ φ.Holds registry.withDestructorConstructions :=
  Corresponds.holds_iff
    (corresponds_of_kuFreeLabels hb (TextbookAttacker.simulate_textbook_of_laws hok hu))
    (corresponds_of_kuFreeLabels hb (TextbookAttacker.simulate_full hok hE))

/-- **The bridge for exists-trace lemmas**: a bridgeable formula has a witness against the textbook
attacker exactly when it has one against the split attacker with destructor constructions. -/
theorem sat_textbook_iff (hok : TextbookAttacker.Ok registry E)
    (hu : TextbookAttacker.UnionLaws registry)
    (hE : IsNormalizingFor E registry.theory.normTerm) (hb : φ.bridgeableB = true) :
    φ.Sat registry.textbook ↔ φ.Sat registry.withDestructorConstructions :=
  Corresponds.sat_iff
    (corresponds_of_kuFreeLabels hb (TextbookAttacker.simulate_textbook_of_laws hok hu))
    (corresponds_of_kuFreeLabels hb (TextbookAttacker.simulate_full hok hE))

end TraceFormula

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The bridge, modulo the equations -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace ModuloTheory

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [M : ModuloTheory registry]
    [LawfulCarrier registry] {φ : TraceFormula Sig}

/-- **A bridgeable lemma that holds against the textbook attacker holds against the split attacker
with destructor constructions, modulo the registry's equations**, over a union too. -/
theorem holds_of_holds_textbook (hok : TextbookAttacker.okB registry (equations registry) = true)
    (hb : φ.bridgeableB = true) (h : Holds registry.textbook φ) :
    Holds registry.withDestructorConstructions φ :=
  (holds_iff registry.withDestructorConstructions φ).mpr
    (TraceFormula.holds_of_holds_textbook (TextbookAttacker.ok_of_okB hok)
      (LawfulCarrier.normalizing (registry := registry)) hb ((holds_iff registry.textbook φ).mp h))

/-- **The bridge for lemmas over every trace, modulo the registry's equations.** -/
theorem holds_textbook_iff (hok : TextbookAttacker.okB registry (equations registry) = true)
    (hu : TextbookAttacker.UnionLaws registry) (hb : φ.bridgeableB = true) :
    Holds registry.textbook φ ↔ Holds registry.withDestructorConstructions φ :=
  (holds_iff registry.textbook φ).trans
    ((TraceFormula.holds_textbook_iff (TextbookAttacker.ok_of_okB hok) hu
      (LawfulCarrier.normalizing (registry := registry)) hb).trans
      (holds_iff registry.withDestructorConstructions φ).symm)

/-- **The bridge for exists-trace lemmas, modulo the registry's equations.** -/
theorem sat_textbook_iff (hok : TextbookAttacker.okB registry (equations registry) = true)
    (hu : TextbookAttacker.UnionLaws registry) (hb : φ.bridgeableB = true) :
    Sat registry.textbook φ ↔ Sat registry.withDestructorConstructions φ :=
  (sat_iff registry.textbook φ).trans
    ((TraceFormula.sat_textbook_iff (TextbookAttacker.ok_of_okB hok) hu
      (LawfulCarrier.normalizing (registry := registry)) hb).trans
      (sat_iff registry.withDestructorConstructions φ).symm)

/-- **The bridge for lemmas over every trace, under restrictions.** -/
theorem holdsUnder_textbook_iff (hok : TextbookAttacker.okB registry (equations registry) = true)
    (hu : TextbookAttacker.UnionLaws registry)
    (Rs : List (TraceFormula Sig)) (hb : (φ.restricted Rs).bridgeableB = true) :
    HoldsUnder registry.textbook Rs φ ↔ HoldsUnder registry.withDestructorConstructions Rs φ :=
  (holdsUnder_iff Rs φ).trans ((holds_textbook_iff hok hu hb).trans (holdsUnder_iff Rs φ).symm)

/-- **The bridge for exists-trace lemmas, under restrictions.** -/
theorem satUnder_textbook_iff (hok : TextbookAttacker.okB registry (equations registry) = true)
    (hu : TextbookAttacker.UnionLaws registry)
    (Rs : List (TraceFormula Sig)) (hb : (φ.admitted Rs).bridgeableB = true) :
    SatUnder registry.textbook Rs φ ↔ SatUnder registry.withDestructorConstructions Rs φ :=
  (satUnder_iff Rs φ).trans ((sat_textbook_iff hok hu hb).trans (satUnder_iff Rs φ).symm)

/-! ## From the textbook attacker to the registry's -/

/-- A stuck-invariant formula is bridgeable. -/
theorem _root_.Tamalean.Spec.TraceFormula.bridgeableB_of_stuckInvariantB
    (hφ : φ.stuckInvariantB = true) : φ.bridgeableB = true := by
  simp only [TraceFormula.stuckInvariantB, Bool.and_eq_true] at hφ
  exact hφ.1.1

/-- **A stuck-invariant lemma holds against the textbook attacker exactly when it holds against the
registry's attacker**, the one the prover searches: the textbook bridge followed by the way back
from the registry with destructor constructions
(`ModuloTheory.holds_withDestructorConstructions_iff`).
-/
theorem holds_textbook_iff_registry
    (hok : TextbookAttacker.okB registry (equations registry) = true)
    (hu : TextbookAttacker.UnionLaws registry)
    (hr : DestructorConstructions.Requirements registry) (hφ : φ.stuckInvariantB = true) :
    Holds registry.textbook φ ↔ Holds registry φ :=
  (holds_textbook_iff hok hu (TraceFormula.bridgeableB_of_stuckInvariantB hφ)).trans
    (holds_withDestructorConstructions_iff hr hφ)

/-- **A stuck-invariant formula has a witness against the textbook attacker exactly when it has
one against the registry's attacker.** -/
theorem sat_textbook_iff_registry
    (hok : TextbookAttacker.okB registry (equations registry) = true)
    (hu : TextbookAttacker.UnionLaws registry)
    (hr : DestructorConstructions.Requirements registry) (hφ : φ.stuckInvariantB = true) :
    Sat registry.textbook φ ↔ Sat registry φ :=
  (sat_textbook_iff hok hu (TraceFormula.bridgeableB_of_stuckInvariantB hφ)).trans
    (sat_withDestructorConstructions_iff hr hφ)

end ModuloTheory

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]


/-! ## Why the class has no `KU` action

The textbook attacker logs no `KU` action, and the `pub` of the split attacker with destructor
constructions does: the formula `Ex #i. KU(c) @ #i` has a witness against the split attacker with
destructor constructions and none against the textbook attacker
(`ModuloTheory.sat_kuFormula_textbook_ne`), for every model that meets the requirements. -/

namespace TextbookAttacker

open Tamalean.Spec.TextbookAttacker
open Tamalean.Metatheory.DeconstructionFirst Tamalean.Engine.DeconstructionFirst

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry]

/-- An action pattern other than a `KU` pattern evaluates to no `KU` action. -/
theorem evalT_ne_KU {A : GActionPattern Sig} (hA : ∀ p, A ≠ .KU p) {T : GTheory Sig}
    {v : Sig.TermValuation} (t : Sig.GTerm) : A.evalT T v ≠ .KU t := by
  cases A <;> simp_all [GActionPattern.evalT, T.normAction_eq, GAction.eval,
    GAction.mapTerms]

/-- No rule of the textbook registry has a `KU` action pattern under the union laws: the textbook
attacker's rules log none, a theory's rule that takes a union apart none, and a protocol rule only
protocol actions. -/
theorem actions_not_KU (hu : UnionLaws registry) {lr : GLawfulProtocolRule Sig}
    (hmem : lr ∈ registry.textbook.rules) : ∀ A ∈ lr.rule.actions, ∀ p, A ≠ .KU p := by
  rcases registry.mem_textbook.mp hmem with h | h | ⟨-, hr⟩
  · rcases (mem_baseRules Sig).mp h with rfl | rfl | rfl | rfl | rfl | ⟨f, rfl⟩ <;>
      simp [TextbookAttacker.fr, recv, send, pub, fresh, apply, applyRule]
  · obtain ⟨u, hu⟩ := hu.takesApart h
    obtain ⟨-, -, -, -, ha, -⟩ := takeApart_shape hu
    simp [ha]
  · intro A hA p hAp
    have h := GProtocolRule.actionsProtocolOnly_of_valid (hr ▸ lr.valid)
    simp only [GProtocolRule.actionsProtocolOnly, List.all_eq_true] at h
    have := h A hA
    subst hAp
    simp at this

/-- **No step of a run of the textbook registry logs a `KU` action**, under the union laws. -/
theorem not_KU_of_steps (hu : UnionLaws registry) {s s' : GState Sig} {dt : GDetailedTrace Sig}
    (h : GSteps registry.textbook s dt s') : ∀ st ∈ dt, ∀ t, GAction.KU t ∉ st.label := by
  induction h with
  | refl => simp
  | ext _ hlast ih =>
      intro st hst t hl
      rcases List.mem_append.mp hst with hst | hst
      · exact ih st hst t hl
      · rw [List.mem_singleton.mp hst] at hl
        obtain ⟨A, hA, hAt⟩ := GStep.mem_label.mp hl
        exact evalT_ne_KU (actions_not_KU hu hlast.rule_mem A hA) t hAt

/-- The formula `Ex #i. KU(c) @ #i`: the attacker's knowledge of the public name `c` is
logged. -/
@[expose] def kuFormula (c : String) : TraceFormula Sig := .exT ⟨0⟩ (.action (.KU (.const c)) ⟨0⟩)

/-- **The formula has no witness against the textbook attacker**, under the union laws. -/
theorem not_sat_kuFormula_textbook (hu : UnionLaws registry) (c : String) :
    ¬ (kuFormula (Sig := Sig) c).Sat registry.textbook := by
  rintro ⟨dt, ⟨s, hs⟩, -, k, hlt, ha⟩
  simp only [TimeValuation.set, ↓reduceIte] at hlt ha
  exact not_KU_of_steps hu hs _ (List.getElem_mem hlt) _ (by rwa [evalT_actKU'] at ha)

omit [ModuloTheory registry] [LawfulCarrier registry] in
/-- **The formula has a witness against the split attacker with destructor constructions**: its
`pub` step. -/
theorem sat_kuFormula_withDestructorConstructions (hpub : AttackerRules.pub Sig ∈ registry.rules)
    {c : String} (hc : registry.theory.normTerm (.const c) = .const c) :
    (kuFormula (Sig := Sig) c).Sat registry.withDestructorConstructions := by
  let st : GStep Sig := ⟨AttackerRules.pub Sig, fun _ => .const c, registry.theory⟩
  have ht : GTransition registry.withDestructorConstructions initialState st
      ⟨filterLinear st.conclusion, filterPersistent st.conclusion⟩ :=
    GTransition.mk' st initialState (registry.mem_withDestructorConstructions hpub) rfl
      (by
        intro c' hc'
        simp only [st, AttackerRules.pub, List.mem_cons, List.not_mem_nil, or_false] at hc'
        subst hc'
        simp [st, GTermCondition.evalT, GTermPattern.x, hc, GTerm.IsConst])
      (by simp [st, GStep.premise, AttackerRules.pub, filterPersistent])
      (by simp [st, GStep.premise, AttackerRules.pub, filterLinear])
      (by simp)
  refine ⟨[st], ⟨_, GSteps.single ht⟩, ?_, 0, ?_⟩
  · rintro t i j ⟨hi, -⟩ ⟨hj, -⟩
    simp only [List.length_singleton] at hi hj
    omega
  · refine ⟨by simp [TimeValuation.set], ?_⟩
    simp [TimeValuation.set, st, GStep.label, AttackerRules.pub, evalT_actKU', GTermPattern.x]

end TextbookAttacker

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The bridge fails for a formula with a `KU` action**: `Ex #i. KU(c) @ #i` has a witness against
the split attacker with destructor constructions and none against the textbook attacker, for every
model that meets the requirements. -/
theorem ModuloTheory.sat_kuFormula_textbook_ne {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    [M : ModuloTheory registry] [LawfulCarrier registry] {E : Equations Sig.toGTermSignature}
    (hok : TextbookAttacker.Ok registry E) (hu : TextbookAttacker.UnionLaws registry)
    (c : String) :
    ¬ (ModuloTheory.Sat registry.textbook (TextbookAttacker.kuFormula c) ↔
      ModuloTheory.Sat registry.withDestructorConstructions (TextbookAttacker.kuFormula c)) := by
  rw [ModuloTheory.sat_iff, ModuloTheory.sat_iff]
  intro h
  exact TextbookAttacker.not_sat_kuFormula_textbook hu c
    (h.mpr (TextbookAttacker.sat_kuFormula_withDestructorConstructions hok.pub
      (LawfulCarrier.const_fixed (registry := registry) c)))

end Tamalean.Engine
