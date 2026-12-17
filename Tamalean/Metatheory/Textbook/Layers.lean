module

public import Tamalean.Metatheory.Textbook.Bridge
public import Tamalean.Metatheory.Proof.Checker.LemmaReuseSound
public import Tamalean.Metatheory.Textbook.DestructorConstructions.Inclusion
import Tamalean.Metatheory.NonRedundant.TraceSurgery

/-!
# The bridges from the textbook attacker to the layers the prover searches

A lemma stated against the textbook attacker (`ModuloTheory.Holds registry.textbook φ`) is a lemma
of the split attacker over normalized traces (`φ.Holds registry`), the layer the plans refute, and
of its non-redundant traces, for every formula whose value a stuck term cannot change
(`TraceFormula.stuckInvariantB`, decided by the kernel), on every model that meets the
requirements of the steps in between:

* **top ↔ middle**: `TextbookAttacker.holds_iff` (and `sat_iff`, `holdsUnder_iff`,
  `satUnder_iff`, and over normalized traces `holdsNormalized_iff`, `satNormalized_iff`);
* **top ↔ bottom**: `TextbookAttacker.holds_iff_nonRedundant`, for any redundancy criteria.

Each is a composition: the textbook attacker modulo the equations and over normalized traces
(`ModuloTheory.holds_iff`); the textbook attacker and the split attacker with a construction rule
for every destructor, which have the same traces once `KU` actions and silent steps are dropped
(`TraceFormula.holds_textbook_iff`, `Simulation.lean`, `Unions.lean`); that registry and the split
attacker, whose traces differ only in stuck terms, swapped with stand-ins
(`TraceFormula.holds_withDestructorConstructions_iff`, `DestructorConstructions/`); and the
split attacker's traces and the non-redundant ones (`RedundancyCriteria.holds_iff`).

What the model has to meet is collected in one instance the tactics find,
`TextbookRequirements`: the kernel's check of its rules (`TextbookAttacker.okB`), the union laws
(`TextbookAttacker.UnionLaws`, trivial without a union), and the requirements of the swap of stuck
terms (`DestructorConstructions.Requirements`).  The frontend declares it for every model that
meets them, and records why as a `TextbookDiagnostic` for one that does not.

In the other direction a lemma asks less.  A witness or an attack on the middle layer is one
against the textbook attacker, and a lemma proved against the textbook attacker holds on the
middle layer, for every bridgeable formula (no `KU`, time points guarded, closed), with the
kernel's check alone (`TextbookAttacker.sat_of_sat`, `not_holds_of_not_holds`,
`holds_of_holds`): such a lemma is reused in a refutation on the middle layer as it is stated
(`ReusableLemma.ofTextbook`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A model's requirements for the bridges from the textbook attacker**, for the tactics to
find by instance search: the kernel's check of its rules, the union laws, and the requirements of
the swap of stuck terms. -/
class TextbookRequirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry] where
  ok : TextbookAttacker.okB registry (ModuloTheory.equations registry) = true
  unions : TextbookAttacker.UnionLaws registry
  requirements : DestructorConstructions.Requirements registry

/-- **Why a model has no `TextbookRequirements`**, as the frontend recorded it: the tactics add
it to their refusal of a lemma stated against the model's textbook attacker. -/
class TextbookDiagnostic (registry : GRuleRegistry Sig) [RegistryCarrier registry] where
  why : String

namespace TextbookAttacker

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [M : ModuloTheory registry]
    [LawfulCarrier registry] {φ : TraceFormula Sig}

/-! ## The bridges, both ways -/

section Bridges

variable [T : TextbookRequirements registry]

/-- **The bridge from the top layer to the middle one**: a stuck-invariant lemma holds against
the textbook attacker, modulo the equations, exactly when it holds on the split attacker's
normalized traces, the ones the plans refute. -/
theorem holds_iff (hφ : φ.stuckInvariantB = true) :
    ModuloTheory.Holds registry.textbook φ ↔ φ.Holds registry :=
  (ModuloTheory.holds_textbook_iff_registry T.ok T.unions T.requirements hφ).trans
    (ModuloTheory.holds_iff registry φ)

/-- **The bridge for exists-trace lemmas**: a stuck-invariant formula has a witness against the
textbook attacker exactly when it has one on the split attacker's normalized traces. -/
theorem sat_iff (hφ : φ.stuckInvariantB = true) :
    ModuloTheory.Sat registry.textbook φ ↔ φ.Sat registry :=
  (ModuloTheory.sat_textbook_iff_registry T.ok T.unions T.requirements hφ).trans
    (ModuloTheory.sat_iff registry φ)

/-- **The bridge under restrictions**, for a lemma whose formula under them is
stuck-invariant. -/
theorem holdsUnder_iff (Rs : List (TraceFormula Sig))
    (hφ : (φ.restricted Rs).stuckInvariantB = true) :
    ModuloTheory.HoldsUnder registry.textbook Rs φ ↔ (φ.restricted Rs).Holds registry :=
  (ModuloTheory.holdsUnder_iff Rs φ).trans (holds_iff hφ)

/-- **The bridge for exists-trace lemmas under restrictions.** -/
theorem satUnder_iff (Rs : List (TraceFormula Sig))
    (hφ : (φ.admitted Rs).stuckInvariantB = true) :
    ModuloTheory.SatUnder registry.textbook Rs φ ↔ (φ.admitted Rs).Sat registry :=
  (ModuloTheory.satUnder_iff Rs φ).trans (sat_iff hφ)

/-- **The bridge from the top layer to the bottom one**: a stuck-invariant lemma holds against
the textbook attacker exactly when it holds on the traces the criteria `R` keep, whatever they
are. -/
theorem holds_iff_nonRedundant (R : RedundancyCriteria registry)
    (hφ : φ.stuckInvariantB = true) :
    ModuloTheory.Holds registry.textbook φ ↔ φ.HoldsNonRedundant registry R :=
  (holds_iff hφ).trans (R.holds_iff (TraceFormula.bridgeableB_of_stuckInvariantB hφ))

/-- **The bridge from the textbook attacker's normalized traces to the middle layer.** -/
theorem holdsNormalized_iff (hφ : φ.stuckInvariantB = true) :
    φ.Holds registry.textbook ↔ φ.Holds registry :=
  (TraceFormula.holds_textbook_iff (ok_of_okB T.ok) T.unions
    (LawfulCarrier.normalizing (registry := registry))
    (TraceFormula.bridgeableB_of_stuckInvariantB hφ)).trans
    (TraceFormula.holds_withDestructorConstructions_iff T.requirements hφ)

/-- **The same for exists-trace lemmas.** -/
theorem satNormalized_iff (hφ : φ.stuckInvariantB = true) :
    φ.Sat registry.textbook ↔ φ.Sat registry :=
  (TraceFormula.sat_textbook_iff (ok_of_okB T.ok) T.unions
    (LawfulCarrier.normalizing (registry := registry))
    (TraceFormula.bridgeableB_of_stuckInvariantB hφ)).trans
    (TraceFormula.sat_withDestructorConstructions_iff T.requirements hφ)

end Bridges

/-! ## One way, for every bridgeable formula -/

/-- A witness against the split attacker with a construction rule for every destructor is one
against the textbook attacker, for a bridgeable formula and a model that passes the check. -/
private theorem sat_textbook_of_sat_withDestructorConstructions
    (hok : okB registry (ModuloTheory.equations registry) = true) (hb : φ.bridgeableB = true)
    (h : φ.Sat registry.withDestructorConstructions) : φ.Sat registry.textbook := by
  obtain ⟨dt, htr, hfu, hev⟩ := h
  obtain ⟨dt', htr', hlab⟩ :=
    simulate_full (ok_of_okB hok) (LawfulCarrier.normalizing (registry := registry)) htr
  have hfu' : dt'.FreshUnique ↔ dt.FreshUnique := by
    rw [GDetailedTrace.freshUnique_iff_kuFreeLabels, GDetailedTrace.freshUnique_iff_kuFreeLabels,
      hlab]
  exact ⟨dt', htr', hfu'.mpr hfu, (TraceFormula.evalT_congr_kuFreeLabels hb hlab _ _ _).mpr hev⟩

section OneWay

variable [T : TextbookRequirements registry]

/-- **A lemma proved against the textbook attacker holds on the middle layer**, for a bridgeable
formula. -/
theorem holds_of_holds (hb : φ.bridgeableB = true)
    (h : ModuloTheory.Holds registry.textbook φ) : φ.Holds registry :=
  TraceFormula.holds_of_holds_withDestructorConstructions
    (TraceFormula.holds_of_holds_textbook (ok_of_okB T.ok)
      (LawfulCarrier.normalizing (registry := registry)) hb
      ((ModuloTheory.holds_iff registry.textbook φ).mp h))

/-- **A witness on the middle layer is a witness against the textbook attacker**, for a
bridgeable formula. -/
theorem sat_of_sat (hb : φ.bridgeableB = true) (h : φ.Sat registry) :
    ModuloTheory.Sat registry.textbook φ :=
  (ModuloTheory.sat_iff registry.textbook φ).mpr
    (sat_textbook_of_sat_withDestructorConstructions T.ok hb
      (TraceFormula.sat_withDestructorConstructions_of_sat h))

/-- **An attack on the middle layer is an attack against the textbook attacker**, for a
bridgeable formula. -/
theorem not_holds_of_not_holds (hb : φ.bridgeableB = true) (h : ¬ φ.Holds registry) :
    ¬ ModuloTheory.Holds registry.textbook φ :=
  fun h' => h (holds_of_holds hb h')

/-- **A witness of the split attacker modulo the equations is one against the textbook
attacker.** -/
theorem sat_of_moduloSat (hb : φ.bridgeableB = true) (h : ModuloTheory.Sat registry φ) :
    ModuloTheory.Sat registry.textbook φ :=
  sat_of_sat hb ((ModuloTheory.sat_iff registry φ).mp h)

/-- **An attack on the split attacker modulo the equations is one against the textbook
attacker.** -/
theorem not_holds_of_not_moduloHolds (hb : φ.bridgeableB = true)
    (h : ¬ ModuloTheory.Holds registry φ) : ¬ ModuloTheory.Holds registry.textbook φ :=
  not_holds_of_not_holds hb fun h' => h ((ModuloTheory.holds_iff registry φ).mpr h')

/-- **A witness on the middle layer is a witness on the textbook attacker's normalized traces.** -/
theorem satNormalized_of_sat (hb : φ.bridgeableB = true) (h : φ.Sat registry) :
    φ.Sat registry.textbook :=
  (ModuloTheory.sat_iff registry.textbook φ).mp (sat_of_sat hb h)

/-- **An attack on the middle layer is one on the textbook attacker's normalized traces.** -/
theorem not_holdsNormalized_of_not_holds (hb : φ.bridgeableB = true)
    (h : ¬ φ.Holds registry) : ¬ φ.Holds registry.textbook :=
  fun h' => not_holds_of_not_holds hb h ((ModuloTheory.holds_iff registry.textbook φ).mpr h')

end OneWay

end TextbookAttacker

/-! ## Reusing a lemma proved against the textbook attacker -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace ReusableLemma

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- A bridgeable formula is closed. -/
theorem closed_of_bridgeableB {ψ : TraceFormula Sig} (hb : ψ.bridgeableB = true) :
    (ψ.toNNF true).closed = true := by
  simp only [TraceFormula.bridgeableB, Bool.and_eq_true] at hb
  exact hb.2

/-- **The lemma of a proof against the textbook attacker**: it holds on the middle layer
(`TextbookAttacker.holds_of_holds`), where the tactics reuse it. -/
def ofTextbook [ModuloTheory registry] [LawfulCarrier registry]
    [TextbookRequirements registry] {ψ : TraceFormula Sig}
    (h : ModuloTheory.Holds registry.textbook ψ)
    (hb : ψ.bridgeableB = true := by decide) : ReusableLemma registry :=
  ofHolds (TextbookAttacker.holds_of_holds hb h) (closed_of_bridgeableB hb)

/-- The lemma of a proof against the textbook attacker holds. -/
theorem ofTextbook_holds [ModuloTheory registry] [LawfulCarrier registry]
    [TextbookRequirements registry]
    {ψ : TraceFormula Sig} (h : ModuloTheory.Holds registry.textbook ψ)
    (hb : ψ.bridgeableB = true) : (ofTextbook h hb).Holds :=
  ofHolds_holds _ _

end ReusableLemma

end Tamalean.Engine
