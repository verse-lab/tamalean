module

public import Tamalean.Metatheory.Textbook.Bridge
public import Tamalean.Metatheory.Proof.Checker.LemmaReuseSound
public import Tamalean.Metatheory.Textbook.DestructorConstructions.Inclusion

/-!
# The bridge from the textbook attacker to the split attacker

A lemma over the normalized traces of the textbook registry (`φ.Holds registry.textbook`) is a
lemma over the split attacker's normalized traces (`φ.Holds registry`), the layer the plans
refute, for every formula whose value a stuck term cannot change
(`TraceFormula.stuckInvariantB`, decided by the kernel), on every model that meets the requirements
of the steps in between (`TextbookAttacker.holdsNormalized_iff`, `satNormalized_iff`).  The model's
bridge (`SplitAttacker.holds_iff_normalized`) composes it with the quotient transfer of the
textbook registry, from the model's statement modulo the equations.

Each is a composition: the textbook attacker and the split attacker with a construction rule for
every destructor, which have the same traces once `KU` actions and silent steps are dropped
(`TraceFormula.holds_textbook_iff`, `Simulation.lean`, `Unions.lean`); and that registry and the
split attacker, whose traces differ only in stuck terms, swapped with stand-ins
(`TraceFormula.holds_withDestructorConstructions_iff`, `DestructorConstructions/`).

What the model has to meet is collected in one instance, `TextbookRequirements`: the kernel's
check of its rules (`TextbookAttacker.okB`), the union laws (`TextbookAttacker.UnionLaws`, trivial
without a union), and the requirements of the swap of stuck terms
(`DestructorConstructions.Requirements`).  The frontend declares it for every model that meets
them, and records why as a `TextbookDiagnostic` for one that does not.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A model's requirements for the bridge from the textbook attacker**, for the model's bridge to
find by instance search: the kernel's check of its rules, the union laws, and the requirements of
the swap of stuck terms. -/
class TextbookRequirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry] where
  ok : TextbookAttacker.okB registry (ModuloTheory.equations registry) = true
  unions : TextbookAttacker.UnionLaws registry
  requirements : DestructorConstructions.Requirements registry

/-- **Why a model has no `TextbookRequirements`**, as the frontend recorded it: the tactics add
it to their refusal of a lemma of the model, which then has no bridge. -/
class TextbookDiagnostic (registry : GRuleRegistry Sig) [RegistryCarrier registry] where
  why : String

namespace TextbookAttacker

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [M : ModuloTheory registry]
    [LawfulCarrier registry] {φ : TraceFormula Sig}

section Bridges

variable [T : TextbookRequirements registry]

/-- **The bridge from the textbook attacker's normalized traces to the split attacker's**, for a
stuck-invariant formula. -/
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

end TextbookAttacker

end Tamalean.Metatheory
