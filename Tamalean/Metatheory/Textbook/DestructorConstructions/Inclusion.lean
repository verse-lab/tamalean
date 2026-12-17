module

public import Tamalean.Metatheory.Textbook.DestructorConstructions.Registry
public import Tamalean.Metatheory.Normalized.ModuloTheorySound

/-!
# Every trace of a registry is a trace of its registry with destructor constructions

A transition reads a registry only through two facts: the step's rule is one of its rules, and
the step evaluates with its theory (`GTransition`; modulo the equations, only the first,
`QTransition`).  A formula reads a trace and the theory, never the rules (`TraceFormula.evalT`,
`TraceFormula.evalE`).  So a registry with more rules over the same theory has more traces, and
every formula that holds on all of its traces holds on all of the smaller registry's
(`TraceFormula.Holds.mono_rules`, `TraceFormula.HoldsE.mono_rules`), and every witness of the
smaller one is a witness of the larger one (`TraceFormula.Sat.mono_rules`,
`TraceFormula.SatE.mono_rules`).

The registry with destructor constructions (`GRuleRegistry.withDestructorConstructions`,
`Registry.lean`) is such a larger registry.  For every formula, with no side condition:

* a lemma that holds against the split attacker with destructor constructions holds against the
  registry's attacker (`ModuloTheory.holds_of_holds_withDestructorConstructions`);
* a trace that proves an exists-trace lemma for the registry proves it for the registry with
  destructor constructions (`ModuloTheory.sat_withDestructorConstructions_of_sat`);
* an attack on the registry is an attack on the registry with destructor constructions
  (`ModuloTheory.not_holds_withDestructorConstructions_of_not_holds`);

and the same over normalized traces (`TraceFormula.…`).  The converse directions hold for a class
of formulas only, and are not proved here.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## More rules, more traces -/

section Mono

variable {registry registry' : GRuleRegistry Sig}
    [RegistryCarrier registry] [RegistryCarrier registry']

/-- A transition of a registry is a transition of every registry that has its rules and its
theory. -/
theorem GTransition.mono_rules (hrules : ∀ lr ∈ registry.rules, lr ∈ registry'.rules)
    (htheory : registry'.theory = registry.theory) {s s' : GState Sig} {ra : GStep Sig}
    (h : GTransition registry s ra s') : GTransition registry' s ra s' := by
  cases h with
  | mk ra frame hmem hth hside hpers =>
      exact .mk ra frame (hrules _ hmem) (hth.trans htheory.symm) hside hpers

/-- A run of a registry is a run of every registry that has its rules and its theory. -/
theorem GSteps.mono_rules (hrules : ∀ lr ∈ registry.rules, lr ∈ registry'.rules)
    (htheory : registry'.theory = registry.theory) {s s' : GState Sig} {dt : GDetailedTrace Sig}
    (h : GSteps registry s dt s') : GSteps registry' s dt s' := by
  induction h with
  | refl => exact .refl _
  | ext _ hlast ih => exact .ext ih (hlast.mono_rules hrules htheory)

end Mono
end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Mono
variable {registry registry' : GRuleRegistry Sig}
    [RegistryCarrier registry] [RegistryCarrier registry']

/-- **A trace of a registry is a trace of every registry that has its rules and its theory.** -/
theorem GRuleRegistry.DetailedTraces.mono_rules
    (hrules : ∀ lr ∈ registry.rules, lr ∈ registry'.rules)
    (htheory : registry'.theory = registry.theory) {dt : GDetailedTrace Sig}
    (h : registry.DetailedTraces dt) : registry'.DetailedTraces dt :=
  let ⟨s, hs⟩ := h
  ⟨s, hs.mono_rules hrules htheory⟩

end Mono
end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Mono
variable {registry registry' : GRuleRegistry Sig}
    [RegistryCarrier registry] [RegistryCarrier registry']

/-- A formula that holds on every trace of a registry with more rules holds on every trace of
one with fewer, over the same theory. -/
theorem TraceFormula.Holds.mono_rules (hrules : ∀ lr ∈ registry.rules, lr ∈ registry'.rules)
    (htheory : registry'.theory = registry.theory) {φ : TraceFormula Sig}
    (h : φ.Holds registry') : φ.Holds registry := by
  intro dt htr hfu
  have := h dt (htr.mono_rules hrules htheory) hfu
  rwa [htheory] at this

/-- A witness of a registry is a witness of every registry that has its rules and its theory. -/
theorem TraceFormula.Sat.mono_rules (hrules : ∀ lr ∈ registry.rules, lr ∈ registry'.rules)
    (htheory : registry'.theory = registry.theory) {φ : TraceFormula Sig}
    (h : φ.Sat registry) : φ.Sat registry' := by
  obtain ⟨dt, htr, hfu, hφ⟩ := h
  exact ⟨dt, htr.mono_rules hrules htheory, hfu, by rwa [htheory]⟩

end Mono
end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The same modulo the equations -/

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section MonoE
variable {rules rules' : List (GLawfulProtocolRule Sig)} {E : Equations Sig.toGTermSignature}

theorem QTransition.mono_rules (hrules : ∀ lr ∈ rules, lr ∈ rules') {s s' : QState E}
    {ra : QStep Sig} (h : QTransition rules E s ra s') : QTransition rules' E s ra s' := by
  cases h with
  | mk ra frame hmem hside hpers => exact .mk ra frame (hrules _ hmem) hside hpers

theorem QSteps.mono_rules (hrules : ∀ lr ∈ rules, lr ∈ rules') {s s' : QState E}
    {dt : QTrace Sig} (h : QSteps rules E s dt s') : QSteps rules' E s dt s' := by
  induction h with
  | refl => exact .refl _
  | ext _ hlast ih => exact .ext ih (hlast.mono_rules hrules)

/-- **A trace of a rule list modulo `E` is a trace of every larger rule list.** -/
theorem QTraces.mono_rules (hrules : ∀ lr ∈ rules, lr ∈ rules')
    {dt : QTrace Sig} (h : QTraces rules E dt) : QTraces rules' E dt :=
  let ⟨s, hs⟩ := h
  ⟨s, hs.mono_rules hrules⟩

end MonoE
end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section MonoE

variable {rules rules' : List (GLawfulProtocolRule Sig)} {E : Equations Sig.toGTermSignature}

end MonoE
end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section MonoE
variable {rules rules' : List (GLawfulProtocolRule Sig)} {E : Equations Sig.toGTermSignature}

theorem TraceFormula.HoldsE.mono_rules (hrules : ∀ lr ∈ rules, lr ∈ rules')
    {φ : TraceFormula Sig} (h : φ.HoldsE rules' E) : φ.HoldsE rules E :=
  fun dt htr hfu => h dt (htr.mono_rules hrules) hfu

theorem TraceFormula.SatE.mono_rules (hrules : ∀ lr ∈ rules, lr ∈ rules')
    {φ : TraceFormula Sig} (h : φ.SatE rules E) : φ.SatE rules' E :=
  let ⟨dt, htr, hfu, hφ⟩ := h
  ⟨dt, htr.mono_rules hrules, hfu, hφ⟩

end MonoE
end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The registry with destructor constructions -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Full
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **Every trace of a registry is a trace of its registry with destructor constructions.** -/
theorem GRuleRegistry.DetailedTraces.withDestructorConstructions {dt : GDetailedTrace Sig}
    (h : registry.DetailedTraces dt) : registry.withDestructorConstructions.DetailedTraces dt :=
  h.mono_rules (fun _ => registry.mem_withDestructorConstructions) rfl

end Full
end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Full
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- A lemma that holds on every trace of the registry with destructor constructions holds on every
trace of the registry. -/
theorem TraceFormula.holds_of_holds_withDestructorConstructions {φ : TraceFormula Sig}
    (h : φ.Holds registry.withDestructorConstructions) : φ.Holds registry :=
  h.mono_rules (fun _ => registry.mem_withDestructorConstructions) rfl

/-- A witness of the registry is a witness of the registry with destructor constructions. -/
theorem TraceFormula.sat_withDestructorConstructions_of_sat {φ : TraceFormula Sig}
    (h : φ.Sat registry) : φ.Sat registry.withDestructorConstructions :=
  h.mono_rules (fun _ => registry.mem_withDestructorConstructions) rfl

/-- An attack on the registry is an attack on the registry with destructor constructions. -/
theorem TraceFormula.not_holds_withDestructorConstructions_of_not_holds {φ : TraceFormula Sig}
    (h : ¬ φ.Holds registry) : ¬ φ.Holds registry.withDestructorConstructions :=
  fun h' => h (TraceFormula.holds_of_holds_withDestructorConstructions h')

end Full
end Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Full
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

namespace ModuloTheory

variable [ModuloTheory registry] [LawfulCarrier registry] {φ : TraceFormula Sig}

omit [RegistryCarrier registry] [LawfulCarrier registry] in
/-- **A lemma that holds against the split attacker with destructor constructions holds against the
registry's**, modulo the equations, for every formula. -/
theorem holds_of_holds_withDestructorConstructions
    (h : Holds registry.withDestructorConstructions φ) : Holds registry φ :=
  TraceFormula.HoldsE.mono_rules (fun _ => registry.mem_withDestructorConstructions) h

omit [RegistryCarrier registry] [LawfulCarrier registry] in
/-- **A witness of the registry is a witness of the registry with destructor constructions**, modulo
the equations, for every formula. -/
theorem sat_withDestructorConstructions_of_sat (h : Sat registry φ) :
    Sat registry.withDestructorConstructions φ :=
  TraceFormula.SatE.mono_rules (fun _ => registry.mem_withDestructorConstructions) h

omit [RegistryCarrier registry] [LawfulCarrier registry] in
/-- **An attack on the registry is an attack on the registry with destructor constructions**, modulo
the equations, for every formula. -/
theorem not_holds_withDestructorConstructions_of_not_holds (h : ¬ Holds registry φ) :
    ¬ Holds registry.withDestructorConstructions φ :=
  fun h' => h (holds_of_holds_withDestructorConstructions h')

end ModuloTheory

end Full
end Tamalean.Engine
