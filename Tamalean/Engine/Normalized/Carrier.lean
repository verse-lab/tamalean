module

public import Tamalean.Engine.Normalized.Registry
public import Tamalean.Engine.Theory.Theory

/-!
# The normalizer the prover uses for a registry

A registry is its rules (`GRuleRegistry`, `Registry.lean`).  The prover computes over normal
forms, with a normalizer (`GTheory`, `Theory.lean`): the class `RegistryCarrier registry` gives
it, and `registry.theory` reads it.  The forward semantics over normal forms, the checkers and the
search all take the instance.

The statements of a model's lemmas do not read the normalizer.  They are about the equations
(`ModuloTheory`, `ModuloTheory.lean`), and the proof that the normalizer decides exactly those
equations is a separate class (`LawfulCarrier`, `LawfulCarrier.lean`).

A registry the frontend generates registers its normalizer next to the registry.  A registry
built from another one (`GRuleRegistry.textbook`,
`GRuleRegistry.withDestructorConstructions`) has the other one's normalizer, by an instance next
to its definition.  A registry with no equations uses the free normalizer
(`RegistryCarrier.free`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The normalizer the prover uses for `registry`**: the equational theory its forward
semantics over normal forms, its checkers and its search compute with. -/
class RegistryCarrier (registry : GRuleRegistry Sig) where
  /-- The normalizer. -/
  theory : GTheory Sig

/- The compiler does not specialize code to a registry's normalizer: the normalizer was a field
of the registry before it was an instance, and code that took the registry was not specialized
to it either. Specializing every function to each instance made compiling the checks too slow. -/
attribute [nospecialize] RegistryCarrier

/-- **The registry's normalizer**, from its `RegistryCarrier` instance. -/
def GRuleRegistry.theory (registry : GRuleRegistry Sig) [c : RegistryCarrier registry] :
    GTheory Sig :=
  c.theory

/-- **The free normalizer**, which identifies no two terms: the carrier of a registry with no
equations. -/
@[reducible] def RegistryCarrier.free (registry : GRuleRegistry Sig) : RegistryCarrier registry :=
  ⟨GTheory.free Sig⟩

end Tamalean.Engine
