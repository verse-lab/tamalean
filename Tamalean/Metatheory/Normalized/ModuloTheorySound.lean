module

public import Tamalean.Engine.Normalized.LawfulCarrier
import Tamalean.Metatheory.Normalized.QuotientTransfer
public import Tamalean.Metatheory.Normalized.TraceFormula
public import Tamalean.Metatheory.ModuloE.QuotientSemantics

/-!
# The equations a registry's theorems are about

A protocol theorem proved by the checker is a statement about `registry.theory` — a
*normalizer* (`RegistryCarrier`).  For it to mean "the protocol modulo `E`", `E` has to be named,
and the normalizer has to be faithful to `E`.  `ModuloTheory registry` names the equations;
`LawfulCarrier registry` proves that the registry's normalizer decides them.

The frontend registers, for each model, its normalizer, its equations — the **union** of the
builtin's equations and the model's own (`RTheory.withDestructors`) — and the proof that the one
decides the other.  A lemma of the model (`model.Holds φ`) is a statement over `E`-classes in which
no normalizer appears; the model's bridge takes it to the registry's normalized traces
(`SplitAttacker.holds_iff_normalized`), through the quotient transfer of the textbook registry
(`TraceFormula.holds_iff_holdsE_of_registry`), which consumes the `LawfulCarrier` instance.

The definitions it is about are in `ModuloTheory.lean` and `LawfulCarrier.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Fold a normalized action occurrence back into the registry-aware query — the shape the
refutation pipeline uses.  Definitional; stated so that `simp` can fold with it when entering
a modulo-`E` goal. -/
theorem GRuleRegistry.actionAtIdx_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    (a : GAction Sig) (i : Nat) :
    dt.actionAtIdx (registry.theory.normAction a) i = registry.actionAtIdx dt a i := rfl

/-- No equations: the instance a registry over the free normalizer registers. -/
@[instance_reducible] def ModuloTheory.free (registry : GRuleRegistry Sig) :
    ModuloTheory registry where
  equations := []

/-- The free normalizer is faithful to the empty theory. -/
theorem LawfulCarrier.free (registry : GRuleRegistry Sig) :
    @LawfulCarrier Sig _ registry (RegistryCarrier.free registry) (ModuloTheory.free registry) :=
  @LawfulCarrier.mk Sig _ registry (RegistryCarrier.free registry) (ModuloTheory.free registry)
    GTheory.free_isNormalizingFor (fun _ => rfl) (fun _ => rfl)

/-- …transported along `registry.theory = free`, which is how a generated model would register
it (`rfl`). -/
theorem LawfulCarrier.ofFree (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] (heq : ModuloTheory.equations registry = [])
    (hth : registry.theory = GTheory.free Sig) : LawfulCarrier registry :=
  .ofCarrier registry _ hth (by rw [heq]; exact GTheory.free_isNormalizingFor) (fun _ => rfl)
    (fun _ => rfl)

end Tamalean.Engine
