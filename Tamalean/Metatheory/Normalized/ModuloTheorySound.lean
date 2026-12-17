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
decides the other, so

    theorem foo : ModuloTheory.Holds registry.textbook (tamarinFormula …)

states `TraceFormula.HoldsE rules (ModuloTheory.equations registry) φ` — a
statement over `E`-classes in which no normalizer appears, with `rules` the rules of the model's
textbook registry (`registry.textbook`, whose equations are the registry's) — and the tactics
discharge it by the bridge to the registry's attacker (`Tamalean/Metatheory/Textbook/Layers.lean`),
which passes through `holds_iff_holdsE` and so consumes the `LawfulCarrier` instance.

Without an instance there is no "modulo" statement to make: a protocol that registers none
cannot use the modulo-`E` surface at all, which is the point — no theory is silently the
empty one.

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

namespace ModuloTheory

section Statements

variable (registry : GRuleRegistry Sig) [M : ModuloTheory registry]

/-- **The all-traces statement, modulo the registry's equations.**  Evaluated over
`E`-classes: no normalizer occurs in it. -/
abbrev Holds (φ : TraceFormula Sig) : Prop :=
  TraceFormula.HoldsE registry.rules (equations registry) φ

/-- **The exists-trace statement, modulo the registry's equations.** -/
abbrev Sat (φ : TraceFormula Sig) : Prop :=
  TraceFormula.SatE registry.rules (equations registry) φ

end Statements

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] [M : ModuloTheory registry]
    [LawfulCarrier registry]

/-- **The bridge.**  The modulo-`E` statement and the checker's statement are equivalent,
because the registry's normalizer is faithful to `E` (`LawfulCarrier`).  This is what the
tactics rewrite with before running the refutation pipeline. -/
theorem holds_iff (φ : TraceFormula Sig) : Holds registry φ ↔ φ.Holds registry := by
  have h := TraceFormula.holds_iff_holdsE_of_registry (E := equations registry) registry
    LawfulCarrier.normalizing LawfulCarrier.fresh_fixed LawfulCarrier.const_fixed φ
  exact h.symm

theorem sat_iff (φ : TraceFormula Sig) : Sat registry φ ↔ φ.Sat registry := by
  have h := TraceFormula.sat_iff_satE_of_registry (E := equations registry) registry
    LawfulCarrier.normalizing LawfulCarrier.fresh_fixed LawfulCarrier.const_fixed φ
  exact h.symm

/-- Proving the checker's statement proves the modulo-`E` one. -/
theorem holds_of_checker {φ : TraceFormula Sig} (h : φ.Holds registry) : Holds registry φ :=
  (holds_iff registry φ).mpr h

theorem sat_of_checker {φ : TraceFormula Sig} (h : φ.Sat registry) : Sat registry φ :=
  (sat_iff registry φ).mpr h

end ModuloTheory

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
