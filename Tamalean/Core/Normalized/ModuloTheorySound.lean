module

public import Tamalean.Engine.Normalized.ModuloTheory
import Tamalean.Core.Normalized.QuotientTransfer
public import Tamalean.Core.Normalized.TraceFormula
public import Tamalean.Core.ModuloE.QuotientSemantics

/-!
# The equations a registry's theorems are about

A protocol theorem proved by the checker is a statement about `registry.theory` — a
*normalizer*.  For it to mean "the protocol modulo `E`", the normalizer has to be faithful
to `E`, and `E` has to be named.  `ModuloTheory registry` carries exactly that: the
equations, and the proof that the registry's normalizer decides them.

The frontend registers one instance per model, with `equations` the **union** of the
builtin's equations and the model's own (`RTheory.withDestructors`), so

    theorem foo : tamarinProperty …

states `TraceFormula.HoldsE rules (ModuloTheory.equations registry) φ` — a
statement over `E`-classes in which no normalizer appears, with `rules` the rules of the model's
full registry (`registry.withDestructorConstructions`, whose equations are the registry's) —
and the tactics discharge it by the bridge to the registry's attacker
(`Tamalean/Core/Textbook/DestructorConstructions/Bridge.lean`) and `holds_iff_holdsE`, which consumes precisely this
instance.

Without an instance there is no "modulo" statement to make: a protocol that registers none
cannot use the modulo-`E` surface at all, which is the point — no theory is silently the
empty one.

The definitions it is about are in `ModuloTheory.lean`.
-/

public section

namespace Tamalean.Core

open Normalization

variable {Sig : GProtocolSignature}

/-- Fold a normalized action occurrence back into the registry-aware query — the shape the
refutation pipeline uses.  Definitional; stated so that `simp` can fold with it when entering
a modulo-`E` goal. -/
theorem GRuleRegistry.actionAtIdx_eq (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (a : GAction Sig) (i : Nat) :
    dt.actionAtIdx (registry.theory.normAction a) i = registry.actionAtIdx dt a i := rfl

namespace ModuloTheory

variable (registry : GRuleRegistry Sig) [M : ModuloTheory registry]

/-- **The all-traces statement, modulo the registry's equations.**  Evaluated over
`E`-classes: no normalizer occurs in it. -/
abbrev Holds (φ : TraceFormula Sig) : Prop :=
  TraceFormula.HoldsE registry.rules (equations registry) φ

/-- **The exists-trace statement, modulo the registry's equations.** -/
abbrev Sat (φ : TraceFormula Sig) : Prop :=
  TraceFormula.SatE registry.rules (equations registry) φ

/-- **The bridge.**  The modulo-`E` statement and the checker's statement are equivalent,
because the registry's normalizer is faithful to `E`.  This is what the tactics rewrite
with before running the refutation pipeline. -/
theorem holds_iff (φ : TraceFormula Sig) : Holds registry φ ↔ φ.Holds registry := by
  have h := TraceFormula.holds_iff_holdsE_of_registry (E := equations registry) registry
    M.faithful M.fresh_fixed M.const_fixed φ
  exact h.symm

theorem sat_iff (φ : TraceFormula Sig) : Sat registry φ ↔ φ.Sat registry := by
  have h := TraceFormula.sat_iff_satE_of_registry (E := equations registry) registry
    M.faithful M.fresh_fixed M.const_fixed φ
  exact h.symm

/-- Proving the checker's statement proves the modulo-`E` one. -/
theorem holds_of_checker {φ : TraceFormula Sig} (h : φ.Holds registry) : Holds registry φ :=
  (holds_iff registry φ).mpr h

theorem sat_of_checker {φ : TraceFormula Sig} (h : φ.Sat registry) : Sat registry φ :=
  (sat_iff registry φ).mpr h

end ModuloTheory

/-- The free carrier is faithful to the empty theory: the instance a registry with no
equations at all gets. -/
@[instance_reducible] def ModuloTheory.free (rules : List (GLawfulProtocolRule Sig)) :
    ModuloTheory { rules := rules, theory := GTheory.free Sig } where
  equations := []
  faithful := GTheory.free_isNormalizingFor

/-- …transported along `registry.theory = free`, which is how a generated model registers
it (`rfl`). -/
@[instance_reducible] def ModuloTheory.ofFree (registry : GRuleRegistry Sig)
    (hth : registry.theory = GTheory.free Sig) : ModuloTheory registry where
  equations := []
  faithful := by rw [hth]; exact GTheory.free_isNormalizingFor
  fresh_fixed := by rw [hth]; intro _; rfl
  const_fixed := by rw [hth]; intro _; rfl

end Tamalean.Core
