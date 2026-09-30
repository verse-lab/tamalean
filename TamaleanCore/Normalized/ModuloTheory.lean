import TamaleanCore.Normalized.QuotientTransfer

/-!
# The equations a registry's theorems are about

A protocol theorem proved by the checker is a statement about `registry.theory` — a
*normalizer*.  For it to mean "the protocol modulo `E`", the normalizer has to be faithful
to `E`, and `E` has to be named.  `ModuloTheory registry` carries exactly that: the
equations, and the proof that the registry's normalizer decides them.

The frontend registers one instance per model, with `equations` the **union** of the
builtin's equations and the model's own (`RTheory.withDestructors`), so

    theorem foo : tamarinProperty …

states `TraceFormula.HoldsE registry.rules (ModuloTheory.equations registry) φ` — a
statement over `E`-classes in which no normalizer appears — and the tactics discharge it by
`holds_iff_holdsE`, which consumes precisely this instance.

Without an instance there is no "modulo" statement to make: a protocol that registers none
cannot use the modulo-`E` surface at all, which is the point — no theory is silently the
empty one.
-/

namespace TamaleanCore

open Normalization

variable {Sig : GProtocolSignature}

/-- The equational theory a registry's statements are about, with the proof that the
registry's normalizer decides exactly it. -/
class ModuloTheory (registry : GRuleRegistry Sig) where
  /-- The equations — for a frontend model, the builtin's together with the model's own. -/
  equations : Equations Sig.toGTermSignature
  /-- The registry's normalizer decides exactly those equations. -/
  faithful : IsNormalizingFor equations registry.theory.normTerm
  /-- Normalization fixes fresh names… -/
  fresh_fixed : ∀ n, registry.theory.normTerm (.fresh n) = .fresh n := by intro _; rfl
  /-- …and public constants.  (Both hold by `rfl` for every `norm`-based carrier.) -/
  const_fixed : ∀ c, registry.theory.normTerm (.const c) = .const c := by intro _; rfl

/-- Fold a normalized action occurrence back into the registry-aware query — the shape the
shallow property DSL and the refutation pipeline use.  Definitional; stated so that `simp`
can fold with it when entering a modulo-`E` goal. -/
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

/-- Transport a carrier's faithfulness along `registry.theory = T`: how a theory library
turns its own `IsNormalizingFor` into the instance a generated model registers. -/
@[instance_reducible] def ModuloTheory.ofCarrier (registry : GRuleRegistry Sig)
    (E : Equations Sig.toGTermSignature) (T : GTheory Sig) (hth : registry.theory = T)
    (hT : IsNormalizingFor E T.normTerm)
    (hfresh : ∀ n, T.normTerm (.fresh n) = .fresh n)
    (hconst : ∀ c, T.normTerm (.const c) = .const c) : ModuloTheory registry where
  equations := E
  faithful := by rw [hth]; exact hT
  fresh_fixed := by rw [hth]; exact hfresh
  const_fixed := by rw [hth]; exact hconst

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

end TamaleanCore
