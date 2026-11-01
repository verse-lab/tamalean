module

public import Tamalean.Theories.DHGroup.NormalizeSpec
import Tamalean.Core.Normalized.ModuloTheorySound
public import Tamalean.Core.Theory.RTheorySound
public import Tamalean.Engine.Normalized.ModuloTheory
import Tamalean.Theories.DHMonoid.NormalizeSpec
public import Mathlib.Data.Finset.Basic

public section

open Tamalean.Core

/-!
# The DH group theory carrier

`Tamalean.Theories.DHGroup.theory Sig syms` is the engine's rewrite-modulo-AC carrier
`GTheory.ofRTheory` at `rtheory syms`: `exp`, associative-commutative `mult` with inverse
`inv` and unit `one`, and `DH-neutral` — Tamarin's full `diffie-hellman` theory
(`DHGroup/Normalize.lean`: AC for `mult` and the thirteen rules).

The carrier *means* the stated equations: `theory_termEq_iff` identifies its term
equality with the equation closure `EquationalEq (eqs syms)`, by the certificate
`top_cert`.  The unit law `exp(x, one) = x` (and every cancellation law) breaks the
strong freshness law (`theory_not_freshSafe`, at `x := ~n`), so the carrier is not
`freshSafe`: only the weak law holds (`GTheory.normFreshOccurs`).
-/

namespace Tamalean.Theories.DHGroup

open Tamalean.Core.Normalization

variable {Sig : GProtocolSignature}

/-- **The DH group theory** over the symbols `syms`. -/
@[expose] def theory (Sig : GProtocolSignature) (syms : Symbols Sig.toGTermSignature) : GTheory Sig :=
  GTheory.ofRTheory (rtheory syms)

theorem theory_normTerm (syms : Symbols Sig.toGTermSignature) (t : Sig.GTerm) :
    (theory Sig syms).normTerm t = dhgNorm syms t := rfl

theorem theory_freshSafe (syms : Symbols Sig.toGTermSignature) :
    (theory Sig syms).freshSafe = false := rfl

/-- **The carrier represents precisely the equation closure** of the DH group:
equality of normal forms is equality modulo AC and the thirteen rules. -/
theorem theory_termEq_iff (syms : Symbols Sig.toGTermSignature) (s t : Sig.GTerm) :
    (theory Sig syms).TermEq s t ↔ EquationalEq (eqs syms) s t :=
  GTheory.ofRTheory_termEq_iff _ s t

theorem theory_isNormalizingFor (syms : Symbols Sig.toGTermSignature) :
    IsNormalizingFor (eqs syms) (theory Sig syms).normTerm :=
  dhgNorm_isNormalizingFor syms

/-- The witness against the strong freshness law: `exp(~n, one)` normalizes to `~n`. -/
theorem normTerm_exp_one (syms : Symbols Sig.toGTermSignature) (n : Nat) :
    (theory Sig syms).normTerm (.func syms.exp [.fresh n, .func syms.one []]) = .fresh n := by
  show norm (top syms) _ = _
  rw [norm_func]
  simp only [List.map_cons, List.map_nil, norm_fresh, norm_func, top_nil, top_exp]
  exact DHMonoid.expTop_one _

/-- **The carrier is not `FreshSafe`**: only the weak freshness law holds. -/
theorem theory_not_freshSafe (syms : Symbols Sig.toGTermSignature) :
    ¬ (theory Sig syms).FreshSafe := by
  intro h
  exact h syms.exp [.fresh 0, .func syms.one []] (by rw [normTerm_exp_one]; trivial)


/-- Tamarin's full DH theory, as a `ModuloTheory`. -/
@[instance_reducible] def moduloTheory (registry : GRuleRegistry Sig)
    {syms : Symbols Sig.toGTermSignature} (hth : registry.theory = theory Sig syms) :
    ModuloTheory registry :=
  ModuloTheory.ofCarrier registry (eqs syms) _ hth (theory_isNormalizingFor syms)
    (fun _ => rfl) (fun _ => rfl)

end Tamalean.Theories.DHGroup
