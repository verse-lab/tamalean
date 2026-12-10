module

public import Tamalean.Theories.DHRing.RTheory
import Tamalean.Core.Normalized.ModuloTheorySound
public import Tamalean.Core.Theory.RTheorySound
public import Tamalean.Core.Theory.TableArgs
public import Tamalean.Engine.Normalized.ModuloTheory
import Tamalean.Core.Theory.NormalizationSpecSound
public import Mathlib.Data.Finset.Basic

public section

open Tamalean.Core

/-!
# The carrier of exponentiation over the exponent ring

`Tamalean.Theories.DHRing.theory Sig syms` is the engine's rewrite-modulo-AC carrier
`GTheory.ofRTheory` at `rtheory syms`: exponentiation, `DH-neutral`, and the commutative ring of
exponents (`Engine/Theory/DHRingNormalize.lean`).

The carrier *means* the stated equations: `theory_termEq_iff` identifies its term equality with
the equation closure `EquationalEq (eqs syms)`, by the certificate `top_cert`.  The unit laws break
the strong freshness law (`theory_not_freshSafe`, `exp(~n, one)` at `~n`), so the carrier is not
`freshSafe`: only the weak law holds.

It records no tables of variants (`rtheory_variants_soundModulo`, `rtheory_caseArgs` hold for the
empty list), and the additive group of exponents, torsion-free.  A model's carrier is the layer of
the model's destructor and ground equations on it (`RTheory.withDestructors`, with
`rtheory_composable`).
-/

namespace Tamalean.Theories.DHRing

open Tamalean.Core.Normalization

variable {Sig : GProtocolSignature}

/-- **Exponentiation over the exponent ring** over the symbols `syms`. -/
@[expose] def theory (Sig : GProtocolSignature) (syms : Symbols Sig.toGTermSignature) :
    GTheory Sig :=
  GTheory.ofRTheory (rtheory syms)

theorem theory_normTerm (syms : Symbols Sig.toGTermSignature) (t : Sig.GTerm) :
    (theory Sig syms).normTerm t = dhrNorm syms t := rfl

theorem theory_freshSafe (syms : Symbols Sig.toGTermSignature) :
    (theory Sig syms).freshSafe = false := rfl

/-- **The carrier represents precisely the equation closure**: equality of normal forms is
equality modulo the ring and the four equations of exponentiation. -/
theorem theory_termEq_iff (syms : Symbols Sig.toGTermSignature) (s t : Sig.GTerm) :
    (theory Sig syms).TermEq s t ↔ EquationalEq (eqs syms) s t :=
  GTheory.ofRTheory_termEq_iff _ s t

theorem theory_isNormalizingFor (syms : Symbols Sig.toGTermSignature) :
    IsNormalizingFor (eqs syms) (theory Sig syms).normTerm :=
  dhrNorm_isNormalizingFor syms

/-- The witness against the strong freshness law: `exp(~n, one)` normalizes to `~n`. -/
theorem normTerm_exp_one (syms : Symbols Sig.toGTermSignature) (n : Nat) :
    (theory Sig syms).normTerm (.func syms.exp [.fresh n, .func syms.one []]) = .fresh n := by
  show norm (top syms) _ = _
  rw [norm_func]
  simp only [List.map_cons, List.map_nil, norm_fresh, norm_func, top_nil, top_exp, expTop_one]

/-- **The carrier is not `FreshSafe`**: only the weak freshness law holds. -/
theorem theory_not_freshSafe (syms : Symbols Sig.toGTermSignature) :
    ¬ (theory Sig syms).FreshSafe := by
  intro h
  exact h syms.exp [.fresh 0, .func syms.one []] (by rw [normTerm_exp_one]; trivial)

/-- **No tables, so every table is sound** in every theory that extends the equations. -/
theorem rtheory_variants_soundModulo {TSig : GTermSignature} (syms : Symbols TSig) :
    ∀ V ∈ (rtheory syms).variants, V.SoundModulo (rtheory syms).equations :=
  RTheory.variants_soundModulo_of_nil _ rfl

/-- **No tables, so every table's argument patterns are as the closer reads them.** -/
theorem rtheory_caseArgs {TSig : GTermSignature} (syms : Symbols TSig) :
    (rtheory syms).CaseArgs :=
  RTheory.caseArgs_of_nil _ rfl

/-- Exponentiation over the exponent ring, as a `ModuloTheory`. -/
@[instance_reducible] def moduloTheory (registry : GRuleRegistry Sig)
    {syms : Symbols Sig.toGTermSignature} (hth : registry.theory = theory Sig syms) :
    ModuloTheory registry :=
  ModuloTheory.ofCarrier registry (eqs syms) _ hth (theory_isNormalizingFor syms)
    (fun _ => rfl) (fun _ => rfl)

end Tamalean.Theories.DHRing
