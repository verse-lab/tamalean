module

public import Tamalean.Metatheory.Theories.DHModule.RTheory
import Tamalean.Metatheory.Normalized.ModuloTheorySound
public import Tamalean.Metatheory.Theory.RTheorySound
public import Tamalean.Metatheory.Theory.TableArgs
public import Tamalean.Engine.Normalized.LawfulCarrier
import Tamalean.Metatheory.Theory.NormalizationSpecSound
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
public import Mathlib.Data.Finset.Basic

public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The carrier of the module

`Tamalean.Metatheory.Theories.DHModule.theory Sig syms` is the engine's rewrite-modulo-AC carrier
`GTheory.ofRTheory` at `rtheory syms`: exponentiation over the commutative ring of exponents, and
the product of group elements `gmult` (`Engine/Theory/DHModuleNormalize.lean`).

The carrier *means* the stated equations: `theory_termEq_iff` identifies its term equality with
the equation closure `EquationalEq (eqs syms)`, by the certificate `top_cert`.  The unit laws break
the strong freshness law (`theory_not_freshSafe`, `exp(~n, one)` at `~n`), so the carrier is not
`freshSafe`: only the weak law holds.

It records no tables of variants (`rtheory_variants_soundModulo`, `rtheory_caseArgs` hold for the
empty list), and the additive group of exponents, torsion-free.  A model's carrier is the layer of
the model's destructor and ground equations on it (`RTheory.withDestructors`, with
`rtheory_composable`).
-/

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule

open Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The module** over the symbols `syms`. -/
@[expose] def theory (Sig : GProtocolSignature) [Destructors Sig.toGTermSignature]
    (syms : Symbols Sig.toGTermSignature) :
    GTheory Sig :=
  GTheory.ofRTheory (rtheory syms)

theorem theory_normTerm (syms : Symbols Sig.toGTermSignature) (t : Sig.GTerm) :
    (theory Sig syms).normTerm t = modNorm syms t := rfl

theorem theory_freshSafe (syms : Symbols Sig.toGTermSignature) :
    (theory Sig syms).freshSafe = false := rfl

/-- **The carrier represents precisely the equation closure**: equality of normal forms is
equality modulo the ring, the four equations of exponentiation and the module's three. -/
theorem theory_termEq_iff (syms : Symbols Sig.toGTermSignature) (s t : Sig.GTerm) :
    (theory Sig syms).TermEq s t ↔ EquationalEq (EquationalTheory.equations syms) s t :=
  GTheory.ofRTheory_termEq_iff _ s t

theorem theory_isNormalizingFor (syms : Symbols Sig.toGTermSignature) :
    IsNormalizingFor (EquationalTheory.equations syms) (theory Sig syms).normTerm :=
  modNorm_isNormalizingFor syms

/-- The witness against the strong freshness law: `exp(~n, one)` normalizes to `~n`. -/
theorem normTerm_exp_one (syms : Symbols Sig.toGTermSignature) (n : Nat) :
    (theory Sig syms).normTerm (.func syms.exp [.fresh n, .func syms.one []]) = .fresh n := by
  show norm (top syms) _ = _
  rw [norm_func]
  simp only [List.map_cons, List.map_nil, norm_fresh, norm_func, top_nil, top_exp]
  have h1 : (.func syms.one [] : GTerm Sig.toGTermSignature) ≠ .func syms.zero [] :=
    fun h => syms.zero_ne_one (GTerm.func.inj h).1.symm
  rw [expTop_atom (ACU.isAtom_fresh n) h1, DHRing.expTop_of_ne syms.toDHRing h1,
    DHMonoid.expTop_one]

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

/-- The module, as a `ModuloTheory`: its equations. -/
@[instance_reducible] def moduloTheory (registry : GRuleRegistry Sig)
    (syms : Symbols Sig.toGTermSignature) : ModuloTheory registry where
  equations := EquationalTheory.equations syms

/-- Its normalizer decides its equations. -/
theorem lawfulCarrier (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] {syms : Symbols Sig.toGTermSignature}
    (heq : ModuloTheory.equations registry = EquationalTheory.equations syms)
    (hth : registry.theory = theory Sig syms) : LawfulCarrier registry :=
  .ofCarrier registry _ hth (by rw [heq]; exact theory_isNormalizingFor syms)
    (fun _ => rfl) (fun _ => rfl)

end Tamalean.Metatheory.Theories.DHModule
