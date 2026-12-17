module

public import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
import Tamalean.Metatheory.Normalized.ModuloTheorySound
public import Tamalean.Metatheory.Theory.RTheorySound
public import Tamalean.Engine.Normalized.LawfulCarrier
public import Mathlib.Data.Finset.Basic

public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The DH monoid theory carrier

`Tamalean.Metatheory.Theories.DHMonoid.theory Sig syms` is the engine's rewrite-modulo-AC carrier
`GTheory.ofRTheory` at `rtheory syms`: `exp`, associative-commutative `mult` with unit
`one`, and `DH-neutral` — the inverse-free fragment of Tamarin's DH theory
(`Engine/Theory/DHMonoidNormalize.lean`).

The carrier *means* the stated equations: `theory_termEq_iff` identifies its term
equality with the equation closure `EquationalEq (eqs syms)`, by the certificate
`top_cert`.  The unit law `exp(x, one) = x` breaks the strong freshness law
(`theory_not_freshSafe`, at `x := ~n`), so the carrier is not `freshSafe`.
-/

namespace Tamalean.Metatheory.Theories.DHMonoid
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHMonoid

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The DH monoid theory** over the symbols `syms`. -/
@[expose] def theory (Sig : GProtocolSignature) [Destructors Sig.toGTermSignature]
    (syms : Symbols Sig.toGTermSignature) : GTheory Sig :=
  GTheory.ofRTheory (rtheory syms)

theorem theory_normTerm (syms : Symbols Sig.toGTermSignature) (t : Sig.GTerm) :
    (theory Sig syms).normTerm t = dhmNorm syms t := rfl

theorem theory_freshSafe (syms : Symbols Sig.toGTermSignature) :
    (theory Sig syms).freshSafe = false := rfl

/-- **The carrier represents precisely the equation closure** of the DH monoid:
equality of normal forms is equality modulo AC and the four rules. -/
theorem theory_termEq_iff (syms : Symbols Sig.toGTermSignature) (s t : Sig.GTerm) :
    (theory Sig syms).TermEq s t ↔ EquationalEq (eqs syms) s t :=
  GTheory.ofRTheory_termEq_iff _ s t

theorem theory_isNormalizingFor (syms : Symbols Sig.toGTermSignature) :
    IsNormalizingFor (eqs syms) (theory Sig syms).normTerm :=
  dhmNorm_isNormalizingFor syms

/-- The witness against the strong freshness law: `exp(~n, one)` normalizes to `~n`. -/
theorem normTerm_exp_one (syms : Symbols Sig.toGTermSignature) (n : Nat) :
    (theory Sig syms).normTerm (.func syms.exp [.fresh n, .func syms.one []]) = .fresh n := by
  show norm (top syms) _ = _
  rw [norm_func]
  simp only [List.map_cons, List.map_nil, norm_fresh, norm_func, top_nil, top_exp]
  exact expTop_one _

/-- **The carrier is not `FreshSafe`**: only the weak freshness law holds. -/
theorem theory_not_freshSafe (syms : Symbols Sig.toGTermSignature) :
    ¬ (theory Sig syms).FreshSafe := by
  intro h
  exact h syms.exp [.fresh 0, .func syms.one []] (by rw [normTerm_exp_one]; trivial)


/-- The DH monoid, as a `ModuloTheory`: its equations. -/
@[instance_reducible] def moduloTheory (registry : GRuleRegistry Sig)
    (syms : Symbols Sig.toGTermSignature) : ModuloTheory registry where
  equations := eqs syms

/-- Its normalizer decides its equations. -/
theorem lawfulCarrier (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] {syms : Symbols Sig.toGTermSignature}
    (heq : ModuloTheory.equations registry = eqs syms)
    (hth : registry.theory = theory Sig syms) : LawfulCarrier registry :=
  .ofCarrier registry _ hth (by rw [heq]; exact theory_isNormalizingFor syms)
    (fun _ => rfl) (fun _ => rfl)

end Tamalean.Metatheory.Theories.DHMonoid
