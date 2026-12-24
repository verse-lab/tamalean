module

public import Tamalean.Metatheory.Theories.DHGroup.SymbolNormalizer
import Tamalean.Metatheory.Normalized.ModuloTheorySound
public import Tamalean.Metatheory.Theory.RTheorySound
public import Tamalean.Metatheory.Theory.VariantsSound
public import Tamalean.Engine.Normalized.LawfulCarrier
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
public import Mathlib.Data.Finset.Basic

public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The DH group theory carrier

`Tamalean.Metatheory.Theories.DHGroup.theory Sig syms` is the engine's rewrite-modulo-AC carrier
`GTheory.ofRTheory` at `rtheory syms`: `exp`, associative-commutative `mult` with inverse
`inv` and unit `one`, and `DH-neutral` — Tamarin's full `diffie-hellman` theory
(`Engine/Theory/DHGroupNormalize.lean`: AC for `mult` and the thirteen rules).

The carrier *means* the stated equations: `theory_termEq_iff` identifies its term
equality with the equation closure `EquationalEq (eqs syms)`, by the certificate
`top_cert`.  The unit law `exp(x, one) = x` (and every cancellation law) breaks the
strong freshness law (`theory_not_freshSafe`, at `x := ~n`), so the carrier is not
`freshSafe`: only the weak law holds (`GTheory.normFreshOccurs`).
-/

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.SymbolNormalizer (actionTable actionUnitExponent actionNeutralBase
  actionCollapse actionTower actionIrreducible)
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Spec.Theories.DHGroup
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The DH group theory** over the symbols `syms`. -/
@[expose] def theory (Sig : GProtocolSignature) [Destructors Sig.toGTermSignature]
    (syms : Symbols Sig.toGTermSignature) : GTheory Sig :=
  GTheory.ofRTheory (rtheory syms)

theorem theory_normTerm (syms : Symbols Sig.toGTermSignature) (t : Sig.GTerm) :
    (theory Sig syms).normTerm t = dhgNorm syms t := rfl

theorem theory_freshSafe (syms : Symbols Sig.toGTermSignature) :
    (theory Sig syms).freshSafe = false := rfl

/-- **The carrier represents precisely the equation closure** of the DH group:
equality of normal forms is equality modulo AC and the thirteen rules. -/
theorem theory_termEq_iff (syms : Symbols Sig.toGTermSignature) (s t : Sig.GTerm) :
    (theory Sig syms).TermEq s t ↔ EquationalEq (EquationalTheory.equations syms) s t :=
  GTheory.ofRTheory_termEq_iff _ s t

theorem theory_isNormalizingFor (syms : Symbols Sig.toGTermSignature) :
    IsNormalizingFor (EquationalTheory.equations syms) (theory Sig syms).normTerm :=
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


/-- **The variants of exponentiation are consequences of the DH equations in every theory that
extends them** (`SymbolVariants.SoundModulo`): each case is an instance of the DH equations.  The
exponent `one` is rule 1, the base `DH-neutral` rule 2, an exponentiation of an exponentiation
rule 3, followed by rule 1 where the side equation cancels the exponents, and an irreducible
application is itself.  Each step reads the side equation modulo the extension, so the table
stays sound under a layer of the model's own equations
(`RTheory.withDestructors_variants_soundModulo`). -/
theorem expVariants_soundModulo (syms : Symbols Sig.toGTermSignature) :
    (expVariants syms).SoundModulo (EquationalTheory.equations syms) := by
  intro E hsub
  have rule : ∀ {lhs rhs : GTermPattern Sig.toGTermSignature}, (lhs, rhs) ∈ eqsWithoutAC syms →
      (lhs, rhs) ∈ E := fun h => hsub (List.mem_append_right _ h)
  have h1 := rule (lhs := .func syms.exp [.metaVar ⟨0⟩, .func syms.one []])
    (rhs := .metaVar ⟨0⟩) (by simp [eqsWithoutAC])
  have h2 := rule (lhs := .func syms.exp [.func syms.neutral [], .metaVar ⟨0⟩])
    (rhs := .func syms.neutral []) (by simp [eqsWithoutAC])
  have h3 := rule
    (lhs := .func syms.exp [.func syms.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩])
    (rhs := .func syms.exp [.metaVar ⟨0⟩, .func syms.mult [.metaVar ⟨1⟩, .metaVar ⟨2⟩]])
    (by simp [eqsWithoutAC])
  intro c hc σ heqs
  simp only [expVariants, actionTable, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · -- `exp(?0, one)` is `?0`
    simpa [expVariants, actionTable, actionUnitExponent, mv] using EquationalEq.equation h1 σ
  · -- `exp(DH-neutral, ?1)` is `DH-neutral`
    simpa [expVariants, actionTable, actionNeutralBase, mv] using
      EquationalEq.equation h2 fun _ => σ ⟨1⟩
  · -- `exp(exp(?0, ?1), ?2)` is `exp(?0, ?1·?2)`, which is `exp(?0, one)`, which is `?0`
    have he := heqs (.func syms.mult [mv 1, mv 2], .func syms.one []) (by simp [actionCollapse])
    have h3' := EquationalEq.equation h3 σ
    have h1' := EquationalEq.equation h1 σ
    simp only [expVariants, actionTable, actionCollapse, mv, List.map_cons, List.map_nil,
      GTermPattern.eval_func, GTermPattern.eval_metaVar] at he h3' h1' ⊢
    refine .trans h3' (.trans (.congr (.cons (.refl _) (.cons he .nil))) ?_)
    simpa using h1'
  · -- `exp(exp(?0, ?1), ?2)` is `exp(?0, ?1·?2)`, which is `exp(?0, ?3)`
    have he := heqs (mv 3, .func syms.mult [mv 1, mv 2]) (by simp [actionTower])
    have h3' := EquationalEq.equation h3 σ
    simp only [expVariants, actionTable, actionTower, mv, List.map_cons, List.map_nil,
      GTermPattern.eval_func, GTermPattern.eval_metaVar] at he h3' ⊢
    exact .trans h3' (.congr (.cons (.refl _) (.cons (.symm he) .nil)))
  · -- an irreducible application is itself
    exact .refl _

/-- **The variants of exponentiation say what the application is** (`SymbolVariants.Sound`):
they are consequences of the DH equations (`expVariants_soundModulo`), which the carrier decides
(`theory_isNormalizingFor`). -/
theorem expVariants_sound (syms : Symbols Sig.toGTermSignature) :
    (expVariants syms).Sound (theory Sig syms).normTerm :=
  (expVariants_soundModulo syms).sound (theory_isNormalizingFor syms)

/-- **Every table of the DH group's rewrite theory is a consequence of its equations in every
theory that extends them** (`SymbolVariants.SoundModulo`): its one table, the variants of
exponentiation (`expVariants_soundModulo`).  A model's carrier layers its own equations on it,
and its tables stay sound (`RTheory.withDestructors_variants_soundModulo`). -/
theorem rtheory_variants_soundModulo (syms : Symbols Sig.toGTermSignature) :
    ∀ V ∈ (rtheory syms).variants, V.SoundModulo (rtheory syms).equations := by
  intro V hV
  have hV' : V = expVariants syms :=
    List.mem_singleton.mp (rtheory_variants syms ▸ (hV : V ∈ (rtheory syms).variants))
  subst hV'
  exact expVariants_soundModulo syms

/-- **Every table of the DH group carrier says what the application is**: its one table, the
variants of exponentiation (`expVariants_sound`). -/
theorem theory_variants_sound (syms : Symbols Sig.toGTermSignature) :
    ∀ V ∈ (theory Sig syms).variants, V.Sound (theory Sig syms).normTerm := by
  intro V hV
  have h : V ∈ (rtheory syms).variants ++ (rtheory syms).topVariants := hV
  rw [rtheory_variants, show (rtheory syms).topVariants = [] from rfl] at h
  obtain rfl : V = expVariants syms := by simpa using h
  exact expVariants_sound syms

/-- Tamarin's full DH theory, as a `ModuloTheory`: its equations. -/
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

end Tamalean.Metatheory.Theories.DHGroup
