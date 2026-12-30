module

public import Tamalean.Metatheory.Theories.NormalForm.RingProduct
public import Tamalean.Metatheory.Theories.DHModule.Group
public import Tamalean.Metatheory.Theories.DHModule.Deduction

/-!
# The module's ring, in a model's carrier

At `add`, `neg`, `zero`, `mult` and `one` the carrier of a model over the module computes the
module's ring (`RingCarrier`), so it is a carrier of the commutative ring (`RingCarrier.ring`),
at which the closure at `mult` is any such ring's (`NormalForm/RingProduct.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule
open Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization

/-- The ring's five symbols, at which a carrier over the module normalizes as the module does. -/
def RingSym {TSig : GTermSignature} (S : Symbols TSig) (f : TSig.FunSym) : Prop :=
  f = S.add ∨ f = S.neg ∨ f = S.zero ∨ f = S.mult ∨ f = S.one

section Layers

variable {TSig : GTermSignature}


/-- **A rewrite theory over the module's ring** at `S`: at the ring's symbols, which are symbols
of its theory, it normalizes as the module does. -/
structure OverRing (R : RTheory TSig) (S : Symbols TSig) : Prop where
  top : ∀ f args, RingSym S f → R.top f args = top S f args
  inTheory : ∀ f, RingSym S f → R.isOpaque f = false

/-- **The module's table is over its ring**: away from `gmult` the engine's normalizer is the
table's (`top_eq_off`). -/
theorem table_overRing [Destructors TSig] (S : Symbols TSig) : OverRing (NormalizedEquationalTheory.rtheory S) S where
  top f args hf := (top_eq_off S f args fun h => ne_gmult S (by unfold RingSym at hf; tauto) h.1).symm
  inTheory f hf := by
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_add S)
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_neg S)
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_zero S)
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_mult S)
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_one S)

/-- The layer of a model's equations keeps the module's ring. -/
theorem OverRing.withDestructors {R : RTheory TSig} {S : Symbols TSig} (h : OverRing R S)
    (D : DestructorRules TSig) (hc : R.Composable) (hd : D.DisjointFrom R) :
    OverRing (RTheory.withDestructors R D hc hd) S where
  top f args hf := by
    show destrTop R D f args = _
    rw [destrTop_of_none R D (ruleFor_of_inTheory R D hd (h.inTheory f hf))]
    exact h.top f args hf
  inTheory f hf := by simp [RTheory.withDestructors, destrOpaque, h.inTheory f hf]

theorem OverRing.toOverModule {R : RTheory TSig} {S : Symbols TSig} (h : OverRing R S) :
    OverModule R S where
  top f args hf := h.top f args (by rcases hf with h | h | h <;> simp [RingSym, h])
  inTheory f hf := h.inTheory f (by rcases hf with h | h | h <;> simp [RingSym, h])

/-- The constructor computes the ring's operations. -/
theorem OverRing.ringOps {R : RTheory TSig} {S : Symbols TSig} (h : OverRing R S) :
    ExpRing.RingOps S.toRing R.top where
  add a b := (h.top _ _ (.inl rfl)).trans ((Theories.DHModule.ringOps S).add a b)
  neg a := (h.top _ _ (.inr (.inl rfl))).trans ((Theories.DHModule.ringOps S).neg a)
  mult a b := (h.top _ _ (.inr (.inr (.inr (.inl rfl))))).trans ((Theories.DHModule.ringOps S).mult a b)
  zero := (h.top _ _ (.inr (.inr (.inl rfl)))).trans (Theories.DHModule.ringOps S).zero
  one := (h.top _ _ (.inr (.inr (.inr (.inr rfl))))).trans (Theories.DHModule.ringOps S).one

end Layers

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The carrier computes the module's ring**: it is a rewrite theory's over it. -/
def RingCarrier (T : GTheory Sig) (S : Symbols Sig.toGTermSignature) : Prop :=
  ∃ R : RTheory Sig.toGTermSignature, T = GTheory.ofRTheory R ∧ OverRing R S

theorem RingCarrier.toModule {T : GTheory Sig} {S : Symbols Sig.toGTermSignature}
    (h : RingCarrier T S) : ModuleCarrier T S := by
  obtain ⟨R, rfl, hR⟩ := h
  exact ⟨R, rfl, hR.toOverModule⟩

/-- **The carrier computes the commutative ring.** -/
theorem RingCarrier.ring {T : GTheory Sig} {S : Symbols Sig.toGTermSignature}
    (h : RingCarrier T S) : NormalForm.RingCarrier T S.toRing := by
  obtain ⟨R, rfl, hR⟩ := h
  exact ⟨R, rfl, hR.ringOps⟩

omit [Destructors Sig.toGTermSignature] in
/-- The arities of `mult` and `one`. -/
theorem DeductionRequirements.arities_mult (S : Symbols Sig.toGTermSignature) :
    Sig.funArity S.mult = 2 ∧ Sig.funArity S.one = 0 := by
  have h := S.arities
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

open Tamalean.Metatheory.Theories.NormalForm in
/-- **The closure at `mult`**, over the module's symbols: the ring's (`Requirements.multCloses`). -/
theorem DeductionRequirements.multCloses {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature} (C : DeductionRequirements registry S)
    (hmod : RingCarrier registry.theory S) (hring : ∀ f, RingSym S f → C.normal.inT f = true)
    {M : Mode registry C.tests} (hadd : M.ClosesAt S.add) : M.ClosesAt S.mult :=
  NormalForm.Requirements.multCloses C hmod.ring hring (notFollows_ring S) hadd

end Tamalean.Metatheory.Theories.DHModule
