module

public import Tamalean.Metatheory.Theories.Builtins
public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Metatheory.Theories.DHGroup.Signed
public import Tamalean.Metatheory.Theories.DHModule.NormalForm
public import Tamalean.Metatheory.Theories.NormalForm.Group
import Tamalean.Metatheory.Theory.NormalizationSpecSound

/-!
# The module's additive group, in a model's carrier

At `add`, `neg` and `zero` the carrier of a model over the module (the module with the model's
equations layered on it) computes the additive group's normal form (`ModuleCarrier`: `gmul`,
`ginv`), so its normal forms obey the group's laws, read off the signed bags' coefficients
(`DHGroup.coef`): a normal form is the normal form of its own signed bag (`gNF_gflat`), `-(-b)`
is `b` (`normTerm_neg_neg`), `-(a + b)` is `-a + -b` (`normTerm_neg_add`), and the negation of
an atom of the sum is its own normal form (`normTerm_neg_atom`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule
open Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.DHGroup (SBag gflat gNF gmul ginv gadd)
open Tamalean.Metatheory.Theories.DHGroup (IsGAtom gcoef coef)

section Layers

variable {TSig : GTermSignature} [Destructors TSig]

/-- **A rewrite theory over the module's additive group** at `S`: at `add`, `neg` and `zero`,
which are symbols of its theory, it normalizes as the module does. -/
structure OverModule (R : RTheory TSig) (S : Symbols TSig) : Prop where
  top : ∀ f args, (f = S.add ∨ f = S.neg ∨ f = S.zero) → R.top f args = top S f args
  inTheory : ∀ f, (f = S.add ∨ f = S.neg ∨ f = S.zero) → R.isOpaque f = false

omit [Destructors TSig] in
/-- The module's symbols other than `gmult` are not `gmult`. -/
theorem ne_gmult (S : Symbols TSig) {f : TSig.FunSym}
    (h : f = S.add ∨ f = S.neg ∨ f = S.zero ∨ f = S.mult ∨ f = S.one ∨ f = S.exp ∨
      f = S.neutral) : f ≠ S.gmult := by
  have hd := S.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro he <;> simp [he] at hd

/-- **The module's table is over its additive group**: away from `gmult` the engine's
normalizer is the table's (`top_eq_off`). -/
theorem table_overModule (S : Symbols TSig) :
    OverModule (NormalizedEquationalTheory.rtheory S) S where
  top f args hf := (top_eq_off S f args fun h => ne_gmult S (by tauto) h.1).symm
  inTheory f hf := by
    rcases hf with rfl | rfl | rfl
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_add S)
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_neg S)
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_zero S)

/-- The layer of a model's equations keeps the module's additive group. -/
theorem OverModule.withDestructors {R : RTheory TSig} {S : Symbols TSig} (h : OverModule R S)
    (D : DestructorRules TSig) (hc : R.Composable) (hd : D.DisjointFrom R) :
    OverModule (RTheory.withDestructors R D hc hd) S where
  top f args hf := by
    show destrTop R D f args = _
    rw [destrTop_of_none R D (ruleFor_of_inTheory R D hd (h.inTheory f hf))]
    exact h.top f args hf
  inTheory f hf := by simp [RTheory.withDestructors, destrOpaque, h.inTheory f hf]

end Layers

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The carrier computes the module's additive group**: it is a rewrite theory's over it. -/
def ModuleCarrier (T : GTheory Sig) (S : Symbols Sig.toGTermSignature) : Prop :=
  ∃ R : RTheory Sig.toGTermSignature, T = GTheory.ofRTheory R ∧ OverModule R S

/-- The module's additive group, as a group's three symbols. -/
@[reducible] def _root_.Tamalean.Engine.Theories.DHModule.Symbols.toGroupSyms {TSig : GTermSignature}
    (S : Symbols TSig) : NormalForm.GroupSyms TSig where
  add := S.add
  neg := S.neg
  zero := S.zero
  arities := by
    have h := S.arities
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, trivial⟩
  distinct := by
    have h := S.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h ⊢
    tauto

instance {TSig : GTermSignature} :
    Coe (Symbols TSig) (NormalForm.GroupSyms TSig) := ⟨Symbols.toGroupSyms⟩

/-- **The carrier computes the module's additive group.** -/
theorem ModuleCarrier.group {T : GTheory Sig} {S : Symbols Sig.toGTermSignature}
    (h : ModuleCarrier T S) : NormalForm.GroupNormal T S where
  normTerm_add a b := by
    obtain ⟨R, rfl, hR⟩ := h
    show norm R.top _ = _
    dsimp only [Symbols.toGroupSyms]
    rw [norm_func, List.map_cons, List.map_cons, List.map_nil, hR.top _ _ (.inl rfl), top_add]
    rfl
  normTerm_neg a := by
    obtain ⟨R, rfl, hR⟩ := h
    show norm R.top _ = _
    dsimp only [Symbols.toGroupSyms]
    rw [norm_func, List.map_cons, List.map_nil, hR.top _ _ (.inr (.inl rfl)), top_neg]
    rfl
  normTerm_zero := by
    obtain ⟨R, rfl, hR⟩ := h
    show norm R.top _ = _
    dsimp only [Symbols.toGroupSyms]
    rw [norm_func, List.map_nil, hR.top _ _ (.inr (.inr rfl))]
    rfl
  acCanon_neg a ha := by
    have ha' := (GTheory.acCanon_law T).normal a
    rw [ha] at ha'
    obtain ⟨R, rfl, -⟩ := h
    show AC.acNorm R.ac _ = _
    dsimp only [Symbols.toGroupSyms]
    rw [AC.acNorm_func_id R.ac S.neg [a] (.inr (by simp))]
    simp only [List.map_cons, List.map_nil]
    rw [show AC.acNorm R.ac a = a from ha']

end Tamalean.Metatheory.Theories.DHModule
