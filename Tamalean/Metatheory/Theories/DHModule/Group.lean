module

public import Tamalean.Metatheory.Theories.DHModule.RTheory
public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Metatheory.Theories.DHGroup.Signed
public import Tamalean.Metatheory.Theories.DHModule.NormalForm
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
open Tamalean.Spec.Theories.DHModule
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

theorem rtheory_overModule (S : Symbols TSig) : OverModule (rtheory S) S where
  top _ _ _ := rfl
  inTheory f hf := by rcases hf with rfl | rfl | rfl <;> simp [rtheory, opaqueGate]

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

namespace ModuleCarrier

variable {T : GTheory Sig} {S : Symbols Sig.toGTermSignature} (h : ModuleCarrier T S)
include h

theorem normTerm_add (a b : Sig.GTerm) :
    T.normTerm (.func S.add [a, b]) = gmul S.add S.neg S.zero (T.normTerm a) (T.normTerm b) := by
  obtain ⟨R, rfl, hR⟩ := h
  show norm R.top _ = _
  rw [norm_func, List.map_cons, List.map_cons, List.map_nil, hR.top _ _ (.inl rfl), top_add]
  rfl

theorem normTerm_neg (a : Sig.GTerm) :
    T.normTerm (.func S.neg [a]) = ginv S.add S.neg S.zero (T.normTerm a) := by
  obtain ⟨R, rfl, hR⟩ := h
  show norm R.top _ = _
  rw [norm_func, List.map_cons, List.map_nil, hR.top _ _ (.inr (.inl rfl)), top_neg]
  rfl

theorem normTerm_zero : T.normTerm (.func S.zero []) = .func S.zero [] := by
  obtain ⟨R, rfl, hR⟩ := h
  show norm R.top _ = _
  rw [norm_func, List.map_nil, hR.top _ _ (.inr (.inr rfl))]
  rfl

/-- **A normal form is the normal form of its signed bag** at `(add, neg, zero)`. -/
theorem gNF_gflat {t : Sig.GTerm} (ht : T.normTerm t = t) :
    gNF S.add S.neg S.zero (gflat S.add S.neg S.zero t) = t := by
  have hsub : ∀ u : Sig.GTerm, u.IsSubterm t → T.normTerm u = u :=
    fun _ hu => T.subtermNormal _ _ ht hu
  match t, ht, hsub with
  | .func f args, ht, hsub =>
    by_cases h₁ : f = S.add ∧ args.length = 2
    · obtain ⟨rfl, hl⟩ := h₁
      match args, hl with
      | [a, b], _ =>
          have ha := hsub a (.func (by simp) (.refl a))
          have hb := hsub b (.func (by simp) (.refl b))
          rw [DHGroup.gflat_mult]
          conv => rhs; rw [← ht, h.normTerm_add, ha, hb]
          rfl
    by_cases h₂ : f = S.neg ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := h₂
      match args, hl with
      | [a], _ =>
          have ha := hsub a (.func (by simp) (.refl a))
          rw [DHGroup.gflat_inv]
          conv => rhs; rw [← ht, h.normTerm_neg, ha]
          rfl
    by_cases h₃ : f = S.zero ∧ args = []
    · obtain ⟨rfl, rfl⟩ := h₃
      rw [DHGroup.gflat_one]
      rfl
    rw [DHGroup.gflat_atom (DHGroup.isGAtom_func h₁ h₂ h₃)]
    rfl
  | .fresh n, _, _ => rfl
  | .const c, _, _ => rfl
  | .metaVar e, _, _ => exact e.elim

/-- `-(-b)` is `b`, for a normal form `b`. -/
theorem normTerm_neg_neg {b : Sig.GTerm} (hb : T.normTerm b = b) :
    T.normTerm (.func S.neg [T.normTerm (.func S.neg [b])]) = b := by
  rw [h.normTerm_neg (T.normTerm (.func S.neg [b])), T.normTerm_idempotent, h.normTerm_neg b, hb]
  conv => rhs; rw [← h.gNF_gflat hb]
  refine DHGroup.gNF_congr (fun x => ?_)
  have hc := DHGroup.coef_ginv (mult := S.add) (inv := S.neg) (one := S.zero) x b
  simp only [DHGroup.coef] at hc
  rw [DHGroup.gcoef_swap, hc]
  omega

/-- `-(a + b)` is `-a + -b`, for normal forms `a` and `b`. -/
theorem normTerm_neg_add {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b) :
    T.normTerm (.func S.neg [T.normTerm (.func S.add [a, b])]) =
      T.normTerm (.func S.add [T.normTerm (.func S.neg [a]), T.normTerm (.func S.neg [b])]) := by
  have hl : T.normTerm (.func S.neg [T.normTerm (.func S.add [a, b])]) =
      ginv S.add S.neg S.zero (gmul S.add S.neg S.zero a b) := by
    rw [h.normTerm_neg (T.normTerm (.func S.add [a, b])), T.normTerm_idempotent,
      h.normTerm_add a b, ha, hb]
  have hr : T.normTerm (.func S.add [T.normTerm (.func S.neg [a]), T.normTerm (.func S.neg [b])]) =
      gmul S.add S.neg S.zero (ginv S.add S.neg S.zero a) (ginv S.add S.neg S.zero b) := by
    rw [h.normTerm_add, T.normTerm_idempotent (.func S.neg [a]),
      T.normTerm_idempotent (.func S.neg [b]), h.normTerm_neg a, h.normTerm_neg b, ha, hb]
  rw [hl, hr]
  refine DHGroup.gNF_congr (fun x => ?_)
  have h1 := DHGroup.coef_gmul (mult := S.add) (inv := S.neg) (one := S.zero) x a b
  have h2 := DHGroup.coef_ginv (mult := S.add) (inv := S.neg) (one := S.zero) x a
  have h3 := DHGroup.coef_ginv (mult := S.add) (inv := S.neg) (one := S.zero) x b
  simp only [DHGroup.coef] at h1 h2 h3
  rw [DHGroup.gcoef_swap, DHGroup.gcoef_gadd, h1, h2, h3]
  omega

/-- `-zero` is `zero`. -/
theorem normTerm_neg_zero :
    T.normTerm (.func S.neg [.func S.zero []]) = .func S.zero [] := by
  rw [h.normTerm_neg, h.normTerm_zero, ginv, DHGroup.gflat_one]
  rfl

/-- **The negation of an atom of the sum is its own normal form.** -/
theorem normTerm_neg_atom {a : Sig.GTerm} (ha : T.normTerm a = a)
    (hat : IsGAtom S.add S.neg S.zero a) : T.normTerm (.func S.neg [a]) = .func S.neg [a] := by
  rw [h.normTerm_neg, ha, ginv, DHGroup.gflat_atom hat]
  rfl

end ModuleCarrier

end Tamalean.Metatheory.Theories.DHModule
