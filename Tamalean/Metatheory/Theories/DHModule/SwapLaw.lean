module

public import Tamalean.Metatheory.Theories.DHModule.RTheory
public import Tamalean.Metatheory.Textbook.DestructorConstructions.Requirements
-- Privately: it brings Mathlib's `MvPolynomial` notation (see the module).
import Tamalean.Metatheory.Theories.DHModule.Swap

/-!
# The module's carrier meets the law of the swap of stuck terms

The carrier's law of the swap of stuck terms, the internal step of the bridge from the textbook
attacker, for a model over `diffie-hellman-additive`: `Swap.swapLaw`, and that the carrier reads
its destructor equations (`Swap.destructorNormal`, and `Swap.destructorNormal_addGround` with
ground equations in the layer too), which the frontend gives the model's
`DestructorConstructions.Requirements` as `normal`.  The theory's law they read is
`Swap.swap_theory` (`Swap.lean`).

The proofs read `Swap.lean`, which brings Mathlib's `MvPolynomial` notation and among it the token
`~r`, so this module imports it privately; the statements need none of it, and this module is
public, so that the code the frontend emits in a model's file, which must not see that notation,
can name them.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule

open Tamalean.Spec.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted

/-! ## The carrier's law -/

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  (S : Symbols Sig.toGTermSignature)
  (D : DestructorRules Sig.toGTermSignature) (hd : D.DisjointFrom (rtheory S))

/-- **The frontend's carrier for a model over `diffie-hellman-additive` meets the swap's law**,
with the module's eight symbols as its theory and no ground equation. -/
theorem Swap.swapLaw
    (hTh : ∀ f, (rtheory S).isOpaque f = false → Sig.isDestructor f = false)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd)).SwapLaw
      (fun f => !(rtheory S).isOpaque f) [] where
  fresh _ := rfl
  const _ := rfl
  sub _ _ h _ ha := isNormalized_of_subterm
    (destrTop_topCanon _ D (rtheory_composable S) hd) (.func ha (.refl _)) h
  shape := by simp
  theory_ctor f hf := hTh f (by simpa using hf)
  ctor f hf hth args hargs := by
    left
    have hop : (rtheory S).isOpaque f = true := by simpa using hth
    have hDc : D.ruleFor f = none := by
      cases h : D.ruleFor f with
      | none => rfl
      | some r =>
          obtain ⟨hr, rfl⟩ := D.ruleFor_some h
          rw [(List.all_eq_true.mp hDd) r hr] at hf
          cases hf
    have hmap : args.map (norm (destrTop (rtheory S) D)) = args := by
      conv_rhs => rw [← List.map_id args]
      exact List.map_congr_left hargs
    show norm (destrTop (rtheory S) D) (.func f args) = _
    rw [norm_func, hmap, destrTop_of_none (rtheory S) D hDc]
    exact top_opaque_id (rtheory S) hop fun a ha =>
      canon_c_to_r (rtheory S) D hd ((hargs a ha : norm (destrTop (rtheory S) D) a = a) ▸
        Normalization.canon_norm (destrTop_topCanon _ D (rtheory_composable S) hd) a)
  complete := by simp
  theory f hf β hβ args hargs :=
    Swap.swap_theory (Swap.canon_Nm S D hd) (fun _ hg => Swap.Nm_theory S D hd hg)
      (fun g hg => hβ g (by simpa using hg)) (by simpa using hf) args hargs

/-- **The frontend's carrier for a model over `diffie-hellman-additive` reads its destructor
equations, and its only equations at constructors are the module's**
(`GTheory.DestructorNormal`). -/
theorem Swap.destructorNormal
    (hTh : ∀ f, (rtheory S).isOpaque f = false → Sig.isDestructor f = false)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd)).DestructorNormal
      D :=
  GTheory.destructorNormal_withDestructors _ D _ hd
    (fun f hf => by
      cases h : (rtheory S).isOpaque f with
      | true => rfl
      | false => rw [hTh f h] at hf; cases hf)
    ⟨_, _, Swap.swapLaw S D hd hTh hDd⟩

/-- **The frontend's carrier for a model over `diffie-hellman-additive` with ground equations**
(the layer of its destructor equations `D` and its ground equations `G` over the module) reads its
destructor equations, and its only equations at constructors are its ground ones and the module's
(`GTheory.swapLaw_addGround`, with the module's law at the layer, `Swap.swap_theory`). -/
theorem Swap.destructorNormal_addGround
    (hTh : ∀ f, (rtheory S).isOpaque f = false → Sig.isDestructor f = false)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (G : GroundRules Sig.toGTermSignature)
    (hnd : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head))
    (hdE : (D.addGround G hnd).DisjointFrom (rtheory S))
    (hshape : G.rules.all GRewriteRule.groundShapeB = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory S) (D.addGround G hnd)
      (rtheory_composable S) hdE)).DestructorNormal D :=
  have hRd : ∀ f, Sig.isDestructor f = true → (rtheory S).isOpaque f = true := fun f hf => by
    cases h : (rtheory S).isOpaque f with
    | true => rfl
    | false => rw [hTh f h] at hf; cases hf
  have h := GTheory.swapLaw_addGround (rtheory S) D G hnd (rtheory_composable S) hdE hDd
    hshape hRd (fun f hf β hβ args hargs =>
      Swap.swap_theory (Swap.canon_Nm S _ hdE) (fun _ hg => Swap.Nm_theory S _ hdE hg)
        (fun g hg => hβ g (by simpa using hg)) (by simpa using hf) args hargs)
  ⟨h.1, _, _, h.2⟩

end Tamalean.Metatheory.Theories.DHModule
