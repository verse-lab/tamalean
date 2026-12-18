module

public import Tamalean.Metatheory.Theory.LocalSwap
public import Tamalean.Metatheory.Textbook.DestructorConstructions.Union

/-!
# The swap's law and `DestructorNormal` of a layered theory, from its laws in local form

The only part of the swap's law of a carrier that depends on the theory is its `theory` field.
Here the whole law is proved once, for every rewrite theory `R` under a destructor layer whose
symbols have their laws in local form or are unions (`RTheory.SwapAtEach`; a composable theory
has it, `RTheory.Composable.swapAtEach`): `GTheory.swapLaw_withDestructors`, and from it the
carrier's `DestructorNormal` (`GTheory.destructorNormal_of_swapAtEach`, and
`GTheory.destructorNormal_addGround_of_swapAtEach` with ground equations in the layer), which the
bridge from the textbook attacker reads.  The frontend emits them for its cancelling builtins.

A union of builtins has `SwapAtEach` from its components' (`Join.swapAtEach`), so its carrier gets
both with no proof of its own.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The swap's law of the carrier of a destructor layer over any theory** whose symbols have
their laws, are constructors, and whose destructor rules are at destructors. -/
theorem GTheory.swapLaw_withDestructors (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hTd : ∀ f, R.isOpaque f = false → Sig.isDestructor f = false)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) (hsw : R.SwapAtEach) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).SwapLaw (fun f => !R.isOpaque f) []
    where
  fresh _ := rfl
  const _ := rfl
  sub _ _ h _ ha := isNormalized_of_subterm (destrTop_topCanon R D hc hd) (.func ha (.refl _)) h
  shape := by simp
  theory_ctor f hf := hTd f (by simpa using hf)
  ctor f hf hth args hargs := by
    left
    have hop : R.isOpaque f = true := by simpa using hth
    have hDc : D.ruleFor f = none := by
      cases h : D.ruleFor f with
      | none => rfl
      | some r =>
          obtain ⟨hr, rfl⟩ := D.ruleFor_some h
          rw [(List.all_eq_true.mp hDd) r hr] at hf
          cases hf
    have hmap : args.map (norm (destrTop R D)) = args := by
      conv_rhs => rw [← List.map_id args]
      exact List.map_congr_left hargs
    show norm (destrTop R D) (.func f args) = _
    rw [norm_func, hmap, destrTop_of_none R D hDc]
    exact top_opaque_id R hop fun a ha =>
      canon_c_to_r R D hd ((hargs a ha : norm (destrTop R D) a = a) ▸
        Normalization.canon_norm (destrTop_topCanon R D hc hd) a)
  complete := by simp
  theory f hf β hβ args hargs := by
    have hf' : R.isOpaque f = false := by simpa using hf
    have hβ' : ∀ g, R.isOpaque g = false → ∀ args, β (.func g args) = .func g (args.map β) :=
      fun g hg => hβ g (by simp [hg])
    rcases hsw f hf' with hl | hu
    · exact RTheory.withDestructors_swap R D hc hd hl β hβ' args hargs
    · exact (RTheory.withDestructors_unionAt R D hc hd hu).swap_theory (hβ' f hf') args hargs

/-- **`DestructorNormal` of the carrier, for any theory whose symbols have their swap laws.** -/
theorem GTheory.destructorNormal_of_swapAtEach (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) (hsw : R.SwapAtEach) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).DestructorNormal D :=
  GTheory.destructorNormal_withDestructors R D hc hd hRd
    ⟨_, _, GTheory.swapLaw_withDestructors R D hc hd
      (fun f hf => by
        cases h : Sig.isDestructor f with
        | false => rfl
        | true => rw [hRd f h] at hf; cases hf)
      hDd hsw⟩

/-- **…and with ground equations in the layer too** (`GTheory.swapLaw_addGround`). -/
theorem GTheory.destructorNormal_addGround_of_swapAtEach (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (h : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head))
    (hc : R.Composable) (hd : (D.addGround G h).DisjointFrom R)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hshape : G.rules.all GRewriteRule.groundShapeB = true) (hsw : R.SwapAtEach) :
    (GTheory.ofRTheory (RTheory.withDestructors R (D.addGround G h) hc hd)).DestructorNormal D :=
  have hl := GTheory.swapLaw_addGround R D G h hc hd hDd hshape hRd
    fun f hf β hβ args hargs => by
      have hf' : R.isOpaque f = false := by simpa using hf
      have hβ' : ∀ g, R.isOpaque g = false → ∀ args,
          β (.func g args) = .func g (args.map β) := fun g hg => hβ g (by simp [hg])
      rcases hsw f hf' with hs | hu
      · exact RTheory.withDestructors_swap _ _ hc hd hs β hβ' args hargs
      · exact (RTheory.withDestructors_unionAt _ _ hc hd hu).swap_theory (hβ' f hf') args hargs
  ⟨hl.1, _, _, hl.2⟩

end Tamalean.Engine
