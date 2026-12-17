module

public import Tamalean.Metatheory.Theory.LocalSwap
public import Tamalean.Metatheory.Textbook.DestructorConstructions.Union

/-!
# The swap's law and `DestructorNormal` of a layered theory, from its laws in local form

Each builtin proves the swap's law of its own carrier today (`Xor.Swap.swapLaw`,
`DHGroup.Swap.swapLaw`, `DHModule.Swap.swapLaw`, and for multiset union
`GTheory.laws_addGround_theory`).  The only part of that law that depends on the theory is its
`theory` field.  Here the whole law is proved once, for every rewrite theory `R` under a
destructor layer whose symbols have their laws in local form or are unions
(`RTheory.SwapAtEach`): `GTheory.swapLaw_withDestructors`, and from it the carrier's
`DestructorNormal` (`GTheory.destructorNormal_of_swapAtEach`), which the bridge from the textbook
attacker reads.

A union of builtins has `SwapAtEach` from its components' (`Join.swapAtEach`), so its carrier gets
both with no proof of its own.  Nothing in the search or the frontend uses these theorems yet: the
frontend still declares each builtin's own carrier law.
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

end Tamalean.Engine
