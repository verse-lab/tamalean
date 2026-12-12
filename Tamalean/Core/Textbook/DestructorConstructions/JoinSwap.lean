module

public import Tamalean.Core.Theory.Join
public import Tamalean.Core.Textbook.DestructorConstructions.Union

/-!
# PROTOTYPE: the swap's law and `DestructorNormal` of any layered theory, from local laws

Scratch branch `combinations-proto`.  Today each builtin proves the swap's law of its own carrier
(`Xor.Swap.swapLaw`, `DHGroup.Swap.swapLaw`, the union's `GTheory.laws_addGround_theory`).  The
only part that depends on the theory is the `theory` field.  Here it is proved once, for every
rewrite theory `R` under a destructor layer, from a law at each symbol of `R`: the local swap law
(`RTheory.LocalSwapAt`, xor's and Diffie–Hellman's) or a union (`RTheory.UnionAt`, multiset's).
So a union of builtins (`RTheory.join`) gets its law with no further proof.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

variable {Sig : GProtocolSignature}

/-- **Each symbol of the theory has its swap law**, locally or as a union. -/
def RTheory.SwapAtEach (R : RTheory Sig.toGTermSignature) : Prop :=
  ∀ f, R.isOpaque f = false → R.LocalSwapAt f ∨ R.UnionAt f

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

namespace Join

variable {R₁ R₂ : RTheory Sig.toGTermSignature}

/-- **The swap laws of a union, from its components'.** -/
theorem swapAtEach (hd : R₁.Disjoint R₂) (hc₁ : R₁.Composable) (hc₂ : R₂.Composable)
    (ha₁ : ACInTheory R₁) (ha₂ : ACInTheory R₂) (h₁ : R₁.SwapAtEach) (h₂ : R₂.SwapAtEach) :
    (RTheory.join R₁ R₂ hd hc₁ hc₂ ha₁ ha₂).SwapAtEach := by
  intro f hf
  change joinOpaque R₁ R₂ f = false at hf
  cases hf₁ : R₁.isOpaque f with
  | false =>
      rcases h₁ f hf₁ with h | h
      · exact .inl (localSwapAt_left hd hc₁ hc₂ ha₁ ha₂ h)
      · exact .inr (unionAt_left hd hc₁ hc₂ ha₁ ha₂ h)
  | true =>
      have hf₂ : R₂.isOpaque f = false := by simpa [joinOpaque, hf₁] using hf
      rcases h₂ f hf₂ with h | h
      · exact .inl (localSwapAt_right hd hc₁ hc₂ ha₁ ha₂ h)
      · exact .inr (unionAt_right hd hc₁ hc₂ ha₁ ha₂ h)

end Join

end Tamalean.Core
