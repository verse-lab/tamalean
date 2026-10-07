import Tamalean.Core.FullAttacker.Swap
import Tamalean.Core.Theory.UnionNormalForm

/-!
# The builtins' laws for the swap

The swap of a trace's stuck terms with stand-ins is a renaming of normal forms once followed by
normalization (`GTheory.SwapLaw.renaming`), when normalization at each symbol of the model's
theory commutes, up to normalization, with every map of terms that commutes with the theory's
symbols (`GTheory.SwapLaw.theory`): the theory's normal forms are arrangements of their elements,
whatever the elements are.  This file proves that law for the builtins.

**Multiset union** (`RTheory.UnionAt.swap_theory`).  The normal form of a union `u(x, y)` is the
comb over the sorted elements of the normal forms of `x` and `y` (`UnionNormalForm.lean`), so it
depends only on the multiset of those elements.  A map that commutes with `u` sends the comb over
the elements `e₁, …, eₙ` to the comb over their images, whose normal form is the comb over the
sorted elements of the normal forms of the images (`bag_norm_rebuild`), and the elements of the
normal form of `u(β a, β b)`, for normal `a` and `b`, are the same multiset
(`bag_norm_map`).  A union's normal form is again a union (`RTheory.UnionAt.roots`).
-/

namespace Tamalean.Core

open Normalization

namespace RTheory.UnionAt

variable {TSig : GTermSignature} {R : RTheory TSig} {u : TSig.FunSym} (h : R.UnionAt u)
include h

/-- The elements of the normal form of a union are those of its parts' normal forms. -/
theorem bag_norm_perm (x y : GTerm TSig) :
    (AC.bag u (norm R.top (.func u [x, y]))).Perm
      (AC.bag u (norm R.top x) ++ AC.bag u (norm R.top y)) := by
  obtain ⟨d, hd⟩ := h.decl
  rw [h.norm_eq, AC.bag_acTop_ac R.ac hd (canon R x) (canon R y)]
  simpa using Sorted.insertAll_perm (AC.bag u (norm R.top x) ++ AC.bag u (norm R.top y)) []

/-- **The elements of the normal form of a comb** are those of its parts' normal forms. -/
theorem bag_norm_rebuild (c : GTerm TSig) :
    ∀ cs : List (GTerm TSig), (AC.bag u (norm R.top (Spine.rebuild u c cs))).Perm
      ((c :: cs).flatMap fun e => AC.bag u (norm R.top e)) := by
  intro cs
  induction cs using Spine.snocRec with
  | nil => simp [Spine.rebuild]
  | snoc cs e ih =>
      rw [Spine.rebuild_append_one]
      refine (h.bag_norm_perm _ _).trans ?_
      rw [← List.cons_append, List.flatMap_append]
      exact ih.append (by simp)

omit h in
/-- A map that commutes with `u` maps a comb to the comb of the images. -/
theorem map_rebuild {β : GTerm TSig → GTerm TSig}
    (hβ : ∀ args, β (.func u args) = .func u (args.map β)) (c : GTerm TSig) :
    ∀ cs : List (GTerm TSig), β (Spine.rebuild u c cs) = Spine.rebuild u (β c) (cs.map β) := by
  intro cs
  induction cs using Spine.snocRec with
  | nil => rfl
  | snoc cs e ih => simp [Spine.rebuild_append_one, hβ, ih]

/-- **The elements of the normal form of the image of a normal form** are the images'. -/
theorem bag_norm_map {β : GTerm TSig → GTerm TSig}
    (hβ : ∀ args, β (.func u args) = .func u (args.map β)) (t : GTerm TSig) :
    (AC.bag u (norm R.top (β t))).Perm ((AC.bag u t).flatMap fun s => AC.bag u (norm R.top (β s))) := by
  have ht := Spine.rebuild_spineOf u t
  conv_lhs => rw [← ht, map_rebuild hβ]
  refine (h.bag_norm_rebuild _ _).trans ?_
  simp [AC.bag, List.flatMap_map]

open List in
/-- **Normalizing at a union commutes, up to normalization, with every map that commutes with
the union**, on normal arguments. -/
theorem swap_theory {β : GTerm TSig → GTerm TSig}
    (hβ : ∀ args, β (.func u args) = .func u (args.map β)) (args : List (GTerm TSig))
    (hargs : ∀ a ∈ args, norm R.top a = a) :
    norm R.top (β (norm R.top (.func u args))) = norm R.top (.func u (args.map β)) := by
  obtain ⟨d, hd⟩ := h.decl
  by_cases hlen : args.length = 2
  · match args, hlen, hargs with
    | [a, b], _, hargs =>
        have ha : norm R.top a = a := hargs a (by simp)
        have hb : norm R.top b = b := hargs b (by simp)
        obtain ⟨w₁, w₂, hw⟩ := h.isApp a b
        rw [hw, hβ, List.map_cons, List.map_cons, List.map_nil, List.map_cons, List.map_cons,
          List.map_nil, h.norm_eq, h.norm_eq]
        refine AC.acTop_ac_congr R.ac hd (Sorted.insertAll_canon ?_)
        set F := fun s => AC.bag u (norm R.top (β s))
        have hw' : norm R.top (.func u [a, b]) = .func u [w₁, w₂] := hw
        calc AC.bag u (norm R.top (β w₁)) ++ AC.bag u (norm R.top (β w₂))
            _ ~ AC.bag u (norm R.top (.func u [β w₁, β w₂])) := (h.bag_norm_perm _ _).symm
            _ = AC.bag u (norm R.top (β (.func u [w₁, w₂]))) := by rw [hβ]; rfl
            _ ~ (AC.bag u (.func u [w₁, w₂])).flatMap F := h.bag_norm_map hβ _
            _ ~ (AC.bag u a ++ AC.bag u b).flatMap F := by
                refine List.Perm.flatMap_right F ?_
                have := h.bag_norm_perm a b
                rw [hw', ha, hb] at this
                exact this
            _ = (AC.bag u a).flatMap F ++ (AC.bag u b).flatMap F := List.flatMap_append
            _ ~ AC.bag u (norm R.top (β a)) ++ AC.bag u (norm R.top (β b)) :=
                ((h.bag_norm_map hβ a).append (h.bag_norm_map hβ b)).symm
  · have hmap : args.map (norm R.top) = args := by
      conv_rhs => rw [← List.map_id args]
      exact List.map_congr_left hargs
    rw [norm_func, h.top, hmap, AC.acTop_len R.ac u args hlen, hβ]

/-- **A union's normal form is a union.** -/
theorem roots (args : List (GTerm TSig)) {g : TSig.FunSym} {bs : List (GTerm TSig)}
    (hn : norm R.top (.func u args) = .func g bs) : g = u := by
  by_cases hlen : args.length = 2
  · match args, hlen with
    | [a, b], _ =>
        obtain ⟨w₁, w₂, hw⟩ := h.isApp a b
        rw [hw] at hn
        cases hn
        rfl
  · rw [norm_func, h.top, AC.acTop_len R.ac u _ (by simpa using hlen)] at hn
    cases hn
    rfl

end RTheory.UnionAt

/-- **Every symbol of the theory of the AC engine is a union**: the symbols it declares, which
are the ones not opaque to it. -/
theorem RTheory.ofAC_unionAt_of_not_opaque {TSig : GTermSignature} (A : AC.ACSpec TSig)
    (f : TSig.FunSym) (hf : (RTheory.ofAC A).isOpaque f = false) : (RTheory.ofAC A).UnionAt f := by
  cases h : A.declFor f with
  | none => simp [RTheory.ofAC, h] at hf
  | some d => exact RTheory.ofAC_unionAt A h

end Tamalean.Core
