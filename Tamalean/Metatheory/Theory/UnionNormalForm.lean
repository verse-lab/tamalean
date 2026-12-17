module

import Tamalean.Metatheory.Theory.ACComposable
import Tamalean.Metatheory.ModuloE.EquationsSound
import Tamalean.Metatheory.Theory.NormalizationSpecSound
public import Tamalean.Metatheory.Theory.RootHeads

/-!
# The normal form of a union

A *union* is an associative-commutative symbol `u` without a further equation, as multiset union
is.  Its normal forms are flattened and sorted: the normal form of `u(x, y)` is the left comb over
the sorted **elements** of the normal forms of `x` and `y` (`AC.bag`), none of which is itself an
application of `u`.

The redundancy criterion for unions (`ElementsFirst`, `RedundancyUnion.lean`) and the checker's
eager splitting of a logged `KU` of a union read exactly this, as one law of the carrier:

* `GTheory.UnionCarrier T u`: the normal form of `u(x, y)` is an application of `u`, its elements
  are the elements of the normal forms of `x` and of `y`, the two parts of a union in normal form
  are in normal form, `u` is commutative, no other constructor's application normalizes to an
  application of `u`, the elements of a union in normal form are in normal form and none is a
  union, each element can be taken out of a union in normal form: the union of the element
  with the union of the others is the union again (`takeOut`), the elements of a union with
  their multiplicities are those of its parts (`bag_perm`), and a normal form is the multiset of
  its elements (`eq_of_perm`).  So a union cancels (`GTheory.UnionCarrier.cancel`), which the
  chain step at a union reads: the rest of the union is the step's second part.

The law is proved once for every rewrite theory in which `u` is such a symbol:

* `RTheory.UnionAt R u`: `u` is declared associative-commutative in `R`, it is a symbol of the
  theory, `R` normalizes at `u` as the AC engine does, and `R` sends canonical arguments to a
  canonical result.  The AC engine's own theory has it at each declared symbol
  (`RTheory.ofAC_unionAt`), and the layer of a model's equations keeps it
  (`RTheory.withDestructors_unionAt`): it has no rule at a symbol of the theory below.
* `GTheory.UnionRoots T u`: no other constructor's application normalizes to an application of
  `u`.  A rewrite theory that keeps the head of every constructor has it (`RTheory.unionRoots`,
  from `RTheory.rootsKeptB`), and so does the layer of a model's equations over one
  (`RTheory.withDestructors_unionRoots`, from `RTheory.layerRootsKeptB`): a ground rule's head
  normalizes to itself or to a constant.
* `RTheory.UnionAt.carrier`: the two together are the carrier's law.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

/-! ## The carrier's law -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
section Carrier
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **No other constructor's application normalizes to an application of `u`.** -/
def GTheory.UnionRoots (T : GTheory Sig) (u : Sig.FunSym) : Prop :=
  ∀ g : Sig.FunSym, Sig.isDestructor g = false → ∀ vs : List Sig.GTerm,
    Spine.IsApp u (T.normTerm (.func g vs)) → g = u

/-- **`u` is a union of the carrier `T`**: what the redundancy criterion for unions and the
eager splitting of a logged `KU` of a union read of the normalizer.  The elements of a term are
its flattened arguments at `u` (`AC.bag u`); a term that is no application of `u` is its own one
element. -/
structure GTheory.UnionCarrier (T : GTheory Sig) (u : Sig.FunSym) : Prop where
  /-- The normal form of a union is a union. -/
  isApp : ∀ x y : Sig.GTerm, Spine.IsApp u (T.normTerm (.func u [x, y]))
  /-- Its elements are the elements of the normal forms of its two parts. -/
  mem_bag : ∀ x y e : Sig.GTerm, e ∈ AC.bag u (T.normTerm (.func u [x, y])) ↔
    e ∈ AC.bag u (T.normTerm x) ∨ e ∈ AC.bag u (T.normTerm y)
  /-- The two parts of a union in normal form are in normal form. -/
  args_normal : ∀ b e : Sig.GTerm, T.normTerm (.func u [b, e]) = .func u [b, e] →
    T.normTerm b = b ∧ T.normTerm e = e
  /-- A union is commutative. -/
  comm : ∀ x y : Sig.GTerm, T.normTerm (.func u [x, y]) = T.normTerm (.func u [y, x])
  /-- No other constructor's application normalizes to a union. -/
  roots : T.UnionRoots u
  /-- The elements of a term in normal form are in normal form, and none is a union. -/
  elem : ∀ t e : Sig.GTerm, T.normTerm t = t → e ∈ AC.bag u t →
    T.normTerm e = e ∧ ¬ Spine.IsApp u e
  /-- **Each element can be taken out of a union in normal form**: the union of the element with
  the union of the other elements is the union.  So the union deconstruction concludes every
  element of a union from the union itself, in one step. -/
  takeOut : ∀ t e : Sig.GTerm, T.normTerm t = t → Spine.IsApp u t → e ∈ AC.bag u t →
    T.normTerm (.func u [e, AC.comb u ((AC.bag u t).erase e)]) = t
  /-- **The elements of a union, with their multiplicities**: those of the normal forms of its
  two parts, in some order. -/
  bag_perm : ∀ x y : Sig.GTerm, (AC.bag u (T.normTerm (.func u [x, y]))).Perm
    (AC.bag u (T.normTerm x) ++ AC.bag u (T.normTerm y))
  /-- **A normal form is the multiset of its elements**: two normal forms with the same elements,
  with their multiplicities, are one. -/
  eq_of_perm : ∀ t t' : Sig.GTerm, T.normTerm t = t → T.normTerm t' = t' →
    (AC.bag u t).Perm (AC.bag u t') → t = t'

/-- The law reads the term normalizer alone. -/
theorem GTheory.UnionCarrier.of_normTerm_eq {T T' : GTheory Sig} {u : Sig.FunSym}
    (h : T'.normTerm = T.normTerm) (hc : T.UnionCarrier u) : T'.UnionCarrier u where
  isApp := by rw [h]; exact hc.isApp
  mem_bag := by rw [h]; exact hc.mem_bag
  args_normal := by rw [h]; exact hc.args_normal
  comm := by rw [h]; exact hc.comm
  roots := by rw [GTheory.UnionRoots, h]; exact hc.roots
  elem := by rw [h]; exact hc.elem
  takeOut := by rw [h]; exact hc.takeOut
  bag_perm := by rw [h]; exact hc.bag_perm
  eq_of_perm := by rw [h]; exact hc.eq_of_perm

namespace GTheory.UnionCarrier

variable {T : GTheory Sig} {u : Sig.FunSym}

/-- **Two unions with the same elements, with their multiplicities, have one normal form.** -/
theorem union_eq_of_perm (hc : T.UnionCarrier u) {x y x' y' : Sig.GTerm}
    (h : (AC.bag u (T.normTerm x) ++ AC.bag u (T.normTerm y)).Perm
      (AC.bag u (T.normTerm x') ++ AC.bag u (T.normTerm y'))) :
    T.normTerm (.func u [x, y]) = T.normTerm (.func u [x', y']) :=
  hc.eq_of_perm _ _ (T.normTerm_idempotent _) (T.normTerm_idempotent _)
    (((hc.bag_perm x y).trans h).trans (hc.bag_perm x' y').symm)

/-- **A union cancels**: an element joined with two terms gives one union only where the two have
one normal form. -/
theorem cancel (hc : T.UnionCarrier u) {e y y' : Sig.GTerm}
    (h : T.normTerm (.func u [e, y]) = T.normTerm (.func u [e, y'])) :
    T.normTerm y = T.normTerm y' := by
  have hp : (AC.bag u (T.normTerm e) ++ AC.bag u (T.normTerm y)).Perm
      (AC.bag u (T.normTerm e) ++ AC.bag u (T.normTerm y')) :=
    ((hc.bag_perm e y).symm.trans (by rw [h])).trans (hc.bag_perm e y')
  exact hc.eq_of_perm _ _ (T.normTerm_idempotent _) (T.normTerm_idempotent _)
    (List.perm_append_left_iff _ |>.mp hp)

end GTheory.UnionCarrier

end Carrier
end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

/-! ## Rewrite theories with a union -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
section RTheory
variable {TSig : GTermSignature} [Destructors TSig]

/-- **`u` is a union of the rewrite theory `R`**: it is declared associative-commutative, it is a
symbol of the theory, `R` normalizes at `u` as the AC engine does (`R` has no rule at `u`), and
`R` sends canonical arguments to a canonical result. -/
structure RTheory.UnionAt (R : RTheory TSig) (u : TSig.FunSym) : Prop where
  decl : ∃ d, R.ac.declFor u = some d
  inTheory : R.isOpaque u = false
  top : ∀ args : List (GTerm TSig), R.top u args = AC.acTop R.ac u args
  topCanon : TopCanon R.top

/-- A symbol the AC engine's theory declares is a union of it. -/
theorem RTheory.ofAC_unionAt (A : AC.ACSpec TSig) {u : TSig.FunSym} {d : AC.SpineDecl TSig}
    (hd : A.declFor u = some d) : (RTheory.ofAC A).UnionAt u where
  decl := ⟨d, hd⟩
  inTheory := by simp [RTheory.ofAC, hd]
  top _ := rfl
  topCanon := AC.acTop_topCanon A

/-- **The layer of a model's equations keeps a union**: a symbol of the theory below has no
rule. -/
theorem RTheory.withDestructors_unionAt (R : RTheory TSig) (D : DestructorRules TSig)
    (hc : R.Composable) (hd : D.DisjointFrom R) {u : TSig.FunSym} (h : R.UnionAt u) :
    (RTheory.withDestructors R D hc hd).UnionAt u where
  decl := h.decl
  inTheory := by simp [RTheory.withDestructors, destrOpaque, h.inTheory]
  top args := (destrTop_of_none R D (ruleFor_of_inTheory R D hd h.inTheory) args).trans (h.top args)
  topCanon := destrTop_topCanon R D hc hd

namespace RTheory.UnionAt

variable {R : RTheory TSig} {u : TSig.FunSym}

/-- A normal form is canonical for the AC engine. -/
theorem canon (R : RTheory TSig) (t : GTerm TSig) : AC.Canon R.ac (norm R.top t) :=
  AC.canon_of_isNormalized R.ac (R.acNormal t)

/-- At a union the normalizer is the AC engine's, on the normal forms of the arguments. -/
theorem norm_eq (h : R.UnionAt u) (x y : GTerm TSig) :
    norm R.top (.func u [x, y]) = AC.acTop R.ac u [norm R.top x, norm R.top y] := by
  rw [norm_func, h.top]
  rfl

/-- The normal form of a union is a union. -/
theorem isApp (h : R.UnionAt u) (x y : GTerm TSig) :
    Spine.IsApp u (norm R.top (.func u [x, y])) := by
  rw [h.norm_eq, AC.isApp_iff_topShape, AC.topShape_acTop]
  rfl

/-- The elements of a union's normal form are the elements of the normal forms of its two
parts. -/
theorem mem_bag (h : R.UnionAt u) (x y e : GTerm TSig) :
    e ∈ AC.bag u (norm R.top (.func u [x, y])) ↔
      e ∈ AC.bag u (norm R.top x) ∨ e ∈ AC.bag u (norm R.top y) := by
  obtain ⟨d, hd⟩ := h.decl
  rw [h.norm_eq, AC.bag_acTop_ac R.ac hd (canon R x) (canon R y), Sorted.mem_insertAll,
    List.mem_append]
  simp

/-- The two parts of a union in normal form are in normal form. -/
theorem args_normal (h : R.UnionAt u) {b e : GTerm TSig}
    (hn : norm R.top (.func u [b, e]) = .func u [b, e]) :
    norm R.top b = b ∧ norm R.top e = e :=
  ⟨isNormalized_of_subterm h.topCanon (.func (by simp) (.refl _)) hn,
    isNormalized_of_subterm h.topCanon (.func (by simp) (.refl _)) hn⟩

/-- A union is commutative: the normalizer agrees on both sides of the commutativity
equation. -/
theorem comm (h : R.UnionAt u) (x y : GTerm TSig) :
    norm R.top (.func u [x, y]) = norm R.top (.func u [y, x]) := by
  obtain ⟨d, hd⟩ := h.decl
  have hmem := AC.commEq_mem R.ac (AC.declFor_mem R.ac hd)
  rw [AC.declFor_head R.ac hd] at hmem
  have := R.cert.equations_agree _ _ (List.mem_append_left _ hmem)
    (fun id => if id.val = 0 then x else y)
  simpa using this

/-- The elements of a term in normal form are in normal form, and none is a union: they are
subterms of a normal form, and the normal form is canonical for the AC engine. -/
theorem elem (h : R.UnionAt u) {t e : GTerm TSig} (hn : norm R.top t = t)
    (he : e ∈ AC.bag u t) : norm R.top e = e ∧ ¬ Spine.IsApp u e := by
  obtain ⟨d, hd⟩ := h.decl
  have hc : AC.Canon R.ac t := by rw [← hn]; exact canon R t
  exact ⟨R.subtermNormal t e hn (AC.bag_subterm u t e he),
    ((AC.canon_bag_ac R.ac hd t hc).2 e he).2⟩

/-- **An element can be taken out of a union in normal form**: the union of the element with the
union of the others is equal to the union modulo the AC equations, so it has the union's normal
form. -/
theorem takeOut (h : R.UnionAt u) {t e : GTerm TSig} (hn : norm R.top t = t)
    (happ : Spine.IsApp u t) (he : e ∈ AC.bag u t) :
    norm R.top (.func u [e, AC.comb u ((AC.bag u t).erase e)]) = t := by
  obtain ⟨d, hd⟩ := h.decl
  have hdm := AC.declFor_mem R.ac hd
  have hhead : d.head = u := AC.declFor_head R.ac hd
  -- the union is the comb over its elements
  have hcomb : AC.comb u (AC.bag u t) = t := Spine.rebuild_spineOf u t
  -- there is another element: a union has two at least
  obtain ⟨a, b, rfl⟩ := happ
  have hbag : AC.bag u (.func u [a, b]) = AC.bag u a ++ [b] := by
    simp [AC.bag, Spine.spineOf_exp]
  obtain ⟨r, rs, hrest⟩ : ∃ r rs, (AC.bag u (.func u [a, b])).erase e = r :: rs := by
    cases hl : (AC.bag u (GTerm.func u [a, b])).erase e with
    | nil =>
        have hlen := List.length_erase_of_mem he
        rw [hl, hbag] at hlen
        simp [AC.bag] at hlen
    | cons r rs => exact ⟨r, rs, rfl⟩
  have hperm := List.perm_cons_erase he
  rw [hrest] at hperm ⊢
  rw [← hhead] at hcomb hperm ⊢
  -- the union, its elements in another order, and the element with the union of the others
  have heq : EquationalEq (R.ac.equations ++ R.rules) (.func d.head [e, AC.comb d.head (r :: rs)])
      (.func d.head [a, b]) := by
    refine EquationalEq.mono (List.subset_append_left _ _) ?_
    have h₁ := AC.eq_comb_perm R.ac hdm hperm
    rw [hcomb] at h₁
    exact (AC.eq_flatten_right R.ac hdm e r rs).trans h₁.symm
  rw [Normalization.norm_eq_of_eq R.cert heq]
  rw [← hhead] at hn
  exact hn

/-- The elements of a union's normal form, with their multiplicities, are those of the normal
forms of its two parts: the AC engine merges the two sorted lists. -/
theorem bag_perm (h : R.UnionAt u) (x y : GTerm TSig) :
    (AC.bag u (norm R.top (.func u [x, y]))).Perm
      (AC.bag u (norm R.top x) ++ AC.bag u (norm R.top y)) := by
  obtain ⟨d, hd⟩ := h.decl
  rw [h.norm_eq, AC.bag_acTop_ac R.ac hd (canon R x) (canon R y)]
  simpa using Sorted.insertAll_perm (AC.bag u (norm R.top x) ++ AC.bag u (norm R.top y)) []

/-- A normal form is the union of its elements, sorted: two normal forms with the same elements,
with their multiplicities, are one. -/
theorem eq_of_perm (h : R.UnionAt u) {t t' : GTerm TSig} (hn : norm R.top t = t)
    (hn' : norm R.top t' = t') (hp : (AC.bag u t).Perm (AC.bag u t')) : t = t' := by
  obtain ⟨d, hd⟩ := h.decl
  have hc : AC.Canon R.ac t := by rw [← hn]; exact canon R t
  have hc' : AC.Canon R.ac t' := by rw [← hn']; exact canon R t'
  have hbag : AC.bag u t = AC.bag u t' :=
    Sorted.sorted_eq_of_perm (AC.canon_bag_ac R.ac hd t hc).1 (AC.canon_bag_ac R.ac hd t' hc').1 hp
  have h₁ : AC.comb u (AC.bag u t) = t := Spine.rebuild_spineOf u t
  have h₂ : AC.comb u (AC.bag u t') = t' := Spine.rebuild_spineOf u t'
  rw [← h₁, ← h₂, hbag]

end RTheory.UnionAt

end RTheory
end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

/-! ## From the rewrite theory to the carrier -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
section Lift
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A rewrite theory that keeps the head of every constructor** normalizes no other
constructor's application to a union (`GatedShape.shape`). -/
theorem RTheory.unionRoots (R : RTheory Sig.toGTermSignature) (h : R.rootsKeptB = true)
    (u : Sig.FunSym) : (GTheory.ofRTheory R).UnionRoots u := by
  intro g hg vs happ
  have hs : Spine.topShape (norm R.top (.func g vs)) = some (g, vs.length) :=
    R.gated.shape g (R.rootsKeptB_spec h hg) vs
  have hu : Spine.topShape (norm R.top (.func g vs)) = some (u, 2) :=
    AC.isApp_iff_topShape.mp happ
  rw [hs] at hu
  simpa using congrArg (·.map Prod.fst) hu

/-- **The layer of a model's equations keeps the law**, where every constructor heads a ground
rule or keeps its root under `R` (`RTheory.layerRootsKeptB`): a ground rule's head normalizes to
itself or to a ground right-hand side, a quoted constant or a nullary application. -/
theorem RTheory.withDestructors_unionRoots (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (h : R.layerRootsKeptB D = true) (u : Sig.FunSym) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).UnionRoots u := by
  intro g hg vs happ
  have hu := AC.isApp_iff_topShape.mp happ
  change Spine.topShape (norm (destrTop R D) (.func g vs)) = some (u, 2) at hu
  have hgk := List.all_eq_true.mp h g (Sig.funSymbols_complete g)
  simp only [hg, Bool.false_or] at hgk
  cases hr : D.ruleFor g with
  | none =>
      rw [hr] at hgk
      have hshape : destrShapeSafe R D g = true := by
        have hs : R.shapeSafe g = true := by
          rcases Bool.or_eq_true_iff.mp hgk with ho | hs
          · exact R.gated.opaque_shape g ho
          · exact hs
        simp [destrShapeSafe, hs, hr]
      rw [(destrTop_gated R D hc hd).shape g hshape vs] at hu
      simpa using congrArg (·.map Prod.fst) hu
  | some r =>
      rw [hr] at hgk
      obtain ⟨hrmem, rfl⟩ := D.ruleFor_some hr
      rw [norm_func] at hu
      have hcsR : ∀ c ∈ vs.map (norm (destrTop R D)), Canon R.top c := by
        intro c hc'
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
        exact canon_c_to_r R D hd (canon_norm (destrTop_topCanon R D hc hd) a)
      cases hm : dmatchList r.args (vs.map (norm (destrTop R D))) [] with
      | none =>
          rw [destrTop_of_nomatch R D hr hm, top_opaque_id R (hd.head_opaque r hrmem) hcsR] at hu
          simpa [Spine.topShape] using congrArg (·.map Prod.fst) hu
      | some σ =>
          rw [destrTop_of_match R D hr hm] at hu
          rcases ground_result_cases R D hd hrmem hgk (DBind.toVal σ) with ⟨s, hs⟩ |
            ⟨c, -, hv, -, -, -⟩
          · rw [hs] at hu; simp [Spine.topShape] at hu
          · rw [hv] at hu; simp [Spine.topShape] at hu

/-- **The carrier's law**, for a rewrite theory with the union `u` that normalizes no other
constructor's application to a union. -/
theorem RTheory.UnionAt.carrier {R : RTheory Sig.toGTermSignature} {u : Sig.FunSym}
    (h : R.UnionAt u) (hroots : (GTheory.ofRTheory R).UnionRoots u) :
    (GTheory.ofRTheory R).UnionCarrier u where
  isApp := h.isApp
  mem_bag := h.mem_bag
  args_normal _ _ hn := h.args_normal hn
  comm := h.comm
  roots := hroots
  elem _ _ hn he := h.elem hn he
  takeOut _ _ hn happ he := h.takeOut hn happ he
  bag_perm := h.bag_perm
  eq_of_perm _ _ hn hn' hp := h.eq_of_perm hn hn' hp

end Lift
end Tamalean.Engine
