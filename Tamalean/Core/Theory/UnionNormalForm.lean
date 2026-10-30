module

public import Tamalean.Core.Theory.ACComposable
public import Tamalean.Core.Theory.RootHeads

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
  are in normal form, `u` is commutative, and no other constructor's application normalizes to an
  application of `u`.

The law is proved once for every rewrite theory in which `u` is such a symbol:

* `RTheory.UnionAt R u`: `u` is declared associative-commutative in `R`, it is a symbol of the
  theory, `R` normalizes at `u` as the AC engine does, and `R` sends canonical arguments to a
  canonical result.  The AC engine's own theory has it at each declared symbol
  (`RTheory.ofAC_unionAt`), and a layer of destructor equations or of ground equations keeps it
  (`RTheory.withDestructors_unionAt`, `RTheory.withGround_unionAt`): neither has a rule at a
  symbol of the theory below.
* `GTheory.UnionRoots T u`: no other constructor's application normalizes to an application of
  `u`.  A rewrite theory that keeps the head of every constructor has it (`RTheory.unionRoots`,
  from `RTheory.rootsKeptB`), and so does a ground layer over one (`RTheory.withGround_unionRoots`):
  a ground head normalizes to itself or to a constant.
* `RTheory.UnionAt.carrier`: the two together are the carrier's law.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

/-! ## The carrier's law -/

section Carrier

variable {Sig : GProtocolSignature}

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

/-- The law reads the term normalizer alone. -/
theorem GTheory.UnionCarrier.of_normTerm_eq {T T' : GTheory Sig} {u : Sig.FunSym}
    (h : T'.normTerm = T.normTerm) (hc : T.UnionCarrier u) : T'.UnionCarrier u where
  isApp := by rw [h]; exact hc.isApp
  mem_bag := by rw [h]; exact hc.mem_bag
  args_normal := by rw [h]; exact hc.args_normal
  comm := by rw [h]; exact hc.comm
  roots := by rw [GTheory.UnionRoots, h]; exact hc.roots

end Carrier

/-! ## Rewrite theories with a union -/

section RTheory

variable {TSig : GTermSignature}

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

/-- **A layer of destructor equations keeps a union**: a symbol of the theory below has no
destructor rule. -/
theorem RTheory.withDestructors_unionAt (R : RTheory TSig) (D : DestructorRules TSig)
    (hc : R.Composable) (hd : D.DisjointFrom R) {u : TSig.FunSym} (h : R.UnionAt u) :
    (RTheory.withDestructors R D hc hd).UnionAt u where
  decl := h.decl
  inTheory := by simp [RTheory.withDestructors, destrOpaque, h.inTheory]
  top args := (destrTop_of_none R D (ruleFor_of_inTheory R D hd h.inTheory) args).trans (h.top args)
  topCanon := destrTop_topCanon R D hc hd

/-- **A layer of ground equations keeps a union**: a symbol of the theory below has no ground
rule. -/
theorem RTheory.withGround_unionAt (B : RTheory TSig) (G : GroundRules TSig)
    (hB : B.AlienSubterm) (hG : G.DisjointFrom B) {u : TSig.FunSym} (h : B.UnionAt u) :
    (RTheory.withGround B G hB hG).UnionAt u where
  decl := h.decl
  inTheory := by simp [RTheory.withGround, groundOpaque, h.inTheory]
  top args :=
    (groundTop_of_none B G (ruleFor_of_not_opaque B G hG h.inTheory) args).trans (h.top args)
  topCanon := groundTop_topCanon B G hB hG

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

end RTheory.UnionAt

end RTheory

/-! ## From the rewrite theory to the carrier -/

section Lift

variable {Sig : GProtocolSignature}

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

/-- **A ground layer keeps the law of the theory below it**: a ground head normalizes to itself
or to a ground right-hand side, a quoted constant or a nullary application. -/
theorem RTheory.withGround_unionRoots (B : RTheory Sig.toGTermSignature)
    (G : GroundRules Sig.toGTermSignature) (hB : B.AlienSubterm) (hG : G.DisjointFrom B)
    (h : B.rootsKeptB = true) (u : Sig.FunSym) :
    (GTheory.ofRTheory (RTheory.withGround B G hB hG)).UnionRoots u := by
  intro g hg vs happ
  have hu := AC.isApp_iff_topShape.mp happ
  change Spine.topShape (norm (groundTop B G) (.func g vs)) = some (u, 2) at hu
  rw [norm_func] at hu
  -- `B` keeps the head of `g` on the combination's (canonical) arguments
  have hB' : Spine.topShape (B.top g (vs.map (norm (groundTop B G)))) =
      some (g, (vs.map (norm (groundTop B G))).length) := by
    have := B.gated.shape g (B.rootsKeptB_spec h hg) (vs.map (norm (groundTop B G)))
    rwa [norm_func, map_norm_of_canon B (canon_b_of_norm B G hB hG vs)] at this
  have hkeep : Spine.topShape (B.top g (vs.map (norm (groundTop B G)))) = some (u, 2) → g = u := by
    intro h'
    rw [hB'] at h'
    simpa using congrArg (·.map Prod.fst) h'
  cases hr : G.ruleFor g with
  | none =>
      rw [groundTop_of_none B G hr] at hu
      exact hkeep hu
  | some r =>
      cases hm : dmatchList r.args (vs.map (norm (groundTop B G))) [] with
      | none =>
          rw [groundTop_of_nomatch B G hr hm] at hu
          exact hkeep hu
      | some σ =>
          rw [groundTop_of_match B G hr hm] at hu
          obtain ⟨hrmem, -⟩ := G.ruleFor_some hr
          rcases ground_result_cases B G hG hrmem with ⟨s, hs⟩ | ⟨c, -, hv, -, -, -⟩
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

end Lift

end Tamalean.Core
