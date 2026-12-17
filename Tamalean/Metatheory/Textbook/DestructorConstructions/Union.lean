module

public import Tamalean.Metatheory.Textbook.DestructorConstructions.Requirements
public import Tamalean.Metatheory.Theory.UnionNormalForm
public import Tamalean.Metatheory.Theory.LocalSwap

/-!
# Multiset union's law for the swap, and the carriers over it

The swap of a trace's stuck terms with stand-ins is a renaming of normal forms once followed by
normalization (`GTheory.SwapLaw.renaming`), when normalization at each symbol of the model's
theory commutes, up to normalization, with every map of terms that commutes with the theory's
symbols (`GTheory.SwapLaw.theory`).  For multiset union:

* **The union's law** (`RTheory.UnionAt.swap_theory`).  The normal form of a union `u(x, y)` is
  the comb over the sorted elements of the normal forms of `x` and `y` (`UnionNormalForm.lean`), so
  it depends only on the multiset of those elements.  A map that commutes with `u` sends the comb
  over the elements `e₁, …, eₙ` to the comb over their images, whose normal form is the comb over
  the sorted elements of the normal forms of the images (`bag_norm_rebuild`), and the elements of
  the normal form of `u(β a, β b)`, for normal `a` and `b`, are the same multiset (`bag_norm_map`).
  A union's normal form is again a union (`RTheory.UnionAt.roots`): the union does not cancel.
* **The carriers** the frontend builds for a model over multiset union: the destructor layer over
  the union's theory (`GTheory.destructorNormal_withDestructors_theory`,
  `GTheory.noCancel_withDestructors_theory`), and the same layer with ground equations too
  (`GTheory.destructorNormal_addGround_theory`, `GTheory.noCancel_addGround_theory`).  Since the
  union does not cancel, the attacker's knowledge comes from his constructions
  (`DestructorConstructions.KUOrigin.of_roots`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

namespace RTheory.UnionAt

variable {TSig : GTermSignature} [Destructors TSig]
  {R : RTheory TSig} {u : TSig.FunSym} (h : R.UnionAt u)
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
theorem RTheory.ofAC_unionAt_of_not_opaque {TSig : GTermSignature} [Destructors TSig]
    (A : AC.ACSpec TSig)
    (f : TSig.FunSym) (hf : (RTheory.ofAC A).isOpaque f = false) : (RTheory.ofAC A).UnionAt f := by
  cases h : A.declFor f with
  | none => simp [RTheory.ofAC, h] at hf
  | some d => exact RTheory.ofAC_unionAt A h

/-- **The AC engine's swap laws**: every symbol of its theory is a union (`RTheory.SwapAtEach`).
A union of builtins reads it (`Join.swapAtEach`). -/
theorem RTheory.ofAC_swapAtEach {TSig : GTermSignature} [Destructors TSig] (A : AC.ACSpec TSig) :
    (RTheory.ofAC A).SwapAtEach :=
  fun f hf => .inr (RTheory.ofAC_unionAt_of_not_opaque A f hf)

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

/-! ## The carriers over multiset union -/

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The theory's law at a carrier built from a rewrite theory with unions**: at each union
symbol normalization commutes with maps that commute with it (`RTheory.UnionAt.swap_theory`),
and yields a union, so the theory does not cancel (`RTheory.UnionAt.roots`). -/
theorem RTheory.swapLaw_theory_of_unionAt (R : RTheory Sig.toGTermSignature)
    {Th : Sig.FunSym → Bool} (hU : ∀ f, Th f = true → R.UnionAt f) :
    (∀ f, Th f = true → ∀ β : Sig.GTerm → Sig.GTerm,
      (∀ g, Th g = true → ∀ args, β (.func g args) = .func g (args.map β)) →
      ∀ args : List Sig.GTerm, (∀ a ∈ args, (GTheory.ofRTheory R).normTerm a = a) →
        (GTheory.ofRTheory R).normTerm (β ((GTheory.ofRTheory R).normTerm (.func f args))) =
          (GTheory.ofRTheory R).normTerm (.func f (args.map β))) ∧
    (∀ f, Th f = true → ∀ (args : List Sig.GTerm) g bs,
      (GTheory.ofRTheory R).normTerm (.func f args) = .func g bs → Th g = true) :=
  ⟨fun f hf β hβ args hargs => (hU f hf).swap_theory (hβ f hf) args hargs,
    fun f hf args g bs hn => by
      have := (hU f hf).roots args hn
      subst this
      exact hf⟩


/-- **The laws of the carrier the frontend builds for a model with ground equations** (the layer
of its destructor equations `D` and its ground equations `G` over a base): it reads its destructor
equations, and its equations at constructors are its ground ones and the base's theory, every
symbol of which is a union (as in the multiset theory, or none at all, as in the empty one); a
union does not cancel, and is not argument-wise. -/
theorem GTheory.laws_addGround_theory (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (h : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head)) (hc : R.Composable)
    (hd : (D.addGround G h).DisjointFrom R)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hshape : G.rules.all GRewriteRule.groundShapeB = true)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (hU : ∀ f, R.isOpaque f = false → R.UnionAt f) :
    let T := GTheory.ofRTheory (RTheory.withDestructors R (D.addGround G h) hc hd)
    (∀ d, Sig.isDestructor d = true → ∀ args : List Sig.GTerm,
      (∀ a ∈ args, T.normTerm a = a) →
        T.normTerm (.func d args) = .func d args ∨
          ∃ r ∈ D.rules, r.head = d ∧ ∃ σ : Sig.TermValuation,
            args = r.args.map (·.eval σ) ∧ T.normTerm (.func d args) = r.rhs.eval σ) ∧
    T.SwapLaw (fun f => !R.isOpaque f) G.rules ∧ T.TheoryRoots (fun f => !R.isOpaque f) ∧
      ∀ f, (!R.isOpaque f) = true → T.argwise f = false := by
  intro T
  set Rc := RTheory.withDestructors R (D.addGround G h) hc hd with hRc
  -- the theory's symbols are unions of the layer
  have hUc : ∀ f, (!R.isOpaque f) = true → Rc.UnionAt f := fun f hf =>
    RTheory.withDestructors_unionAt R _ hc hd (hU f (by simpa using hf))
  obtain ⟨htheory, hroots⟩ := RTheory.swapLaw_theory_of_unionAt Rc hUc
  obtain ⟨hdest, hlaw⟩ := GTheory.swapLaw_addGround R D G h hc hd hDd hshape hRd htheory
  refine ⟨hdest, hlaw, hroots, fun f hf => ?_⟩
  -- a symbol of the theory is not argument-wise
  have h1 : R.isOpaque f = false := by simpa using hf
  show destrOpaque R (D.addGround G h) f = false
  simp [destrOpaque, h1]

/-- **The carrier the frontend builds for a model with ground equations** reads its destructor
equations, and its equations at constructors are its ground ones and the base's theory, every
symbol of which is a union (`GTheory.laws_addGround_theory`). -/
theorem GTheory.destructorNormal_addGround_theory (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (h : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head)) (hc : R.Composable)
    (hd : (D.addGround G h).DisjointFrom R)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hshape : G.rules.all GRewriteRule.groundShapeB = true)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (hU : ∀ f, R.isOpaque f = false → R.UnionAt f) :
    (GTheory.ofRTheory (RTheory.withDestructors R (D.addGround G h) hc hd)).DestructorNormal D :=
  have h' := GTheory.laws_addGround_theory R D G h hc hd hDd hshape hRd hU
  ⟨h'.1, _, _, h'.2.1⟩

/-- **…and its theory does not cancel.** -/
theorem GTheory.noCancel_addGround_theory (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (h : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head)) (hc : R.Composable)
    (hd : (D.addGround G h).DisjointFrom R)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hshape : G.rules.all GRewriteRule.groundShapeB = true)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (hU : ∀ f, R.isOpaque f = false → R.UnionAt f) :
    (GTheory.ofRTheory (RTheory.withDestructors R (D.addGround G h) hc hd)).NoCancel :=
  have h' := GTheory.laws_addGround_theory R D G h hc hd hDd hshape hRd hU
  ⟨_, _, h'.2.1, h'.2.2.1, h'.2.2.2⟩


/-- **The laws of the carrier the frontend builds for a model with an equational builtin whose
every symbol is a union** (multiset), and no ground equations: the destructor layer over the
base. -/
theorem GTheory.laws_withDestructors_theory (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (hU : ∀ f, R.isOpaque f = false → R.UnionAt f) :
    let T := GTheory.ofRTheory (RTheory.withDestructors R D hc hd)
    (∀ d, Sig.isDestructor d = true → ∀ args : List Sig.GTerm,
      (∀ a ∈ args, T.normTerm a = a) →
        T.normTerm (.func d args) = .func d args ∨
          ∃ r ∈ D.rules, r.head = d ∧ ∃ σ : Sig.TermValuation,
            args = r.args.map (·.eval σ) ∧ T.normTerm (.func d args) = r.rhs.eval σ) ∧
    T.SwapLaw (fun f => !R.isOpaque f) [] ∧ T.TheoryRoots (fun f => !R.isOpaque f) ∧
      ∀ f, (!R.isOpaque f) = true → T.argwise f = false := by
  intro T
  set B := RTheory.withDestructors R D hc hd with hBdef
  set Th : Sig.FunSym → Bool := fun f => !R.isOpaque f with hTh
  have hnorm : ∀ f (args : List Sig.GTerm), (∀ a ∈ args, T.normTerm a = a) →
      T.normTerm (.func f args) = destrTop R D f args := by
    intro f args hargs
    have hmap : args.map (norm (destrTop R D)) = args := by
      conv_rhs => rw [← List.map_id args]
      exact List.map_congr_left hargs
    show norm (destrTop R D) (.func f args) = _
    rw [norm_func, hmap]
  have hcanon : ∀ (args : List Sig.GTerm), (∀ a ∈ args, T.normTerm a = a) →
      ∀ a ∈ args, Canon R.top a := fun args hargs a ha =>
    canon_c_to_r R D hd ((hargs a ha : norm (destrTop R D) a = a) ▸
      canon_norm (destrTop_topCanon R D hc hd) a)
  have hDc : ∀ f, Sig.isDestructor f = false → D.ruleFor f = none := by
    intro f hf
    cases h : D.ruleFor f with
    | none => rfl
    | some r =>
        obtain ⟨hr, rfl⟩ := D.ruleFor_some h
        rw [(List.all_eq_true.mp hDd) r hr] at hf
        cases hf
  have hUc : ∀ f, Th f = true → B.UnionAt f := fun f hf =>
    RTheory.withDestructors_unionAt R D hc hd (hU f (by simpa [hTh] using hf))
  obtain ⟨htheory, hroots⟩ := RTheory.swapLaw_theory_of_unionAt B hUc
  refine ⟨fun d hdes args hargs => ?_, ?_, hroots, fun f hf => ?_⟩
  · rw [hnorm d args hargs]
    exact destrTop_cases R D (hRd d hdes) (hcanon args hargs)
  · refine ⟨fun n => rfl, fun c => rfl,
      fun f args h a ha => isNormalized_of_subterm (destrTop_topCanon R D hc hd)
        (.func ha (.refl _)) h,
      by simp,
      fun f hf => by
        cases h : Sig.isDestructor f with
        | false => rfl
        | true => have := hRd f h; simp [hTh, this] at hf,
      fun f hf hth args hargs => .inl ?_, by simp, htheory⟩
    rw [hnorm f args hargs, destrTop_of_none R D (hDc f hf)]
    exact top_opaque_id R (by simpa [hTh] using hth) (hcanon args hargs)
  · have h1 : R.isOpaque f = false := by simpa [hTh] using hf
    show destrOpaque R D f = false
    simp [destrOpaque, h1]

/-- **The carrier the frontend builds for a model over multiset union** reads its destructor
equations, and its only equations at constructors are the union's
(`GTheory.laws_withDestructors_theory`). -/
theorem GTheory.destructorNormal_withDestructors_theory (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (hU : ∀ f, R.isOpaque f = false → R.UnionAt f) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).DestructorNormal D :=
  have h := GTheory.laws_withDestructors_theory R D hc hd hDd hRd hU
  ⟨h.1, _, _, h.2.1⟩

/-- **…and the union does not cancel.** -/
theorem GTheory.noCancel_withDestructors_theory (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (hU : ∀ f, R.isOpaque f = false → R.UnionAt f) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).NoCancel :=
  have h := GTheory.laws_withDestructors_theory R D hc hd hDd hRd hU
  ⟨_, _, h.2.1, h.2.2.1, h.2.2.2⟩

end Tamalean.Engine
