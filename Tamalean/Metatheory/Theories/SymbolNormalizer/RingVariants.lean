module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.SumVariants
public import Tamalean.Metatheory.Theories.SymbolNormalizer.GroupVariants
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Ring
import Tamalean.Metatheory.Theories.ExpRing.Polynomial
import Tamalean.Metatheory.Theories.ExpRing.RingLaws
import Mathlib.Tactic.Ring

/-!
# The laws of the table of a ring's product

The table of a commutative ring's product `f` with the unit `o`, over the group `a` with the
inverse `ng` and the unit `z` (`SymbolNormalizer.ringTable?`), has the laws a rewrite theory
records it with, for every table with its laws (`LawfulSymbolNormalizer`).  Normal forms are the
ring's polynomials (`ExpRing.IsPoly`), equal where the polynomials they denote are
(`ExpRing.den_injective`), so a case's result has the application's normal form by an identity of
polynomials (`ring_norm_eq`).  A normal product is a monomial: a monomial other than the unit times
an atom (`IsMono.parts`), never with the unit, the zero, a sum or a negation as a part, which is
the rewriting law.  Two atoms multiply to the two in one order or the other (`rmul_atoms`).

With the tables of rules at the root (`Variants.lean`), of sums (`SumVariants.lean`) and of groups
with a merge (`GroupVariants.lean`), every table of `SymbolNormalizer.variants` has the laws
(`variants_sound`).

`Polynomial.lean` is imported privately, as everywhere: its notation must not reach the models.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted
open Tamalean.Engine.Theories.Xor (encode)
open Tamalean.Engine.Theories.DHMonoid (mulN)
open Tamalean.Engine.Theories.ExpRing (rmul bagMul pairs)
open Tamalean.Metatheory.Theories.ExpRing (IsPoly IsMono IsRAtom RingOps)
open Tamalean.Engine.SymbolNormalizer (pv sumCases unitRight unitLeft sumRight sumLeft inOrder
  swapped zeroRight zeroLeft distRight distLeft negRight negLeft ringCases ringTable? rootTable?
  acTable? sortTable? groupTable?)

variable {TSig : GTermSignature}

/-! ## Monomials -/

section Mono

variable {S : Engine.Theories.ExpRing.Symbols TSig} {nm : NormConstructor TSig}

/-- **A monomial that is a product** is a monomial other than the unit times an atom. -/
theorem IsMono.parts {p q : GTerm TSig} (h : IsMono S nm (.func S.mult [p, q])) :
    IsMono S nm p ∧ p ≠ .func S.one [] ∧ IsRAtom S nm q := by
  obtain ⟨L, hs, hL, he⟩ := h
  rcases List.eq_nil_or_concat L with rfl | ⟨cs, w, rfl⟩
  · simp [encode, Engine.Theories.Xor.zeroT] at he
  rw [List.concat_eq_append] at hs hL he
  cases cs with
  | nil =>
    exact absurd ⟨p, q, by simpa [encode, Spine.rebuild] using he.symm⟩ (hL w (by simp)).2.2.1
  | cons c cs =>
      have hw := hL w (by simp)
      have hcs : ∀ v ∈ c :: cs, IsRAtom S nm v := fun v hv => hL v (List.mem_append_left _ hv)
      have hs' := (sorted_append_one.mp hs).1
      simp only [List.cons_append, encode] at he
      rw [Spine.rebuild_append_one] at he
      obtain ⟨-, hargs⟩ := GTerm.func.inj he
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      refine ⟨⟨c :: cs, hs', hcs, rfl⟩, ?_, hw⟩
      rcases List.eq_nil_or_concat cs with rfl | ⟨ds, d, rfl⟩
      · exact (hcs c (by simp)).2.2.2
      · rw [List.concat_eq_append, Spine.rebuild_append_one]
        simp

/-- **Two atoms multiply to their monomial.** -/
theorem rmul_atoms {x y : GTerm TSig} (hx : DHGroup.IsGAtom S.add S.neg S.zero x)
    (hy : DHGroup.IsGAtom S.add S.neg S.zero y) : rmul S x y = mulN S.mult S.one x y := by
  rw [rmul, DHGroup.gflat_atom hx, DHGroup.gflat_atom hy]
  have hbag : bagMul S.mult S.one ([x], []) ([y], []) = ([mulN S.mult S.one x y], []) := by
    simp [bagMul, pairs]
  rw [hbag, DHGroup.gNF_of_reduced (DHGroup.reduced_of_sorted_nil (by simp [Sorted]))]
  rfl

end Mono

/-! ## Normal forms by their polynomials -/

section Den

variable {P : SymbolNormalizer TSig} {a ng z f o : TSig.FunSym} {hd : [a, ng, z, f, o].Nodup}
  {har : [a, ng, z, f, o].map TSig.funArity = [2, 1, 0, 2, 0]}
  (ht : TopCanon P.top) (hR : RingOps (ringSyms hd har) P.top)
include ht hR

theorem ring_isPoly (t : GTerm TSig) : IsPoly (ringSyms hd har) P.top (norm P.top t) :=
  ExpRing.isPoly_of_canon hR (canon_norm ht t)

/-- **Two terms have one normal form** where their normal forms denote one polynomial. -/
private theorem ring_norm_eq {s t : GTerm TSig}
    (he : ExpRing.den (ringSyms hd har) (norm P.top s) =
      ExpRing.den (ringSyms hd har) (norm P.top t)) :
    norm P.top s = norm P.top t :=
  ExpRing.den_injective (ring_isPoly ht hR s) (ring_isPoly ht hR t) he

private theorem den_norm_mult (s t : GTerm TSig) :
    ExpRing.den (ringSyms hd har) (norm P.top (.func f [s, t])) =
      ExpRing.den (ringSyms hd har) (norm P.top s) *
        ExpRing.den (ringSyms hd har) (norm P.top t) := by
  rw [norm_func, List.map_cons, List.map_cons, List.map_nil]
  exact (congrArg _ (hR.mult _ _)).trans
    (ExpRing.den_rmul (ring_isPoly ht hR s) (ring_isPoly ht hR t))

/-- **A factor whose normal form is not zero cancels**: integer polynomials have no zero
divisors. -/
theorem ring_cancel {c s t : GTerm TSig} (hc : norm P.top c ≠ .func z [])
    (hst : norm P.top (.func f [c, s]) = norm P.top (.func f [c, t])) :
    norm P.top s = norm P.top t := by
  have h0 : ExpRing.den (ringSyms hd har) (norm P.top c) ≠ 0 := fun h0 =>
    hc (ExpRing.den_injective (ring_isPoly ht hR c) ExpRing.isPoly_zero
      (by rw [h0, ExpRing.den_zero]))
  refine ring_norm_eq ht hR (mul_left_cancel₀ h0 ?_)
  rw [← den_norm_mult ht hR, ← den_norm_mult ht hR, hst]

omit ht in
private theorem den_norm_add (s t : GTerm TSig) :
    ExpRing.den (ringSyms hd har) (norm P.top (.func a [s, t])) =
      ExpRing.den (ringSyms hd har) (norm P.top s) +
        ExpRing.den (ringSyms hd har) (norm P.top t) := by
  rw [norm_func, List.map_cons, List.map_cons, List.map_nil]
  exact (congrArg _ (hR.add _ _)).trans (ExpRing.den_gmul _ _)

omit ht in
private theorem den_norm_neg (s : GTerm TSig) :
    ExpRing.den (ringSyms hd har) (norm P.top (.func ng [s])) =
      - ExpRing.den (ringSyms hd har) (norm P.top s) := by
  rw [norm_func, List.map_cons, List.map_nil]
  exact (congrArg _ (hR.neg _)).trans (ExpRing.den_ginv _)

omit ht in
private theorem den_norm_zero : ExpRing.den (ringSyms hd har) (norm P.top (.func z [])) = 0 := by
  rw [norm_func, List.map_nil]
  exact (congrArg _ hR.zero).trans ExpRing.den_zero

omit ht in
private theorem den_norm_one : ExpRing.den (ringSyms hd har) (norm P.top (.func o [])) = 1 := by
  rw [norm_func, List.map_nil]
  exact (congrArg _ hR.one).trans ExpRing.den_one

end Den

/-! ## The table's laws -/

variable {P : SymbolNormalizer TSig} {E rules : Equations TSig}
  (h : LawfulSymbolNormalizer P E rules) (ht : TopCanon P.top)
  {f a ng z o : TSig.FunSym} (hl : P.lookup f = some (.ring a ng z o))

/-- What a table of a ring's product is. -/
theorem ringTable?_spec {V : SymbolVariants TSig} (hV : ringTable? P f a ng z o = some V) :
    V = { sym := f, arity := 2, cases := ringCases f a ng z o } ∧
      V.inTheory P.isOpaque = true := by
  unfold ringTable? at hV
  dsimp only at hV
  split at hV
  · next hin => cases hV; exact ⟨rfl, hin⟩
  · cases hV

include h hl in
/-- The ring's operations, from its entry's facts and its sum's. -/
theorem ring_ops : ∃ (hd : [a, ng, z, f, o].Nodup)
    (har : [a, ng, z, f, o].map TSig.funArity = [2, 1, 0, 2, 0]),
    RingOps (ringSyms hd har) P.top := by
  obtain ⟨ha, ho, hd, har, -⟩ := h.symbols f _ hl
  obtain ⟨hn, hz, -⟩ := h.symbols a _ ha
  exact ⟨hd, har, ringOps hl ha hn hz ho⟩

include h ht hl in
/-- **The covering law** of the table of a ring's product, in every closed set of normal forms:
the unit, the zero, a sum or a negation on either side, a product on either side, or two atoms
in one order or the other. -/
theorem ringTable_coverIn (inTh : TSig.FunSym → Bool) {V : SymbolVariants TSig}
    (hV : ringTable? P f a ng z o = some V) : V.CoverIn (norm P.top) inTh := by
  obtain ⟨rfl, -⟩ := ringTable?_spec hV
  obtain ⟨hd, har, hR⟩ := ring_ops h hl
  intro Q hQ args hlen hargs
  match args, hlen with
  | [x, y], _ =>
  have qx : Q x := hargs x (by simp)
  have qy : Q y := hargs y (by simp)
  have nx : norm P.top x = x := hQ.normal x qx
  have ny : norm P.top y = y := hQ.normal y qy
  have no : norm P.top (.func o []) = .func o [] := by rw [norm_func]; exact hR.one
  have nz : norm P.top (.func z []) = .func z [] := by rw [norm_func]; exact hR.zero
  have pick : ∀ c ∈ ringCases f a ng z o, ∀ l : List (GTerm TSig), (∀ v ∈ l, Q v) →
      c.Matches (norm P.top) f [x, y] (caseVals l x) →
      ∃ c ∈ ringCases f a ng z o, ∃ σ, (∀ m ∈ c.metas, Q (σ m)) ∧
        c.Matches (norm P.top) f [x, y] σ :=
    fun c hc l hl' hmt => ⟨c, hc, caseVals l x, fun m _ => caseVals_mem hl' qx m, hmt⟩
  have dn := fun s t => den_norm_mult (f := f) ht hR s t
  have da := fun s t => den_norm_add (a := a) hR s t
  have dg := fun s => den_norm_neg (ng := ng) hR s
  have dz := den_norm_zero (z := z) hR
  have d1 := den_norm_one (o := o) hR
  show ∃ c ∈ ringCases f a ng z o, ∃ σ, (∀ m ∈ c.metas, Q (σ m)) ∧
    c.Matches (norm P.top) f [x, y] σ
  by_cases hyo : y = .func o []
  · subst hyo
    refine pick (unitRight o) (by simp [ringCases, sumCases]) [x] (by simpa using qx)
      ⟨by simp [unitRight, caseVals, nx, no], by simp [unitRight], by simp [unitRight], ?_⟩
    refine ring_norm_eq ht hR ?_
    simp only [unitRight, GTermPattern.eval_metaVar, caseVals, List.getD_cons_zero, dn, d1]
    ring
  by_cases hxo : x = .func o []
  · subst hxo
    refine pick (unitLeft o) (by simp [ringCases, sumCases]) [y] (by simpa using qy)
      ⟨by simp [unitLeft, caseVals, ny, no], by simp [unitLeft], by simp [unitLeft], ?_⟩
    refine ring_norm_eq ht hR ?_
    simp only [unitLeft, GTermPattern.eval_metaVar, caseVals, List.getD_cons_zero, dn, d1]
    ring
  by_cases hyz : y = .func z []
  · subst hyz
    refine pick (zeroRight z) (by simp [ringCases]) [x] (by simpa using qx)
      ⟨by simp [zeroRight, caseVals, nx, nz], by simp [zeroRight], by simp [zeroRight], ?_⟩
    refine ring_norm_eq ht hR ?_
    simp only [zeroRight, GTermPattern.eval_func, List.map_nil, dn, dz]
    ring
  by_cases hxz : x = .func z []
  · subst hxz
    refine pick (zeroLeft z) (by simp [ringCases]) [y] (by simpa using qy)
      ⟨by simp [zeroLeft, caseVals, ny, nz], by simp [zeroLeft], by simp [zeroLeft], ?_⟩
    refine ring_norm_eq ht hR ?_
    simp only [zeroLeft, GTermPattern.eval_func, List.map_nil, dn, dz]
    ring
  by_cases hya : Spine.IsApp a y
  · obtain ⟨y₁, y₂, rfl⟩ := hya
    have q₁ := hQ.sub _ y₁ qy (subterm_arg (by simp))
    have q₂ := hQ.sub _ y₂ qy (subterm_arg (by simp))
    refine pick (distRight f a) (by simp [ringCases]) [x, y₁, y₂] (by simp [qx, q₁, q₂])
      ⟨by simp [distRight, caseVals, nx, ny], by simp [distRight], ?_, ?_⟩
    · intro p hp
      simp only [distRight, List.mem_singleton] at hp
      subst hp
      simpa [caseVals] using ny
    · refine ring_norm_eq ht hR ?_
      simp only [distRight, GTermPattern.eval_func, GTermPattern.eval_metaVar, caseVals,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, dn, da]
      ring
  by_cases hxa : Spine.IsApp a x
  · obtain ⟨x₁, x₂, rfl⟩ := hxa
    have q₁ := hQ.sub _ x₁ qx (subterm_arg (by simp))
    have q₂ := hQ.sub _ x₂ qx (subterm_arg (by simp))
    refine pick (distLeft f a) (by simp [ringCases]) [x₁, x₂, y] (by simp [qy, q₁, q₂])
      ⟨by simp [distLeft, caseVals, nx, ny], by simp [distLeft], ?_, ?_⟩
    · intro p hp
      simp only [distLeft, List.mem_singleton] at hp
      subst hp
      simpa [caseVals] using nx
    · refine ring_norm_eq ht hR ?_
      simp only [distLeft, GTermPattern.eval_func, GTermPattern.eval_metaVar, caseVals,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, dn, da]
      ring
  by_cases hyn : ∃ w, y = .func ng [w]
  · obtain ⟨y₁, rfl⟩ := hyn
    have q₁ := hQ.sub _ y₁ qy (subterm_arg (by simp))
    refine pick (negRight f ng) (by simp [ringCases]) [x, y₁] (by simp [qx, q₁])
      ⟨by simp [negRight, caseVals, nx, ny], by simp [negRight], ?_, ?_⟩
    · intro p hp
      simp only [negRight, List.mem_singleton] at hp
      subst hp
      simpa [caseVals] using ny
    · refine ring_norm_eq ht hR ?_
      simp only [negRight, GTermPattern.eval_func, GTermPattern.eval_metaVar, caseVals,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, dn, dg]
      ring
  by_cases hxn : ∃ w, x = .func ng [w]
  · obtain ⟨x₁, rfl⟩ := hxn
    have q₁ := hQ.sub _ x₁ qx (subterm_arg (by simp))
    refine pick (negLeft f ng) (by simp [ringCases]) [x₁, y] (by simp [qy, q₁])
      ⟨by simp [negLeft, caseVals, nx, ny], by simp [negLeft], ?_, ?_⟩
    · intro p hp
      simp only [negLeft, List.mem_singleton] at hp
      subst hp
      simpa [caseVals] using nx
    · refine ring_norm_eq ht hR ?_
      simp only [negLeft, GTermPattern.eval_func, GTermPattern.eval_metaVar, caseVals,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, dn, dg]
      ring
  by_cases hyf : Spine.IsApp f y
  · obtain ⟨y₁, y₂, rfl⟩ := hyf
    have q₁ := hQ.sub _ y₁ qy (subterm_arg (by simp))
    have q₂ := hQ.sub _ y₂ qy (subterm_arg (by simp))
    refine pick (sumRight f) (by simp [ringCases, sumCases]) [x, y₁, y₂] (by simp [qx, q₁, q₂])
      ⟨by simp [sumRight, caseVals, nx, ny], by simp [sumRight], ?_, ?_⟩
    · intro p hp
      simp only [sumRight, List.mem_singleton] at hp
      subst hp
      simpa [caseVals] using ny
    · refine ring_norm_eq ht hR ?_
      simp only [sumRight, GTermPattern.eval_func, GTermPattern.eval_metaVar, caseVals,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, dn]
      ring
  by_cases hxf : Spine.IsApp f x
  · obtain ⟨x₁, x₂, rfl⟩ := hxf
    have q₁ := hQ.sub _ x₁ qx (subterm_arg (by simp))
    have q₂ := hQ.sub _ x₂ qx (subterm_arg (by simp))
    refine pick (sumLeft f) (by simp [ringCases, sumCases]) [x₁, x₂, y] (by simp [qy, q₁, q₂])
      ⟨by simp [sumLeft, caseVals, nx, ny], by simp [sumLeft], ?_, ?_⟩
    · intro p hp
      simp only [sumLeft, List.mem_singleton] at hp
      subst hp
      simpa [caseVals] using nx
    · refine ring_norm_eq ht hR ?_
      simp only [sumLeft, GTermPattern.eval_func, GTermPattern.eval_metaVar, caseVals,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, dn]
      ring
  -- two atoms
  have gx : DHGroup.IsGAtom a ng z x := ⟨hxa, fun w hw => hxn ⟨w, hw⟩, hxz⟩
  have gy : DHGroup.IsGAtom a ng z y := ⟨hya, fun w hw => hyn ⟨w, hw⟩, hyz⟩
  have hxy : norm P.top (.func f [x, y]) = mulN f o x y := by
    rw [norm_func]
    simp only [List.map_cons, List.map_nil, nx, ny]
    exact (hR.mult x y).trans (rmul_atoms (S := ringSyms hd har) gx gy)
  have hyx : norm P.top (.func f [y, x]) = mulN f o y x := by
    rw [norm_func]
    simp only [List.map_cons, List.map_nil, nx, ny]
    exact (hR.mult y x).trans (rmul_atoms (S := ringSyms hd har) gy gx)
  rw [mulN_eq_sum] at hxy hyx
  rcases sum_atoms (M := noKeys) (op := f) (u := o) ⟨hxf, hxo⟩ ⟨hyf, hyo⟩ rfl with hs | hs
  · refine pick (inOrder f) (by simp [ringCases, sumCases]) [x, y] (by simp [qx, qy])
      ⟨by simp [inOrder, caseVals, nx, ny], by simp [inOrder], ?_, rfl⟩
    intro p hp
    simp only [inOrder, List.mem_singleton] at hp
    subst hp
    simpa [caseVals] using hxy.trans hs
  · have hsw : norm P.top (.func f [y, x]) = .func f [y, x] := by
      rw [hyx, sum_comm (noKeys_laws (E := []) (inT := fun _ => true) (Q := fun _ => True))
        (by simp) (by simp), hs]
    refine pick (swapped f) (by simp [ringCases, sumCases]) [x, y] (by simp [qx, qy])
      ⟨by simp [swapped, caseVals, nx, ny], by simp [swapped], ?_, ?_⟩
    · intro p hp
      simp only [swapped, List.mem_singleton] at hp
      subst hp
      simpa [caseVals] using hsw
    · simpa [swapped, caseVals, hsw] using hxy.trans hs

include h ht hl in
/-- **The rewriting law** of the table of a ring's product: a normal product is a monomial other
than the unit times an atom, so neither part is the unit, the zero, a sum or a negation, and its
right part is no product. -/
theorem ringTable_rewrites {V : SymbolVariants TSig} (hV : ringTable? P f a ng z o = some V) :
    V.Rewrites (norm P.top) := by
  obtain ⟨rfl, -⟩ := ringTable?_spec hV
  obtain ⟨hd, har, hR⟩ := ring_ops h hl
  have no : norm P.top (.func o []) = .func o [] := by rw [norm_func]; exact hR.one
  have nz : norm P.top (.func z []) = .func z [] := by rw [norm_func]; exact hR.zero
  -- a normal product is a monomial other than the unit times an atom
  have hmono : ∀ p q : GTerm TSig, norm P.top (.func f [p, q]) = .func f [p, q] →
      IsMono (ringSyms hd har) P.top p ∧ p ≠ .func o [] ∧ IsRAtom (ringSyms hd har) P.top q := by
    intro p q he
    have hp : IsPoly (ringSyms hd har) P.top (.func f [p, q]) := he ▸ ring_isPoly ht hR _
    rcases hp.mono_or_atom with hm | hat
    · exact IsMono.parts hm
    · exact absurd ⟨p, q, rfl⟩ hat.1
  intro c hc hk hmk σ hroot
  simp only [ringCases, sumCases, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
  · simp only [unitRight, List.map_cons, List.map_nil, GTermPattern.eval_func, no]
    intro he
    exact (hmono _ _ he).2.2.2.2.2 rfl
  · simp only [unitLeft, List.map_cons, List.map_nil, GTermPattern.eval_func, no]
    intro he
    exact (hmono _ _ he).2.1 rfl
  · have hr := hroot (.func f [pv 1, pv 2]) (by simp [sumRight]) (by simp [sumRight])
    simp only [Variant.RootNormal] at hr
    simp only [sumRight, List.map_cons, List.map_nil, hr]
    intro he
    exact (hmono _ _ he).2.2.2.2.1 ⟨_, _, rfl⟩
  · simp [sumLeft] at hmk
  · simp [Variant.keepsApplication, inOrder] at hk
  · simp [swapped] at hmk
  · simp only [zeroRight, List.map_cons, List.map_nil, GTermPattern.eval_func, nz]
    intro he
    exact (hmono _ _ he).2.2.2.1.2.2 rfl
  · simp only [zeroLeft, List.map_cons, List.map_nil, GTermPattern.eval_func, nz]
    intro he
    exact (hmono _ _ he).1.gatom.2.2 rfl
  · have hr := hroot (.func a [pv 1, pv 2]) (by simp [distRight]) (by simp [distRight])
    simp only [Variant.RootNormal] at hr
    simp only [distRight, List.map_cons, List.map_nil, hr]
    intro he
    exact (hmono _ _ he).2.2.2.1.1 ⟨_, _, rfl⟩
  · have hr := hroot (.func a [pv 0, pv 1]) (by simp [distLeft]) (by simp [distLeft])
    simp only [Variant.RootNormal] at hr
    simp only [distLeft, List.map_cons, List.map_nil, hr]
    intro he
    exact (hmono _ _ he).1.gatom.1 ⟨_, _, rfl⟩
  · have hr := hroot (.func ng [pv 1]) (by simp [negRight]) (by simp [negRight])
    simp only [Variant.RootNormal] at hr
    simp only [negRight, List.map_cons, List.map_nil, hr]
    intro he
    exact (hmono _ _ he).2.2.2.1.2.1 _ rfl
  · have hr := hroot (.func ng [pv 0]) (by simp [negLeft]) (by simp [negLeft])
    simp only [Variant.RootNormal] at hr
    simp only [negLeft, List.map_cons, List.map_nil, hr]
    intro he
    exact (hmono _ _ he).1.gatom.2.1 _ rfl

/-! ## Every table of a table -/

/-- What a table of `SymbolNormalizer.variants` is: the table of a symbol's rules at the root, of
a sum, a sum's for sort conditions, of a group with a merge, or the table of a ring's product. -/
theorem mem_variants {V : SymbolVariants TSig} (hV : V ∈ SymbolNormalizer.variants P) :
    (∃ f rs, P.lookup f = some (.root (.rules rs)) ∧ rootTable? P f rs = some V) ∨
      (∃ f u m, P.lookup f = some (.ac u m) ∧ acTable? P f u m = some V) ∨
      (∃ f u m, P.lookup f = some (.ac u m) ∧ sortTable? P f u m = some V) ∨
      (∃ f i u m, P.lookup f = some (.group i u m) ∧ groupTable? P f i u m = some V) ∨
      ∃ f a ng z o, P.lookup f = some (.ring a ng z o) ∧ ringTable? P f a ng z o = some V := by
  obtain ⟨⟨f, k⟩, hm, hk⟩ := List.mem_flatMap.mp hV
  have hl := lookup_of_mem hm
  cases k with
  | root r =>
      cases r with
      | rules rs => exact .inl ⟨f, rs, hl, Option.mem_toList.mp hk⟩
      | fn _ => simp at hk
      | action _ _ _ => simp at hk
  | ac u m =>
      dsimp only at hk
      split at hk
      · simp at hk
      cases ha : acTable? P f u m with
      | none => simp [ha] at hk
      | some W =>
          rw [ha, List.mem_cons] at hk
          rcases hk with rfl | hk
          · exact .inr (.inl ⟨f, u, m, hl, ha⟩)
          · exact .inr (.inr (.inl ⟨f, u, m, hl, Option.mem_toList.mp hk⟩))
  | group i u m => exact .inr (.inr (.inr (.inl ⟨f, i, u, m, hl, Option.mem_toList.mp hk⟩)))
  | ring a ng z o =>
      exact .inr (.inr (.inr (.inr ⟨f, a, ng, z, o, hl, Option.mem_toList.mp hk⟩)))
  | _ => simp at hk

include h ht in
/-- **The laws a rewrite theory records its tables with** (`RTheory.variants`), for the tables of
`SymbolNormalizer.variants`. -/
theorem variants_sound {V : SymbolVariants TSig} (hV : V ∈ SymbolNormalizer.variants P) :
    V.Cover (norm P.top) ∧ V.CoverIn (norm P.top) (fun f => !P.isOpaque f) ∧
      V.inTheory P.isOpaque = true ∧ V.Rewrites (norm P.top) := by
  rcases mem_variants hV with ⟨f, rs, hl, hV⟩ | ⟨f, u, m, hl, hV⟩ | ⟨f, u, m, hl, hV⟩ |
    ⟨f, i, u, m, hl, hV⟩ | ⟨f, a, ng, z, o, hl, hV⟩
  · obtain ⟨-, -, -, hin⟩ := rootTable?_spec hV
    exact ⟨(rootTable_coverIn h ht hl (fun f => !P.isOpaque f) hV).cover
        (SymbolVariants.normalClosed_of_topCanon ht _), rootTable_coverIn h ht hl _ hV, hin,
      rootTable_rewrites h ht hl hV⟩
  · obtain ⟨-, -, -, hin⟩ := acTable?_spec hV
    exact ⟨(acTable_coverIn h ht hl (fun f => !P.isOpaque f) hV).cover
        (SymbolVariants.normalClosed_of_topCanon ht _), acTable_coverIn h ht hl _ hV, hin,
      acTable_rewrites h ht hl hV⟩
  · obtain ⟨-, -, -, hin⟩ := sortTable?_spec hV
    exact ⟨(sortTable_coverIn h ht hl hV).cover (SymbolVariants.normalClosed_of_topCanon ht _),
      sortTable_coverIn h ht hl hV, hin, sortTable_rewrites h ht hl hV⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, hin⟩ := groupTable?_spec hV
    exact ⟨(groupTable_coverIn (fun f => !P.isOpaque f) hV).cover
        (SymbolVariants.normalClosed_of_topCanon ht _), groupTable_coverIn _ hV, hin,
      groupTable_rewrites h ht hl hV⟩
  · obtain ⟨-, hin⟩ := ringTable?_spec hV
    exact ⟨(ringTable_coverIn h ht hl (fun f => !P.isOpaque f) hV).cover
        (SymbolVariants.normalClosed_of_topCanon ht _), ringTable_coverIn h ht hl _ hV, hin,
      ringTable_rewrites h ht hl hV⟩

include h ht in
/-- **The table's rings have cancellation** (`RTheory.rings`, for `SymbolNormalizer.rings`): the
zero is kept, and a factor that is not zero cancels (`ring_cancel`). -/
theorem rings_sound : ∀ S ∈ SymbolNormalizer.rings P,
    S.CancelLaw (norm P.top) ∧ S.inTheory P.isOpaque = true := by
  intro S hS
  obtain ⟨⟨f, k⟩, hm, he⟩ := List.mem_filterMap.mp hS
  cases k
  case ring a ng z o =>
    cases he
    have hl := lookup_of_mem hm
    obtain ⟨hd, har, hR⟩ := ring_ops h hl
    obtain ⟨ha, -, -⟩ := h.symbols f _ hl
    obtain ⟨-, hz, -⟩ := h.symbols a _ ha
    refine ⟨⟨by rw [norm_func]; exact hR.zero, fun c s t hc hst => ring_cancel ht hR hc hst⟩, ?_⟩
    simp [SymbolRing.inTheory, isOpaque_of_lookup hl, isOpaque_of_lookup hz]
  all_goals simp at he

end Tamalean.Metatheory.Theories.SymbolNormalizer
