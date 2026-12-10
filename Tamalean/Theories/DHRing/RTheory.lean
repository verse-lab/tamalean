module

public import Tamalean.Theories.DHRing.NormalizeSpec
public import Tamalean.Core.Theory.DestructorLayerSound
import Tamalean.Theories.DHGroup.Composable
import Tamalean.Theories.DHMonoid.NormalizeSpec
import Tamalean.Core.Theory.NormalizationSpecSound
import Tamalean.Core.Theory.ACNormalizeSpec
import Tamalean.Theories.DHRing.Polynomial

@[expose] public section

open Tamalean.Core

/-!
# Exponentiation over the exponent ring as a rewrite theory modulo AC

`rtheory S`: the certified constructor of `NormalizeSpec.lean` with the obligations of an `RTheory`
besides its certificate, and its composability with a model's destructor and ground equations
(`rtheory_composable`).

* **The weak freshness law** (`top_fresh_occurs`): `top` exposes a fresh name of an argument and
  never invents one.  The sum and the negation are the DH group's signed bags
  (`DHGroup.gNF_eq_fresh`); a product's monomials are products of the factors' monomials
  (`DHMonoid.mulN_fresh`); exponentiation exposes only its base (`DHMonoid.expTop_fresh`).  The
  strong law fails: `exp(~n, one)` and `~n + (~m + neg(~m))` normalize to `~n`.
* **Only AC reaches the solver** (`top_acNormal`): normal forms are canonical for the AC engine at
  the two declarations of `acSpec S`.  A normal form's `add`-comb is the sorted list the group's
  normal form writes (as for the DH group), and its `mult`-comb, where it is one, is a sorted
  monomial; and canonicity for each declaration alone gives it for both (`canon_acSpec`).
* **The clash gates** (`gatedShape`): every symbol but the seven is argument-wise, and every symbol
  but `add`, `neg`, `mult` and `exp` keeps its shape.
* **The alien-head law** (`top_alien_subterm`): a subterm of `top f args`, for `f` one of the seven,
  that is headed by none of them is a subterm of an argument.  That is the substance of
  composability, and it gives the law the carrier records (`RTheory.alienHead`).
* **The additive group** (`addGroup`: `add`, `neg`, `zero`, whose atoms are the monomials): its
  law and its torsion-freeness by the denotation in `MvPolynomial` (`Polynomial.lean`, imported
  privately), its degree law as the DH group's (`DHGroup.degreeLaw_of_ops`), since a sum is the
  group's normal form of its normalized arguments.

No tables of variants and no tower head are recorded: the fields keep their empty defaults, which
are sound for every theory.  The search then splits no equation at `exp`, `add` or `mult`, and
closes such equations by comparing normal forms once they are closed.  `exp` is no tower head:
`exp(a, zero)` is `DH-neutral`, which leaves the tower over `a`.
-/

namespace Tamalean.Theories.DHRing

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.Sorted
open Tamalean.Theories.Xor (xflat encode)
open Tamalean.Theories.DHGroup (SBag gflat gNF gmul ginv InBag)
open Tamalean.Theories.ExpRing (IsPoly rmul)

variable {TSig : GTermSignature}

section RTheoryObligations

variable (S : Symbols TSig)

/-! ## The weak freshness law -/

/-- The ring's product never invents a fresh name: a fresh product is a subterm of a factor. -/
theorem rmul_fresh {a b : GTerm TSig} {n : Nat} (h : rmul S.toRing a b = .fresh n) :
    (GTerm.fresh n).IsSubterm a ∨ (GTerm.fresh n).IsSubterm b := by
  have hm := DHGroup.gNF_eq_fresh h
  have key : ∀ {P Q : List (GTerm TSig)}, (∀ m ∈ P, InBag m (gflat S.add S.neg S.zero a)) →
      (∀ k ∈ Q, InBag k (gflat S.add S.neg S.zero b)) →
      GTerm.fresh n ∈ ExpRing.pairs S.mult S.one P Q →
      (GTerm.fresh n).IsSubterm a ∨ (GTerm.fresh n).IsSubterm b := by
    intro P Q hP hQ hv
    obtain ⟨m, hm, k, hk, he⟩ := ExpRing.mem_pairs (S := S.toRing) hv
    rcases DHMonoid.mulN_fresh he.symm with h' | h'
    · exact Or.inl (h'.trans (DHGroup.gflat_atoms a m (hP m hm)).2)
    · exact Or.inr (h'.trans (DHGroup.gflat_atoms b k (hQ k hk)).2)
  rcases List.mem_append.mp hm with h' | h'
  · exact key (fun m hm => Or.inl hm) (fun k hk => Or.inl hk) h'
  · exact key (fun m hm => Or.inr hm) (fun k hk => Or.inr hk) h'

/-- `top` may expose a fresh atom of an argument, never invent one. -/
theorem top_fresh {f : TSig.FunSym} {args : List (GTerm TSig)} {n : Nat}
    (h : top S f args = .fresh n) : ∃ a ∈ args, (GTerm.fresh n).IsSubterm a := by
  by_cases hx : f = S.exp ∧ args.length = 2
  · obtain ⟨rfl, hl⟩ := hx
    match args, hl with
    | [b, e], _ =>
        rw [top_exp] at h
        by_cases h0 : e = .func S.zero []
        · rw [h0, expTop_zero] at h; cases h
        rw [expTop_of_ne S h0] at h
        exact ⟨b, by simp, DHMonoid.expTop_fresh h⟩
  by_cases h₁ : (f = S.add ∨ f = S.mult) ∧ args.length = 2
  · obtain ⟨hf, hl⟩ := h₁
    match args, hl with
    | [a, b], _ =>
        rcases hf with rfl | rfl
        · rw [top_add, gmul] at h
          rcases List.mem_append.mp (DHGroup.gNF_eq_fresh h) with h' | h'
          · exact ⟨a, by simp, (DHGroup.gflat_atoms a _ (Or.inl h')).2⟩
          · exact ⟨b, by simp, (DHGroup.gflat_atoms b _ (Or.inl h')).2⟩
        · rw [top_mult] at h
          rcases rmul_fresh S h with h' | h'
          · exact ⟨a, by simp, h'⟩
          · exact ⟨b, by simp, h'⟩
  by_cases h₂ : f = S.neg ∧ args.length = 1
  · obtain ⟨rfl, hl⟩ := h₂
    match args, hl with
    | [a], _ =>
        rw [top_neg, ginv] at h
        exact ⟨a, by simp, (DHGroup.gflat_atoms a _ (Or.inr (DHGroup.gNF_eq_fresh h))).2⟩
  rw [top_id S f args (fun h => h.1.elim (fun h' => h₁ ⟨Or.inl h', h.2⟩)
    fun h' => h'.elim (fun h'' => h₁ ⟨Or.inr h'', h.2⟩) fun h'' => hx ⟨h'', h.2⟩) h₂] at h
  cases h

/-- **The weak freshness law.**  (The strong one fails: `exp(~n, one)` normalizes to `~n`.) -/
theorem top_fresh_occurs : NormFreshOccurs (norm (top S)) := by
  intro f args n h
  rw [norm_func] at h
  obtain ⟨a', ha', hsub⟩ := top_fresh S h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
  exact ⟨a, ha, hsub⟩

/-! ## Only AC reaches the solver -/

/-- `acTop` reads a declaration only for whether there is one. -/
private theorem acTop_congr {A B : AC.ACSpec TSig} {f : TSig.FunSym}
    (h : (A.declFor f).isSome = (B.declFor f).isSome) (args : List (GTerm TSig)) :
    AC.acTop A f args = AC.acTop B f args := by
  by_cases hl : args.length = 2
  · match args, hl with
    | [b, e], _ =>
        cases hA : A.declFor f <;> cases hB : B.declFor f <;>
          simp_all [AC.acTop]
  · rw [AC.acTop_len A f args hl, AC.acTop_len B f args hl]

/-- The two declarations are those of `add` and `mult`. -/
private theorem declFor_isSome (f : TSig.FunSym) :
    ((acSpec S).declFor f).isSome = (decide (f = S.add) || decide (f = S.mult)) := by
  by_cases ha : f = S.add
  · subst ha; simp [AC.ACSpec.declFor, acSpec]
  · by_cases hm : f = S.mult
    · subst hm; simp [AC.ACSpec.declFor, acSpec, ha, Ne.symm ha]
    · simp [AC.ACSpec.declFor, acSpec, ha, hm, Ne.symm ha, Ne.symm hm]

/-- The AC constructor of the two declarations is that of `add` at `add`, and that of `mult`
elsewhere. -/
theorem acTop_acSpec (f : TSig.FunSym) (args : List (GTerm TSig)) :
    AC.acTop (acSpec S) f args =
      if f = S.add then AC.acTop (AC.acSpec₁ S.add) f args
      else AC.acTop (AC.acSpec₁ S.mult) f args := by
  split
  · next ha =>
      subst ha
      exact acTop_congr (by simp [declFor_isSome, AC.declFor_acSpec₁]) args
  · next ha =>
      refine acTop_congr ?_ args
      by_cases hm : f = S.mult
      · subst hm; simp [declFor_isSome, AC.declFor_acSpec₁, ha]
      · simp [declFor_isSome, AC.declFor_acSpec₁, ha, hm, Ne.symm hm]

/-- **Canonical for each declaration alone, canonical for both.** -/
theorem canon_acSpec {t : GTerm TSig} (h₁ : AC.Canon (AC.acSpec₁ S.add) t)
    (h₂ : AC.Canon (AC.acSpec₁ S.mult) t) : AC.Canon (acSpec S) t := by
  induction t using GTerm.inductionOn with
  | fresh n => trivial
  | const s => trivial
  | func f args ih =>
      rw [AC.canon_func] at h₁ h₂ ⊢
      refine ⟨fun a ha => ih a ha (h₁.1 a ha) (h₂.1 a ha), ?_⟩
      rw [acTop_acSpec]
      split
      · exact h₁.2
      · exact h₂.2

/-- Normal forms are AC-canonical for `add`: a normal form is the comb of the sorted list the
group's normal form writes. -/
theorem canon_ac_add (t : GTerm TSig) (h : Canon (top S) t) : AC.Canon (AC.acSpec₁ S.add) t := by
  refine (ACU.canon_ac (op := S.toRing.add) (u := S.toRing.zero) (C := Canon (top S))
    (fun _ _ hc => canon_args hc) ?_ ?_ t h).1
  · intro t ht
    obtain ⟨X, hr, hX, rfl⟩ := isPoly_of_canon S ht
    rw [DHGroup.xflat_genc (fun v hv => (hX v (Or.inl hv)).gatom)]
    exact DHGroup.gList_sorted hr.sorted₁ _
  · intro t ht
    obtain ⟨X, _, hX, rfl⟩ := isPoly_of_canon S ht
    rw [DHGroup.xflat_genc (fun v hv => (hX v (Or.inl hv)).gatom)]
    rfl

/-- Normal forms are AC-canonical for `mult`: a normal form headed by `mult` is a monomial, the comb
of a sorted list of atoms. -/
theorem canon_ac_mult (t : GTerm TSig) (h : Canon (top S) t) : AC.Canon (AC.acSpec₁ S.mult) t := by
  have key : ∀ t, Canon (top S) t →
      Sorted (xflat S.toRing.mult S.toRing.one t) ∧
        encode S.toRing.mult S.toRing.one (xflat S.toRing.mult S.toRing.one t) = t := by
    intro t ht
    rcases (isPoly_of_canon S ht).mono_or_atom with ⟨L, hs, hL, rfl⟩ | hat
    · rw [ExpRing.xflat_encode_rAtoms hL]; exact ⟨hs, rfl⟩
    · rw [ACU.xflat_atom hat]; exact ⟨by simp [Sorted], rfl⟩
  exact (ACU.canon_ac (op := S.toRing.mult) (u := S.toRing.one) (C := Canon (top S))
    (fun _ _ hc => canon_args hc) (fun t ht => (key t ht).1) (fun t ht => (key t ht).2) t h).1

/-- **Only AC reaches the solver**: normal forms are AC-normal for both declarations. -/
theorem top_acNormal (t : GTerm TSig) :
    norm (AC.acTop (acSpec S)) (norm (top S) t) = norm (top S) t :=
  AC.canon_norm_eq _ _ (canon_acSpec S (canon_ac_add S _ (canon_norm S t))
    (canon_ac_mult S _ (canon_norm S t)))

/-! ## The clash gates -/

private theorem not_theory_of_gate {f : TSig.FunSym} (hf : shapeGate S f = true) :
    f ≠ S.add ∧ f ≠ S.neg ∧ f ≠ S.mult ∧ f ≠ S.exp := by
  simp only [shapeGate, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at hf
  exact ⟨hf.1.1.1, hf.1.1.2, hf.1.2, hf.2⟩

private theorem top_of_shapeGate {f : TSig.FunSym} (hf : shapeGate S f = true)
    (args : List (GTerm TSig)) : top S f args = .func f args := by
  obtain ⟨ha, hn, hm, he⟩ := not_theory_of_gate S hf
  exact top_id S f args (fun h => h.1.elim ha fun h' => h'.elim hm he) (fun h => hn h.1)

theorem shapeGate_of_opaqueGate {f : TSig.FunSym} (hf : opaqueGate S f = true) :
    shapeGate S f = true := by
  simp only [opaqueGate, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at hf
  simp [shapeGate, hf.1.1.1.1.1.1, hf.1.1.1.1.1.2, hf.1.1.1.2, hf.1.2]

/-- The clash gates are sound. -/
theorem gatedShape : GTermPattern.GatedShape (norm (top S)) (opaqueGate S) (shapeGate S) where
  fresh _ := rfl
  const _ := rfl
  shape f hf args := by
    rw [norm_func, top_of_shapeGate S hf]
    simp [Spine.topShape]
  argwise f hf args := by
    rw [norm_func, top_of_shapeGate S (shapeGate_of_opaqueGate S hf)]
  opaque_shape f hf := shapeGate_of_opaqueGate S hf

/-! ## The alien-head law -/

/-- A subterm headed by none of the seven symbols. -/
def Alien (u : GTerm TSig) : Prop := ∀ g bs, u = .func g bs → opaqueGate S g = true

variable {S}

private theorem Alien.not_head {u : GTerm TSig} (h : Alien S u) {g : TSig.FunSym}
    (hg : opaqueGate S g = false) : ¬ ∃ bs, u = .func g bs := by
  rintro ⟨bs, rfl⟩
  have := h _ _ rfl
  rw [hg] at this
  cases this

private theorem gate_add : opaqueGate S S.add = false := by simp [opaqueGate]
private theorem gate_neg : opaqueGate S S.neg = false := by simp [opaqueGate]
private theorem gate_zero : opaqueGate S S.zero = false := by simp [opaqueGate]
private theorem gate_mult : opaqueGate S S.mult = false := by simp [opaqueGate]
private theorem gate_one : opaqueGate S S.one = false := by simp [opaqueGate]
private theorem gate_exp : opaqueGate S S.exp = false := by simp [opaqueGate]
private theorem gate_neutral : opaqueGate S S.neutral = false := by simp [opaqueGate]

/-- An alien subterm of a group normal form at `(add, neg, zero)` is a subterm of a bag element. -/
private theorem alien_subterm_gNF {X : SBag TSig} {u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (gNF S.add S.neg S.zero X)) : ∃ v, InBag v X ∧ u.IsSubterm v := by
  rcases DHGroup.subterm_gNF X u h with h' | h' | h' | h'
  · exact absurd h' (halien.not_head gate_add)
  · exact absurd h' (halien.not_head gate_neg)
  · exact absurd ⟨[], h'⟩ (halien.not_head gate_zero)
  · exact h'

theorem alien_subterm_gmul {a b u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (gmul S.add S.neg S.zero a b)) : u.IsSubterm a ∨ u.IsSubterm b := by
  obtain ⟨v, hv, huv⟩ := alien_subterm_gNF halien h
  rcases DHGroup.inBag_gadd hv with hv | hv
  · exact Or.inl (huv.trans (DHGroup.gflat_atoms a v hv).2)
  · exact Or.inr (huv.trans (DHGroup.gflat_atoms b v hv).2)

theorem alien_subterm_ginv {a u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (ginv S.add S.neg S.zero a)) : u.IsSubterm a := by
  obtain ⟨v, hv, huv⟩ := alien_subterm_gNF halien h
  exact huv.trans (DHGroup.gflat_atoms a v hv.symm).2

/-- An alien subterm of a product of monomials is a subterm of one of them. -/
private theorem alien_subterm_mulN {m k u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (DHMonoid.mulN S.mult S.one m k)) : u.IsSubterm m ∨ u.IsSubterm k := by
  rcases DHGroup.subterm_encode _ u h with h' | h' | ⟨e, he, hue⟩
  · exact absurd h' (halien.not_head gate_mult)
  · exact absurd ⟨[], h'⟩ (halien.not_head gate_one)
  · have he' : e ∈ xflat S.mult S.one m ++ xflat S.mult S.one k := by
      rcases mem_insertAll.mp he with h'' | h''
      · exact h''
      · simp at h''
    rcases List.mem_append.mp he' with h'' | h''
    · exact Or.inl (hue.trans (ACU.isSubterm_of_mem_xflat h''))
    · exact Or.inr (hue.trans (ACU.isSubterm_of_mem_xflat h''))

theorem alien_subterm_rmul {a b u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (rmul S.toRing a b)) : u.IsSubterm a ∨ u.IsSubterm b := by
  obtain ⟨v, hv, huv⟩ := alien_subterm_gNF halien h
  have key : ∀ {P Q : List (GTerm TSig)}, (∀ m ∈ P, InBag m (gflat S.add S.neg S.zero a)) →
      (∀ k ∈ Q, InBag k (gflat S.add S.neg S.zero b)) → v ∈ ExpRing.pairs S.mult S.one P Q →
      u.IsSubterm a ∨ u.IsSubterm b := by
    intro P Q hP hQ hv'
    obtain ⟨m, hm, k, hk, rfl⟩ := ExpRing.mem_pairs (S := S.toRing) hv'
    rcases alien_subterm_mulN halien huv with h' | h'
    · exact Or.inl (h'.trans (DHGroup.gflat_atoms a m (hP m hm)).2)
    · exact Or.inr (h'.trans (DHGroup.gflat_atoms b k (hQ k hk)).2)
  rcases hv with hv | hv <;> rcases List.mem_append.mp hv with h' | h'
  · exact key (fun m hm => Or.inl hm) (fun k hk => Or.inl hk) h'
  · exact key (fun m hm => Or.inr hm) (fun k hk => Or.inr hk) h'
  · exact key (fun m hm => Or.inl hm) (fun k hk => Or.inr hk) h'
  · exact key (fun m hm => Or.inr hm) (fun k hk => Or.inl hk) h'

theorem alien_subterm_expTop {b e u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (expTop S b e)) : u.IsSubterm b ∨ u.IsSubterm e := by
  have hneu : ¬ u.IsSubterm (.func S.neutral []) := by
    intro hu
    cases hu with
    | refl => exact halien.not_head gate_neutral ⟨[], rfl⟩
    | func ha _ => simp at ha
  by_cases h0 : e = .func S.zero []
  · rw [h0, expTop_zero] at h; exact absurd h hneu
  rw [expTop_of_ne S h0] at h
  by_cases he : e = .func S.one []
  · subst he; rw [DHMonoid.expTop_one] at h; exact Or.inl h
  by_cases hb : b = .func S.neutral []
  · subst hb; rw [DHMonoid.expTop_neutral he] at h; exact absurd h hneu
  by_cases hna : Spine.IsApp S.exp b
  · obtain ⟨b', e', rfl⟩ := hna
    rw [DHMonoid.expTop_exp he] at h
    split at h
    · exact Or.inl (h.trans (.func (by simp) (.refl _)))
    · cases h with
      | refl => exact absurd ⟨_, rfl⟩ (halien.not_head gate_exp)
      | func ha hsub =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact Or.inl (hsub.trans (.func (by simp) (.refl _)))
          · rcases alien_subterm_rmul halien hsub with h' | h'
            · exact Or.inl (h'.trans (.func (by simp) (.refl _)))
            · exact Or.inr h'
  · rw [DHMonoid.expTop_other he hb hna] at h
    cases h with
    | refl => exact absurd ⟨_, rfl⟩ (halien.not_head gate_exp)
    | func ha hsub =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact Or.inl hsub
        · exact Or.inr hsub

variable (S)

/-- **The alien-head law of `top`**: at one of the seven symbols, a subterm of the result headed by
none of them is a subterm of an argument. -/
theorem top_alien_subterm (f : TSig.FunSym) (hf : opaqueGate S f = false)
    (args : List (GTerm TSig)) (u : GTerm TSig) (hu : u.IsSubterm (top S f args))
    (halien : ∀ g bs, u = .func g bs → opaqueGate S g = true) : ∃ a ∈ args, u.IsSubterm a := by
  have halien' : Alien S u := halien
  by_cases hx : f = S.exp ∧ args.length = 2
  · obtain ⟨rfl, hl⟩ := hx
    match args, hl with
    | [b, e], _ =>
        rw [top_exp] at hu
        rcases alien_subterm_expTop halien' hu with h | h
        · exact ⟨b, by simp, h⟩
        · exact ⟨e, by simp, h⟩
  by_cases h₁ : (f = S.add ∨ f = S.mult) ∧ args.length = 2
  · obtain ⟨hf', hl⟩ := h₁
    match args, hl with
    | [a, b], _ =>
        rcases hf' with rfl | rfl
        · rw [top_add] at hu
          rcases alien_subterm_gmul halien' hu with h | h
          · exact ⟨a, by simp, h⟩
          · exact ⟨b, by simp, h⟩
        · rw [top_mult] at hu
          rcases alien_subterm_rmul halien' hu with h | h
          · exact ⟨a, by simp, h⟩
          · exact ⟨b, by simp, h⟩
  by_cases h₂ : f = S.neg ∧ args.length = 1
  · obtain ⟨rfl, hl⟩ := h₂
    match args, hl with
    | [a], _ =>
        rw [top_neg] at hu
        exact ⟨a, by simp, alien_subterm_ginv halien' hu⟩
  rw [top_id S f args (fun h => h.1.elim (fun h' => h₁ ⟨Or.inl h', h.2⟩)
    fun h' => h'.elim (fun h'' => h₁ ⟨Or.inr h'', h.2⟩) fun h'' => hx ⟨h'', h.2⟩) h₂] at hu
  cases hu with
  | refl =>
      have := halien f args rfl
      rw [hf] at this
      cases this
  | func ha hsub => exact ⟨_, ha, hsub⟩

/-- **The alien-head law of the normalizer**: a normal form of an application of one of the seven
symbols that is headed by none of them is a subterm of an argument's normal form. -/
theorem top_opaque_occurs : NormOpaqueOccurs (norm (top S)) (fun f => !opaqueGate S f) := by
  intro f args hf g bs h hg
  have hf' : opaqueGate S f = false := by simpa using hf
  have hg' : opaqueGate S g = true := by simpa using hg
  rw [norm_func] at h
  obtain ⟨c, hcm, hsub⟩ := top_alien_subterm S f hf' _ (.func g bs) (by rw [h]; exact .refl _)
    (fun _ _ heq => by cases heq; exact hg')
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
  exact ⟨a, ha, hsub⟩

/-! ## The additive group -/

/-- **The degree law of the additive group**: a sum's degree is the sum of its summands', a
negation's the negation, `zero`'s `0`, since `top` computes the group's normal form at `add` and
`neg` (`DHGroup.degreeLaw_of_ops`). -/
theorem addGroup_degreeLaw : (addGroup S).DegreeLaw (norm (top S)) :=
  DHGroup.degreeLaw_of_ops (fun a b => by rw [norm_func]; exact top_add S _ _)
    (fun a => by rw [norm_func]; exact top_neg S _) (by rw [norm_func]; rfl)

/-! ## The rewrite theory -/

/-- **Exponentiation over the exponent ring as a rewrite theory modulo AC**: AC for `add` and
`mult`, the eight rules, the certified constructor, the alien-head law, and the additive group,
torsion-free.  No tables of variants and no tower head. -/
def rtheory (S : Symbols TSig) : RTheory TSig where
  ac := acSpec S
  rules := rules S
  top := top S
  cert := top_cert S
  rules_freshFree := rfl
  fresh_occurs := top_fresh_occurs S
  acNormal := top_acNormal S
  subtermNormal := top_subtermNormal S
  isOpaque := opaqueGate S
  shapeSafe := shapeGate S
  gated := gatedShape S
  alienHead := true
  alienHead_sound _ := top_opaque_occurs S
  groups := [addGroup S]
  groups_sound _ h := by
    rw [List.mem_singleton] at h
    subst h
    exact ⟨addGroup_law S, addGroup_degreeLaw S,
      by simp [SymbolGroup.inTheory, addGroup, gate_add, gate_neg, gate_zero]⟩
  torsionFree := torsionFreeGate
  torsionFree_sound _ h _ := by
    rw [List.mem_singleton] at h
    subst h
    exact addGroup_torsionFree S

theorem rtheory_rNorm : (rtheory S).rNorm = dhrNorm S := rfl

theorem rtheory_equations : (rtheory S).equations = eqs S := rfl

theorem rtheory_equations_inTheory :
    ∀ e ∈ (rtheory S).equations,
      patInTheory (rtheory S).isOpaque e.1 = true ∧ patInTheory (rtheory S).isOpaque e.2 = true := by
  intro e he
  have hadd : (rtheory S).isOpaque S.add = false := gate_add
  have hneg : (rtheory S).isOpaque S.neg = false := gate_neg
  have hzero : (rtheory S).isOpaque S.zero = false := gate_zero
  have hmult : (rtheory S).isOpaque S.mult = false := gate_mult
  have hone : (rtheory S).isOpaque S.one = false := gate_one
  have hexp : (rtheory S).isOpaque S.exp = false := gate_exp
  have hneu : (rtheory S).isOpaque S.neutral = false := gate_neutral
  rw [rtheory_equations] at he
  rcases mem_eqs S he with he | he
  · simp only [ExpRing.eqs, AC.ACSpec.equations, AC.acSpec₁, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, AC.SpineDecl.equations, Spine.swapEq, ExpRing.rules,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl) <;>
      simp [patInTheory, patInTheoryList, hadd, hneg, hzero, hmult, hone]
  · simp only [expRules, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [patInTheory, patInTheoryList, hexp, hmult, hone, hzero, hneu]

/-- **Exponentiation over the exponent ring is composable** with a model's destructor and ground
equations (`RTheory.withDestructors`). -/
theorem rtheory_composable : (rtheory S).Composable where
  topCanon := top_topCanon S
  alien_subterm := top_alien_subterm S
  equations_inTheory := rtheory_equations_inTheory S

end RTheoryObligations

end Tamalean.Theories.DHRing
