module

public import Tamalean.Metatheory.Theories.DHModule.NormalizeSpec
public import Tamalean.Metatheory.Theory.DestructorLayerSound
import Tamalean.Metatheory.Theories.DHGroup.Composable
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
import Tamalean.Metatheory.Theory.NormalizationSpecSound
import Tamalean.Metatheory.Theory.ACNormalizeSpec
import Tamalean.Metatheory.Theory.BagCountSound
import Tamalean.Metatheory.Theories.DHModule.Polynomial

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec Tamalean.Spec.Theories

/-!
# The module as a rewrite theory modulo AC

`rtheory S`: the certified constructor with the obligations of an `RTheory` besides its
certificate, adapted from exponentiation over the ring, and its composability with a model's
destructor and ground equations (`rtheory_composable`).

* **Only AC reaches the solver** (`top_acNormal`): normal forms are AC-canonical at `add`, `mult`
  and `gmult`; a `gmult`-comb is the sorted list of its factors (`isGrp_of_canon`).
* **The clash gates** (`gatedShape`): every symbol but the eight is argument-wise, and every symbol
  but `add`, `neg`, `mult`, `exp` and `gmult` keeps its shape.
* **The alien-head law** (`top_alien_subterm`): a subterm of `top f args`, for `f` one of the
  eight, that is headed by none of them is a subterm of an argument.  It gives composability, the
  law the carrier records (`alienHead`), and the weak freshness law (`top_fresh_occurs`), since a
  fresh name is headed by no symbol.  The strong law fails: `exp(~n, one)` normalizes to `~n`.
* **The additive group** (`addGroup`), torsion-free, as for exponentiation over the ring.  `gmult`
  is no group: it has no inverse symbol, and merging two factors over one base breaks the degree
  law (`g · g` is the one atom `exp(g, one + one)`).

No tables of variants and no tower head: the defaults, sound for every theory.  The search then
splits no equation at `exp`, `add`, `mult` or `gmult`, and closes such equations by comparing
normal forms once they are closed.
-/

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule

open Tamalean.Spec.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHGroup (SBag gflat gNF gmul ginv)
open Tamalean.Metatheory.Theories.DHGroup (InBag)
open Tamalean.Metatheory.Theories.ExpRing (IsPoly)
open Tamalean.Engine.Theories.ExpRing (rmul)

variable {TSig : GTermSignature}

section RTheoryObligations

variable (S : Symbols TSig)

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

/-- The three declarations are those of `add`, `mult` and `gmult`. -/
private theorem declFor_isSome (f : TSig.FunSym) :
    ((acSpec S).declFor f).isSome =
      (decide (f = S.add) || decide (f = S.mult) || decide (f = S.gmult)) := by
  by_cases ha : f = S.add
  · subst ha; simp [AC.ACSpec.declFor, acSpec]
  by_cases hm : f = S.mult
  · subst hm; simp [AC.ACSpec.declFor, acSpec, ha, Ne.symm ha]
  by_cases hg : f = S.gmult
  · subst hg; simp [AC.ACSpec.declFor, acSpec, ha, hm, Ne.symm ha, Ne.symm hm]
  simp [AC.ACSpec.declFor, acSpec, ha, hm, hg, Ne.symm ha, Ne.symm hm, Ne.symm hg]

/-- The AC constructor of the three declarations is that of `add` at `add`, that of `mult` at
`mult`, and that of `gmult` elsewhere. -/
theorem acTop_acSpec (f : TSig.FunSym) (args : List (GTerm TSig)) :
    AC.acTop (acSpec S) f args =
      if f = S.add then AC.acTop (AC.acSpec₁ S.add) f args
      else if f = S.mult then AC.acTop (AC.acSpec₁ S.mult) f args
      else AC.acTop (AC.acSpec₁ S.gmult) f args := by
  split
  · next ha =>
      subst ha
      exact acTop_congr (by simp [declFor_isSome, AC.declFor_acSpec₁]) args
  split
  · next ha hm =>
      subst hm
      exact acTop_congr (by simp [declFor_isSome, AC.declFor_acSpec₁, ha]) args
  · next ha hm =>
      refine acTop_congr ?_ args
      by_cases hg : f = S.gmult
      · subst hg; simp [declFor_isSome, AC.declFor_acSpec₁, ha, hm]
      · simp [declFor_isSome, AC.declFor_acSpec₁, ha, hm, hg, Ne.symm hg]

/-- **Canonical for each declaration alone, canonical for all three.** -/
theorem canon_acSpec {t : GTerm TSig} (h₁ : AC.Canon (AC.acSpec₁ S.add) t)
    (h₂ : AC.Canon (AC.acSpec₁ S.mult) t) (h₃ : AC.Canon (AC.acSpec₁ S.gmult) t) :
    AC.Canon (acSpec S) t := by
  induction t using GTerm.inductionOn with
  | fresh n => trivial
  | const s => trivial
  | func f args ih =>
      rw [AC.canon_func] at h₁ h₂ h₃ ⊢
      refine ⟨fun a ha => ih a ha (h₁.1 a ha) (h₂.1 a ha) (h₃.1 a ha), ?_⟩
      rw [acTop_acSpec]
      split
      · exact h₁.2
      split
      · exact h₂.2
      · exact h₃.2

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

/-- Normal forms are AC-canonical for `mult`: a normal form headed by `mult` is a monomial, the
comb of a sorted list of atoms. -/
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

/-- Normal forms are AC-canonical for `gmult`: a normal form is the comb of its sorted factors. -/
theorem canon_ac_gmult (t : GTerm TSig) (h : Canon (top S) t) :
    AC.Canon (AC.acSpec₁ S.gmult) t := by
  have key : ∀ t, Canon (top S) t → Sorted (xflat S.gmult S.neutral t) ∧
      encode S.gmult S.neutral (xflat S.gmult S.neutral t) = t := by
    intro t ht
    obtain ⟨L, hs, hL, _, rfl⟩ := isGrp_of_canon S ht
    rw [IsGrp.xflat_eq hL]; exact ⟨hs, rfl⟩
  exact (ACU.canon_ac (op := S.gmult) (u := S.neutral) (C := Canon (top S))
    (fun _ _ hc => canon_args hc) (fun t ht => (key t ht).1) (fun t ht => (key t ht).2) t h).1

/-- **Only AC reaches the solver**: normal forms are AC-normal for the three declarations. -/
theorem top_acNormal (t : GTerm TSig) :
    norm (AC.acTop (acSpec S)) (norm (top S) t) = norm (top S) t :=
  AC.canon_norm_eq _ _ (canon_acSpec S (canon_ac_add S _ (canon_norm S t))
    (canon_ac_mult S _ (canon_norm S t)) (canon_ac_gmult S _ (canon_norm S t)))

/-! ## The clash gates -/

private theorem top_of_shapeGate {f : TSig.FunSym} (hf : shapeGate S f = true)
    (args : List (GTerm TSig)) : top S f args = .func f args := by
  simp only [shapeGate, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at hf
  exact top_id S f args (fun h => h.1.elim hf.1.1.1.1 fun h' => h'.elim hf.1.1.2 fun h'' =>
    h''.elim hf.1.2 hf.2) (fun h => hf.1.1.1.2 h.1)

theorem shapeGate_of_opaqueGate {f : TSig.FunSym} (hf : opaqueGate S f = true) :
    shapeGate S f = true := by
  simp only [opaqueGate, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at hf
  simp [shapeGate, hf.1.1.1.1.1.1.1, hf.1.1.1.1.1.1.2, hf.1.1.1.1.2, hf.1.1.2, hf.2]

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

/-- A subterm headed by none of the eight symbols. -/
def Alien (u : GTerm TSig) : Prop := ∀ g bs, u = .func g bs → opaqueGate S g = true

variable {S}

private theorem Alien.not_head {u : GTerm TSig} (h : Alien S u) {g : TSig.FunSym}
    (hg : opaqueGate S g = false) : ¬ ∃ bs, u = .func g bs := by
  rintro ⟨bs, rfl⟩
  have := h _ _ rfl
  rw [hg] at this
  cases this

private theorem Alien.not_subterm_nil {u : GTerm TSig} (h : Alien S u) {g : TSig.FunSym}
    (hg : opaqueGate S g = false) : ¬ u.IsSubterm (.func g []) := by
  intro hu
  cases hu with
  | refl => exact h.not_head hg ⟨[], rfl⟩
  | func ha _ => simp at ha

private theorem gate_add : opaqueGate S S.add = false := by simp [opaqueGate]
private theorem gate_neg : opaqueGate S S.neg = false := by simp [opaqueGate]
private theorem gate_zero : opaqueGate S S.zero = false := by simp [opaqueGate]
private theorem gate_mult : opaqueGate S S.mult = false := by simp [opaqueGate]
private theorem gate_one : opaqueGate S S.one = false := by simp [opaqueGate]
private theorem gate_exp : opaqueGate S S.exp = false := by simp [opaqueGate]
private theorem gate_neutral : opaqueGate S S.neutral = false := by simp [opaqueGate]
private theorem gate_gmult : opaqueGate S S.gmult = false := by simp [opaqueGate]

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

/-- The layer of exponentiation over the ring exposes subterms of its arguments only. -/
theorem alien_subterm_dhrExpTop {b e u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (DHRing.expTop S.toDHRing b e)) : u.IsSubterm b ∨ u.IsSubterm e := by
  by_cases h0 : e = .func S.zero []
  · rw [h0, DHRing.expTop_zero] at h; exact absurd h (halien.not_subterm_nil gate_neutral)
  rw [DHRing.expTop_of_ne S.toDHRing h0] at h
  by_cases he : e = .func S.one []
  · subst he; rw [DHMonoid.expTop_one] at h; exact Or.inl h
  by_cases hb : b = .func S.neutral []
  · subst hb; rw [DHMonoid.expTop_neutral he] at h
    exact absurd h (halien.not_subterm_nil gate_neutral)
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

/-! ### The product of group elements -/

private theorem fbase_subterm (t : GTerm TSig) : (fbase S.exp t).IsSubterm t := by
  by_cases h : Spine.IsApp S.exp t
  · obtain ⟨b, p, rfl⟩ := h; rw [fbase_exp]; exact .func (by simp) (.refl _)
  · rw [fbase_of_not h]; exact .refl _

/-- An alien subterm of a factor's exponent is a subterm of the factor. -/
private theorem alien_subterm_fexp {t u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (fexp S.exp S.one t)) : u.IsSubterm t := by
  by_cases ht : Spine.IsApp S.exp t
  · obtain ⟨b, p, rfl⟩ := ht; rw [fexp_exp] at h; exact .func (by simp) h
  · rw [fexp_of_not ht] at h; exact absurd h (halien.not_subterm_nil gate_one)

/-- An alien subterm of a factor `mkF b p` is a subterm of `b` or of `p`. -/
private theorem alien_subterm_mkF {b p u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (mkF S.exp S.one b p)) : u.IsSubterm b ∨ u.IsSubterm p := by
  unfold mkF at h
  split at h
  · exact Or.inl h
  · cases h with
    | refl => exact absurd ⟨_, rfl⟩ (halien.not_head gate_exp)
    | func ha hsub =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact Or.inl hsub
        · exact Or.inr hsub

/-- Inserting a factor exposes subterms of the factor or of the list only. -/
private theorem alien_ins {f u : GTerm TSig} (halien : Alien S u) : ∀ {L : List (GTerm TSig)}
    {v : GTerm TSig}, v ∈ ins S f L → u.IsSubterm v → u.IsSubterm f ∨ ∃ w ∈ L, u.IsSubterm w
  | [], v, hv, hu => by
      rw [ins, List.mem_singleton] at hv; subst hv; exact Or.inl hu
  | g :: gs, v, hv, hu => by
      by_cases hb : fbase S.exp f = fbase S.exp g
      · simp only [ins, ite_eq_left hb] at hv
        split at hv
        · exact Or.inr ⟨v, List.mem_cons_of_mem g hv, hu⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · rcases alien_subterm_mkF halien hu with h | h
          · exact Or.inr ⟨g, by simp, h.trans (fbase_subterm g)⟩
          · rcases alien_subterm_gmul halien h with h | h
            · exact Or.inl (alien_subterm_fexp halien h)
            · exact Or.inr ⟨g, by simp, alien_subterm_fexp halien h⟩
        · exact Or.inr ⟨v, List.mem_cons_of_mem g hv, hu⟩
      · simp only [ins, ite_eq_right hb] at hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inr ⟨_, by simp, hu⟩
        · rcases alien_ins halien hv hu with h | ⟨w, hw, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨w, List.mem_cons_of_mem g hw, h⟩

private theorem alien_foldr {u : GTerm TSig} (halien : Alien S u) (L : List (GTerm TSig)) :
    ∀ {M : List (GTerm TSig)} {v : GTerm TSig}, v ∈ M.foldr (ins S) L → u.IsSubterm v →
      (∃ w ∈ L, u.IsSubterm w) ∨ ∃ w ∈ M, u.IsSubterm w
  | [], v, hv, hu => Or.inl ⟨v, hv, hu⟩
  | m :: ms, v, hv, hu => by
      rw [List.foldr_cons] at hv
      rcases alien_ins halien hv hu with h | ⟨w, hw, h⟩
      · exact Or.inr ⟨m, by simp, h⟩
      · rcases alien_foldr halien L hw h with h' | ⟨w', hw', h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨w', List.mem_cons_of_mem m hw', h'⟩

/-- An alien subterm of a sorted comb of factors is a subterm of one of them. -/
private theorem alien_subterm_comb {L : List (GTerm TSig)} {u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (encode S.gmult S.neutral (insertAll L []))) : ∃ e ∈ L, u.IsSubterm e := by
  rcases DHGroup.subterm_encode _ u h with h' | h' | ⟨e, he, hue⟩
  · exact absurd h' (halien.not_head gate_gmult)
  · exact absurd ⟨[], h'⟩ (halien.not_head gate_neutral)
  · rcases mem_insertAll.mp he with he | he
    · exact ⟨e, he, hue⟩
    · simp at he

theorem alien_subterm_gmultTop {a b u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (gmultTop S a b)) : u.IsSubterm a ∨ u.IsSubterm b := by
  obtain ⟨e, he, hue⟩ := alien_subterm_comb halien h
  rcases alien_foldr halien _ he hue with ⟨w, hw, h'⟩ | ⟨w, hw, h'⟩
  · exact Or.inl (h'.trans (ACU.isSubterm_of_mem_xflat hw))
  · exact Or.inr (h'.trans (ACU.isSubterm_of_mem_xflat hw))

theorem alien_subterm_expTop {b e u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (expTop S b e)) : u.IsSubterm b ∨ u.IsSubterm e := by
  unfold expTop at h
  split at h
  · exact absurd h (halien.not_subterm_nil gate_neutral)
  obtain ⟨v, hv, huv⟩ := alien_subterm_comb halien h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
  rcases alien_subterm_dhrExpTop halien huv with h' | h'
  · exact Or.inl (h'.trans (ACU.isSubterm_of_mem_xflat hc))
  · exact Or.inr h'

variable (S)

/-- **The alien-head law of `top`**: at one of the eight symbols, a subterm of the result headed by
none of them is a subterm of an argument. -/
theorem top_alien_subterm (f : TSig.FunSym) (hf : opaqueGate S f = false)
    (args : List (GTerm TSig)) (u : GTerm TSig) (hu : u.IsSubterm (top S f args))
    (halien : ∀ g bs, u = .func g bs → opaqueGate S g = true) : ∃ a ∈ args, u.IsSubterm a := by
  have halien' : Alien S u := halien
  by_cases h₁ : (f = S.add ∨ f = S.mult ∨ f = S.exp ∨ f = S.gmult) ∧ args.length = 2
  · obtain ⟨hf', hl⟩ := h₁
    match args, hl with
    | [a, b], _ =>
        have key : u.IsSubterm a ∨ u.IsSubterm b → ∃ c ∈ [a, b], u.IsSubterm c := fun h =>
          h.elim (fun h => ⟨a, by simp, h⟩) (fun h => ⟨b, by simp, h⟩)
        rcases hf' with rfl | rfl | rfl | rfl
        · rw [top_add] at hu; exact key (alien_subterm_gmul halien' hu)
        · rw [top_mult] at hu; exact key (alien_subterm_rmul halien' hu)
        · rw [top_exp] at hu; exact key (alien_subterm_expTop halien' hu)
        · rw [top_gmult] at hu; exact key (alien_subterm_gmultTop halien' hu)
  by_cases h₂ : f = S.neg ∧ args.length = 1
  · obtain ⟨rfl, hl⟩ := h₂
    match args, hl with
    | [a], _ =>
        rw [top_neg] at hu
        exact ⟨a, by simp, alien_subterm_ginv halien' hu⟩
  rw [top_id S f args h₁ h₂] at hu
  cases hu with
  | refl =>
      have := halien f args rfl
      rw [hf] at this
      cases this
  | func ha hsub => exact ⟨_, ha, hsub⟩

/-- **The alien-head law of the normalizer**: a normal form of an application of one of the eight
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

/-- **The weak freshness law**: a fresh name is headed by no symbol, so the alien-head law exposes
it from an argument.  (The strong law fails: `exp(~n, one)` normalizes to `~n`.) -/
theorem top_fresh_occurs : NormFreshOccurs (norm (top S)) := by
  intro f args n h
  rw [norm_func] at h
  cases hf : opaqueGate S f
  · obtain ⟨c, hcm, hsub⟩ := top_alien_subterm S f hf _ (.fresh n) (by rw [h]; exact .refl _)
      (fun _ _ heq => by cases heq)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
    exact ⟨a, ha, hsub⟩
  · rw [top_of_shapeGate S (shapeGate_of_opaqueGate S hf)] at h
    cases h

/-! ## The additive group -/

/-- **The degree law of the additive group**: a sum's degree is the sum of its summands', a
negation's the negation, `zero`'s `0`, since `top` computes the group's normal form at `add` and
`neg` (`DHGroup.degreeLaw_of_ops`). -/
theorem addGroup_degreeLaw : (addGroup S).DegreeLaw (norm (top S)) :=
  DHGroup.degreeLaw_of_ops (fun a b => by rw [norm_func]; exact top_add S _ _)
    (fun a => by rw [norm_func]; exact top_neg S _) (by rw [norm_func]; rfl)

/-! ## The rewrite theory -/

/-- **The module as a rewrite theory modulo AC**: AC for `add`, `mult` and `gmult`, the eleven
rules, the certified constructor, the alien-head law, and the additive group, torsion-free.  No
tables of variants and no tower head. -/
def rtheory (S : Symbols TSig) : RTheory TSig where
  ac := acSpec S
  rules := eqsWithoutAC S
  top := top S
  cert := top_cert S
  rules_freshFree := rfl
  fresh_occurs := top_fresh_occurs S
  acNormal := top_acNormal S
  subtermNormal := top_subtermNormal S
  isOpaque := opaqueGate S
  shapeSafe := shapeGate S
  gated := gatedShape S
  towerHead := towerGate S
  towerSinks := towerSinkGate S
  towerHead_sound f h := by
    obtain rfl : f = S.exp := by simpa [towerGate] using h
    exact ⟨gate_exp, top_towerTopS (S := S)⟩
  acInTheory d hd := by
    simp only [acSpec, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [opaqueGate]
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

theorem rtheory_rNorm : (rtheory S).rNorm = modNorm S := rfl

theorem rtheory_equations : (rtheory S).equations = EquationalTheory.equations S := rfl

theorem rtheory_equations_inTheory :
    ∀ e ∈ (rtheory S).equations,
      patInTheory (rtheory S).isOpaque e.1 = true ∧
        patInTheory (rtheory S).isOpaque e.2 = true := by
  intro e he
  have hadd : (rtheory S).isOpaque S.add = false := gate_add
  have hneg : (rtheory S).isOpaque S.neg = false := gate_neg
  have hzero : (rtheory S).isOpaque S.zero = false := gate_zero
  have hmult : (rtheory S).isOpaque S.mult = false := gate_mult
  have hone : (rtheory S).isOpaque S.one = false := gate_one
  have hexp : (rtheory S).isOpaque S.exp = false := gate_exp
  have hneu : (rtheory S).isOpaque S.neutral = false := gate_neutral
  have hgm : (rtheory S).isOpaque S.gmult = false := gate_gmult
  rw [rtheory_equations] at he
  rcases mem_eqs S he with he | he
  · simp only [ExpRing.eqs_eq, AC.ACSpec.equations, AC.acSpec₁, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, AC.SpineDecl.equations, Spine.swapEq, ExpRing.eqsWithoutAC,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl) <;>
      simp [patInTheory, patInTheoryList, hadd, hneg, hzero, hmult, hone]
  · simp only [AC.ACSpec.equations, AC.acSpec₁, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, AC.SpineDecl.equations, Spine.swapEq, DHRing.expRules, modRules,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [patInTheory, patInTheoryList, hadd, hzero, hmult, hone, hexp, hneu, hgm]

/-- **The module is composable** with a model's destructor and ground equations
(`RTheory.withDestructors`). -/
theorem rtheory_composable : (rtheory S).Composable where
  topCanon := top_topCanon S
  alien_subterm := top_alien_subterm S
  equations_inTheory := rtheory_equations_inTheory S

end RTheoryObligations

end Tamalean.Metatheory.Theories.DHModule
