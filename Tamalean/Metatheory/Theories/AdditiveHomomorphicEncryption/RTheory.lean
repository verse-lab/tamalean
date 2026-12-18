module

public import Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption.Faithful
public import Tamalean.Metatheory.Theory.DestructorLayerSound
import Tamalean.Metatheory.Theories.DHGroup.Composable
import Tamalean.Metatheory.Theory.ACNormalizeSpec

/-!
# The theory as a rewrite theory modulo AC

`rtheory S`: the certified constructor with the other obligations of an `RTheory`, and its
composability with a model's destructor and ground equations (`rtheory_composable`).

* **Only AC reaches the solver** (`top_acNormal`): a normal form is AC-canonical at `padd` and
  `hadd`, since a group normal form is the sorted comb of its Lankford list (`canon_xflat`).
* **The clash gates** (`gatedShape`): every symbol but the nine is argument-wise, and every symbol
  but `henc`, `hdec`, `hadd`, `hneg`, `padd` and `pneg` keeps its shape.
* **The alien-head law** (`top_alien_subterm`): a subterm of `top f args`, for `f` one of the nine,
  that is headed by none of them is a subterm of an argument.  It gives the weak freshness law
  (`top_fresh_occurs`); the strong law fails, as `hdec(henc(~n, hpk(k)), k)` normalizes to `~n`.

No tables of variants, no groups and no tower head: the defaults.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine

namespace Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption

open Tamalean.Spec.Theories.AdditiveHomomorphicEncryption
open Tamalean.Engine.Theory.AdditiveHomomorphicEncryption
open Tamalean.Engine.Theories.DHGroup (SBag gadd gflat gNF gmul ginv genc nfPair)
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
  Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted

variable {TSig : GTermSignature} (S : Symbols TSig)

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

private theorem declFor_isSome (f : TSig.FunSym) :
    ((acSpec S).declFor f).isSome = (decide (f = S.padd) || decide (f = S.hadd)) := by
  by_cases hp : f = S.padd
  · subst hp; simp [AC.ACSpec.declFor, acSpec]
  by_cases hh : f = S.hadd
  · subst hh; simp [AC.ACSpec.declFor, acSpec, hp, Ne.symm hp]
  simp [AC.ACSpec.declFor, acSpec, hp, hh, Ne.symm hp, Ne.symm hh]

private theorem acTop_acSpec (f : TSig.FunSym) (args : List (GTerm TSig)) :
    AC.acTop (acSpec S) f args =
      if f = S.padd then AC.acTop (AC.acSpec₁ S.padd) f args
      else AC.acTop (AC.acSpec₁ S.hadd) f args := by
  split
  · next hp =>
      subst hp
      exact acTop_congr (by simp [declFor_isSome, AC.declFor_acSpec₁]) args
  · next hp =>
      refine acTop_congr ?_ args
      by_cases hh : f = S.hadd
      · subst hh; simp [declFor_isSome, AC.declFor_acSpec₁, hp]
      · simp [declFor_isSome, AC.declFor_acSpec₁, hp, hh, Ne.symm hh]

private theorem canon_acSpec {t : GTerm TSig} (h₁ : AC.Canon (AC.acSpec₁ S.padd) t)
    (h₂ : AC.Canon (AC.acSpec₁ S.hadd) t) : AC.Canon (acSpec S) t := by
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

section
variable {add neg zero : TSig.FunSym} {nm : NormConstructor TSig}
  (hadd : ∀ a b, nm add [a, b] = gmul add neg zero a b)
  (hneg : ∀ a, nm neg [a] = ginv add neg zero a)
  (hzero : nm zero [] = .func zero [])
include hadd hneg hzero

/-- A canonical term's atoms at a group's addition are sorted, and encode it. -/
theorem canon_xflat {t : GTerm TSig} (ht : Canon nm t) :
    Sorted (xflat add zero t) ∧ encode add zero (xflat add zero t) = t := by
  obtain ⟨hcb, hr, he⟩ := canon_gflat hadd hneg hzero t ht
  rw [← he, xflat_genc (fun v hv => (hcb v (Or.inl hv)).2)]
  exact ⟨gList_sorted hr.sorted₁ _, rfl⟩

end

/-- **Only AC reaches the solver**: normal forms are AC-normal for `padd` and `hadd`. -/
theorem top_acNormal (t : GTerm TSig) :
    norm (AC.acTop (acSpec S)) (norm (top S) t) = norm (top S) t := by
  have hc := canon_heNorm S t
  have hargs : ∀ f args, Canon (top S) (.func f args) → ∀ a ∈ args, Canon (top S) a :=
    fun _ _ h => canon_args h
  refine AC.canon_norm_eq _ _ (canon_acSpec S ?_ ?_)
  · exact (ACU.canon_ac (op := S.padd) (u := S.pzero) hargs
      (fun t ht => (canon_xflat (top_padd S) (top_pneg S) rfl ht).1)
      (fun t ht => (canon_xflat (top_padd S) (top_pneg S) rfl ht).2) _ hc).1
  · exact (ACU.canon_ac (op := S.hadd) (u := S.hzero) hargs
      (fun t ht => (canon_xflat (top_hadd S) (top_hneg S) rfl ht).1)
      (fun t ht => (canon_xflat (top_hadd S) (top_hneg S) rfl ht).2) _ hc).1

/-! ## The clash gates -/

theorem shapeGate_of_opaqueGate {f : TSig.FunSym} (hf : opaqueGate S f = true) :
    shapeGate S f = true := by
  simp only [opaqueGate, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at hf
  simp [shapeGate, hf.1.1.1.1.1.1.1.1, hf.1.1.1.1.1.1.1.2, hf.1.1.1.1.1.2, hf.1.1.1.1.2,
    hf.1.1.2, hf.1.2]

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

/-- A term headed by none of the nine symbols. -/
def Alien (u : GTerm TSig) : Prop := ∀ g bs, u = .func g bs → opaqueGate S g = true

variable {S}

private theorem Alien.not_head {u : GTerm TSig} (h : Alien S u) {g : TSig.FunSym}
    (hg : opaqueGate S g = false) : ¬ ∃ bs, u = .func g bs := by
  rintro ⟨bs, rfl⟩
  have := h _ _ rfl
  rw [hg] at this
  cases this

theorem gate_henc : opaqueGate S S.henc = false := by simp [opaqueGate]
theorem gate_hdec : opaqueGate S S.hdec = false := by simp [opaqueGate]
theorem gate_hpk : opaqueGate S S.hpk = false := by simp [opaqueGate]
theorem gate_hadd : opaqueGate S S.hadd = false := by simp [opaqueGate]
theorem gate_hneg : opaqueGate S S.hneg = false := by simp [opaqueGate]
theorem gate_hzero : opaqueGate S S.hzero = false := by simp [opaqueGate]
theorem gate_padd : opaqueGate S S.padd = false := by simp [opaqueGate]
theorem gate_pneg : opaqueGate S S.pneg = false := by simp [opaqueGate]
theorem gate_pzero : opaqueGate S S.pzero = false := by simp [opaqueGate]

/-- An alien subterm of a group normal form of the nine's symbols is a subterm of an element of
the bag. -/
theorem alien_subterm_gNF {add neg zero : TSig.FunSym} (ha : opaqueGate S add = false)
    (hn : opaqueGate S neg = false) (hz : opaqueGate S zero = false) {X : SBag TSig}
    {u : GTerm TSig} (halien : Alien S u) (h : u.IsSubterm (gNF add neg zero X)) :
    ∃ v, InBag v X ∧ u.IsSubterm v := by
  rcases subterm_gNF X u h with h' | h' | h' | h'
  · exact absurd h' (halien.not_head ha)
  · exact absurd h' (halien.not_head hn)
  · exact absurd ⟨[], h'⟩ (halien.not_head hz)
  · exact h'

/-- An alien subterm of a sum of signed bags of terms is a subterm of one of the terms. -/
theorem alien_subterm_gmul {add neg zero : TSig.FunSym} (ha : opaqueGate S add = false)
    (hn : opaqueGate S neg = false) (hz : opaqueGate S zero = false) {a b u : GTerm TSig}
    (halien : Alien S u) (h : u.IsSubterm (gmul add neg zero a b)) :
    u.IsSubterm a ∨ u.IsSubterm b := by
  obtain ⟨v, hv, huv⟩ := alien_subterm_gNF ha hn hz halien h
  rcases inBag_gadd hv with hv | hv
  · exact Or.inl (huv.trans (gflat_atoms a v hv).2)
  · exact Or.inr (huv.trans (gflat_atoms b v hv).2)

theorem alien_subterm_ginv {add neg zero : TSig.FunSym} (ha : opaqueGate S add = false)
    (hn : opaqueGate S neg = false) (hz : opaqueGate S zero = false) {a u : GTerm TSig}
    (halien : Alien S u) (h : u.IsSubterm (ginv add neg zero a)) : u.IsSubterm a := by
  obtain ⟨v, hv, huv⟩ := alien_subterm_gNF ha hn hz halien h
  exact huv.trans (gflat_atoms a v hv.symm).2

theorem alien_subterm_hencTop {m k u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (hencTop S m k)) : u.IsSubterm m ∨ u.IsSubterm k := by
  obtain ⟨v, hv, huv⟩ := alien_subterm_gNF gate_hadd gate_hneg gate_hzero halien h
  obtain ⟨w, hw, rfl⟩ := inBag_encBag hv
  cases huv with
  | refl => exact absurd ⟨_, rfl⟩ (halien.not_head gate_henc)
  | func ha hsub =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact Or.inl (hsub.trans (gflat_atoms m _ hw).2)
      · exact Or.inr hsub

theorem alien_subterm_hdecTop {c s u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (hdecTop S c s)) : u.IsSubterm c ∨ u.IsSubterm s := by
  unfold hdecTop at h
  split at h
  · obtain ⟨v, hv, huv⟩ := alien_subterm_gNF gate_padd gate_pneg gate_pzero halien h
    obtain ⟨e, he, rfl⟩ := inBag_plainBag hv
    exact Or.inl ((huv.trans (plain_subterm e)).trans (gflat_atoms c e he).2)
  · cases h with
    | refl => exact absurd ⟨_, rfl⟩ (halien.not_head gate_hdec)
    | func ha hsub =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact Or.inl hsub
        · exact Or.inr hsub

variable (S)

/-- **The alien-head law of `top`**: at one of the nine symbols, a subterm of the result headed by
none of them is a subterm of an argument. -/
theorem top_alien_subterm (f : TSig.FunSym) (hf : opaqueGate S f = false)
    (args : List (GTerm TSig)) (u : GTerm TSig) (hu : u.IsSubterm (top S f args))
    (halien : ∀ g bs, u = .func g bs → opaqueGate S g = true) : ∃ a ∈ args, u.IsSubterm a := by
  have halien' : Alien S u := halien
  by_cases h : Rewritten S f args
  · rcases h with ⟨hf', hl⟩ | ⟨hf', hl⟩
    · match args, hl with
      | [a], _ =>
          refine ⟨a, by simp, ?_⟩
          rcases hf' with rfl | rfl
          · rw [top_pneg] at hu; exact alien_subterm_ginv gate_padd gate_pneg gate_pzero halien' hu
          · rw [top_hneg] at hu; exact alien_subterm_ginv gate_hadd gate_hneg gate_hzero halien' hu
    · match args, hl with
      | [a, b], _ =>
          have key : u.IsSubterm a ∨ u.IsSubterm b → ∃ c ∈ [a, b], u.IsSubterm c := fun h =>
            h.elim (fun h => ⟨a, by simp, h⟩) (fun h => ⟨b, by simp, h⟩)
          rcases hf' with rfl | rfl | rfl | rfl
          · rw [top_padd] at hu
            exact key (alien_subterm_gmul gate_padd gate_pneg gate_pzero halien' hu)
          · rw [top_hadd] at hu
            exact key (alien_subterm_gmul gate_hadd gate_hneg gate_hzero halien' hu)
          · rw [top_henc] at hu; exact key (alien_subterm_hencTop halien' hu)
          · rw [top_hdec] at hu; exact key (alien_subterm_hdecTop halien' hu)
  · rw [top_id S f args h] at hu
    cases hu with
    | refl =>
        have := halien f args rfl
        rw [hf] at this
        cases this
    | func ha hsub => exact ⟨_, ha, hsub⟩

/-- **The alien-head law of the normalizer**. -/
theorem top_opaque_occurs : NormOpaqueOccurs (norm (top S)) (fun f => !opaqueGate S f) := by
  intro f args hf g bs h hg
  have hf' : opaqueGate S f = false := by simpa using hf
  have hg' : opaqueGate S g = true := by simpa using hg
  rw [norm_func] at h
  obtain ⟨c, hcm, hsub⟩ := top_alien_subterm S f hf' _ (.func g bs) (by rw [h]; exact .refl _)
    (fun _ _ heq => by cases heq; exact hg')
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
  exact ⟨a, ha, hsub⟩

/-- **The weak freshness law**: a fresh name is headed by no symbol. -/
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

/-! ## The rewrite theory -/

/-- **The theory as a rewrite theory modulo AC**: AC for `padd` and `hadd`, the six other
equations, the certified constructor and the alien-head law. -/
def rtheory : RTheory TSig where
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
  acInTheory d hd := by
    simp only [acSpec, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact gate_padd
    · exact gate_hadd
  alienHead := true
  alienHead_sound _ := top_opaque_occurs S

theorem rtheory_equations : (rtheory S).equations = EquationalTheory.equations S := rfl

theorem rtheory_equations_inTheory :
    ∀ e ∈ (rtheory S).equations,
      patInTheory (rtheory S).isOpaque e.1 = true ∧
        patInTheory (rtheory S).isOpaque e.2 = true := by
  intro e he
  have h1 : (rtheory S).isOpaque S.henc = false := gate_henc
  have h2 : (rtheory S).isOpaque S.hdec = false := gate_hdec
  have h3 : (rtheory S).isOpaque S.hpk = false := gate_hpk
  have h4 : (rtheory S).isOpaque S.hadd = false := gate_hadd
  have h5 : (rtheory S).isOpaque S.hneg = false := gate_hneg
  have h6 : (rtheory S).isOpaque S.hzero = false := gate_hzero
  have h7 : (rtheory S).isOpaque S.padd = false := gate_padd
  have h8 : (rtheory S).isOpaque S.pneg = false := gate_pneg
  have h9 : (rtheory S).isOpaque S.pzero = false := gate_pzero
  rw [rtheory_equations] at he
  simp only [EquationalTheory.equations, Theories.AC.equations, eqsWithoutAC, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [patInTheory, patInTheoryList, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- **The theory is composable** with a model's destructor and ground equations
(`RTheory.withDestructors`). -/
theorem rtheory_composable : (rtheory S).Composable where
  topCanon := top_topCanon S
  alien_subterm := top_alien_subterm S
  equations_inTheory := rtheory_equations_inTheory S

end Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption
