module

public import Tamalean.Engine.Theory.ClashGated
import Tamalean.Metatheory.Theory.ClashSound
import Tamalean.Metatheory.Theory.ACNormalizeSpec
import Tamalean.Metatheory.Theory.NormalizationSpecSound
public import Mathlib.Data.List.Basic

/-!
# The gated clash: the proofs

The soundness of `clash` gated by what a normalizer preserves.  The code they are about is in
`ClashGated.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {TSig : GTermSignature}

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

section

variable {N : GTerm TSig → GTerm TSig} {isOpaque shapeSafe : TSig.FunSym → Bool}

private theorem ne_of_topShape_ne {A B : GTerm TSig}
    (h : Spine.topShape (N A) ≠ Spine.topShape (N B)) : N A ≠ N B :=
  fun he => h (by rw [he])

/-! ### Towers -/

/-- The atom of a tower is an atom. -/
theorem towerAtom_atom {f : TSig.FunSym} :
    ∀ {p : GTermPattern TSig} {a : GTerm TSig}, towerAtom f p = some a →
      (match a with | .func _ _ => false | _ => true) = true
  | .fresh _, _, h | .const _, _, h => by
      simp only [towerAtom, Option.some.injEq] at h; subst h; rfl
  | .func g [b, _], _, h => by
      simp only [towerAtom] at h
      split at h
      · exact towerAtom_atom h
      · cases h
  | .metaVar _, _, h | .func _ [], _, h | .func _ [_], _, h
  | .func _ (_ :: _ :: _ :: _), _, h => by simp [towerAtom] at h

/-- **A tower normalizes into the tower over its atom, or into a sink**, by the tower law of its
head. -/
theorem towerAtom_inTower (hN : GatedShape N isOpaque shapeSafe) {f : TSig.FunSym}
    {sinks : List TSig.FunSym} (hT : TowerLaw N f sinks) :
    ∀ {p : GTermPattern TSig} {a : GTerm TSig}, towerAtom f p = some a →
      ∀ tv, InTowerS sinks f a (N (p.eval tv))
  | .fresh _, _, h, _ => by
      simp only [towerAtom, Option.some.injEq] at h; subst h; exact .inl (.inl (hN.fresh _))
  | .const _, _, h, _ => by
      simp only [towerAtom, Option.some.injEq] at h; subst h; exact .inl (.inl (hN.const _))
  | .func g [b, e], _, h, tv => by
      simp only [towerAtom] at h
      split at h
      · subst g
        simp only [eval_func, List.map_cons, List.map_nil]
        exact hT _ (towerAtom_atom h) _ _ (towerAtom_inTower hN hT h tv)
      · cases h
  | .metaVar _, _, h, _ | .func _ [], _, h, _ | .func _ [_], _, h, _
  | .func _ (_ :: _ :: _ :: _), _, h, _ => by simp [towerAtom] at h

/-- With no sinks, a term of the tower with sinks is a term of the tower. -/
theorem inTowerS_nil {f : TSig.FunSym} {a t : GTerm TSig} (h : InTowerS [] f a t) :
    InTower f a t := by
  rcases h with h | ⟨_, hs, -⟩
  · exact h
  · cases hs

/-- A term in a tower over an atom, with sinks, is that atom, an application of the tower's head
to two arguments, or a sink applied to no argument. -/
theorem topShape_of_inTowerS {sinks : List TSig.FunSym} {f : TSig.FunSym} {a t : GTerm TSig}
    (ha : (match a with | .func _ _ => false | _ => true) = true) (h : InTowerS sinks f a t) :
    Spine.topShape t = none ∨ Spine.topShape t = some (f, 2) ∨
      ∃ s ∈ sinks, Spine.topShape t = some (s, 0) := by
  rcases h with (h | ⟨w, h⟩) | ⟨s, hs, h⟩ <;> rw [h]
  · left
    cases a with
    | func _ _ => cases ha
    | _ => rfl
  · right; left; rfl
  · right; right; exact ⟨s, hs, rfl⟩

/-- A name other than the atom is in no tower over the atom, with or without sinks. -/
theorem not_inTowerS_name {sinks : List TSig.FunSym} {f : TSig.FunSym} {a t : GTerm TSig}
    (ht : (match t with | .func _ _ => false | _ => true) = true) (hne : a ≠ t)
    (h : InTowerS sinks f a t) : False := by
  rcases h with (h | ⟨w, h⟩) | ⟨s, -, h⟩
  · exact hne h.symm
  · subst h; cases ht
  · subst h; cases ht

/-- Towers over two different atoms have no term in common. -/
theorem inTower_ne {f : TSig.FunSym} {a a' t t' : GTerm TSig}
    (ha : (match a with | .func _ _ => false | _ => true) = true)
    (ha' : (match a' with | .func _ _ => false | _ => true) = true) (hne : a ≠ a')
    (h : InTower f a t) (h' : InTower f a' t') : t ≠ t' := by
  rintro rfl
  rcases h with rfl | ⟨w, rfl⟩ <;> rcases h' with he | ⟨w', he⟩
  · exact hne he
  · subst he; cases ha
  · subst he; cases ha'
  · injection he with _ he; injection he with he; exact hne he

/-- **The tower law of a normalizing constructor is the tower law of its normalizer.** -/
theorem towerLaw_of_top {top : Normalization.NormConstructor TSig} {f : TSig.FunSym}
    {sinks : List TSig.FunSym} (h : TowerTopS top f sinks) :
    TowerLaw (Normalization.norm top) f sinks := by
  intro a ha b e hb
  rw [Normalization.norm_func]
  simp only [List.map_cons, List.map_nil]
  rcases hb with (hb | ⟨w, hb⟩) | ⟨s, hs, hb⟩ <;> rw [hb]
  · exact (h a ha a _).1
  · exact (h a ha w _).2.1
  · exact (h a ha a _).2.2 s hs

/-- **Soundness of `towerApart`.** -/
theorem towerApart_sound (hN : GatedShape N isOpaque shapeSafe) {tower : TSig.FunSym → Bool}
    {sinks : TSig.FunSym → List TSig.FunSym} (hT : ∀ f, tower f = true → TowerLaw N f (sinks f))
    {p q : GTermPattern TSig} (h : towerApart shapeSafe tower sinks p q = true) :
    ∀ tv tv', N (p.eval tv) ≠ N (q.eval tv') := by
  intro tv tv'
  match p, h with
  | .func f xs, h =>
    simp only [towerApart, Bool.and_eq_true] at h
    obtain ⟨hf, h⟩ := h
    split at h
    · rename_i a hp
      have hin := towerAtom_inTower hN (hT f hf) hp tv
      have ha := towerAtom_atom hp
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · split at h
        · rename_i a' hq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨hne, hk⟩ := h
          cases q with
          | func g ys =>
            have hs : sinks f = [] := by simpa using hk
            have hin' := towerAtom_inTower hN (hT f hf) hq tv'
            rw [hs] at hin hin'
            exact inTower_ne ha (towerAtom_atom hq) hne (inTowerS_nil hin) (inTowerS_nil hin')
          | fresh n =>
            simp only [towerAtom, Option.some.injEq] at hq
            subst hq
            intro he
            rw [eval_fresh, hN.fresh] at he
            rw [he] at hin
            exact not_inTowerS_name rfl hne hin
          | const c =>
            simp only [towerAtom, Option.some.injEq] at hq
            subst hq
            intro he
            rw [eval_const, hN.const] at he
            rw [he] at hin
            exact not_inTowerS_name rfl hne hin
          | metaVar _ => simp [towerAtom] at hq
        · cases h
      · cases q with
        | func g ys =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hgs, hgf⟩, hgk⟩ := h
          refine ne_of_topShape_ne (fun he => ?_)
          rw [eval_func g, hN.shape g hgs] at he
          rcases topShape_of_inTowerS ha hin with h1 | h1 | ⟨s, hs, h1⟩ <;> rw [h1] at he
          · cases he
          · simp only [Option.some.injEq, Prod.mk.injEq] at he
            exact hgf he.1.symm
          · simp only [Option.some.injEq, Prod.mk.injEq] at he
            exact hgk (he.1 ▸ hs)
        | _ => cases h
    · cases h

mutual
/-- **Soundness of the gated clash**, in the two-valuation form of `clash_sound`. -/
theorem clashGated_sound (hN : GatedShape N isOpaque shapeSafe) {tower : TSig.FunSym → Bool}
    {sinks : TSig.FunSym → List TSig.FunSym} (hT : ∀ f, tower f = true → TowerLaw N f (sinks f)) :
    ∀ {p q : GTermPattern TSig},
    clashGated N isOpaque shapeSafe tower sinks p q = true →
    ∀ tv tv', N (p.eval tv) ≠ N (q.eval tv')
  | .fresh n, .fresh m, h, tv, tv' => by
      simp only [clashGated, decide_eq_true_eq] at h
      simpa [hN.fresh] using h
  | .const s, .const s', h, tv, tv' => by
      simp only [clashGated, decide_eq_true_eq] at h
      simpa [hN.const] using h
  | .fresh _, .const _, _, _, _ | .const _, .fresh _, _, _, _ => by simp [hN.fresh, hN.const]
  | .func f xs, .func g ys, h, tv, tv' => by
      simp only [clashGated, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [eval_func]
      rcases h with ((⟨⟨hf, hg⟩, hfg | hlen⟩ | ⟨⟨hop, hfg⟩, hargs⟩) | ht) | ht
      · refine ne_of_topShape_ne (fun he => hfg ?_)
        rw [hN.shape f hf, hN.shape g hg] at he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        exact he.1
      · refine ne_of_topShape_ne (fun he => hlen ?_)
        rw [hN.shape f hf, hN.shape g hg] at he
        simp only [Option.some.injEq, Prod.mk.injEq, List.length_map] at he
        exact he.2
      · subst hfg
        rw [hN.argwise f hop, hN.argwise f hop]
        intro he
        injection he with _ he
        exact clashGatedList_sound hN hT hargs tv tv' he
      · simpa using towerApart_sound hN hT ht tv tv'
      · exact fun he => towerApart_sound hN hT ht tv' tv (by simpa using he.symm)
  | .metaVar _, _, h, _, _ => by simp [clashGated] at h
  | .fresh _, .metaVar _, h, _, _ | .const _, .metaVar _, h, _, _ => by simp [clashGated] at h
  | .func _ _, .metaVar _, h, _, _ => by simp [clashGated] at h
  | .fresh n, .func g ys, h, tv, tv' => by
      simp only [clashGated, Bool.or_eq_true] at h
      rcases h with h | h
      · refine ne_of_topShape_ne ?_
        simp only [eval_fresh, eval_func]
        rw [topShape_atom hN (t := .fresh n) rfl, hN.shape g h]
        simp
      · exact fun he => towerApart_sound hN hT h tv' tv he.symm
  | .const c, .func g ys, h, tv, tv' => by
      simp only [clashGated, Bool.or_eq_true] at h
      rcases h with h | h
      · refine ne_of_topShape_ne ?_
        simp only [eval_const, eval_func]
        rw [topShape_atom hN (t := .const c) rfl, hN.shape g h]
        simp
      · exact fun he => towerApart_sound hN hT h tv' tv he.symm
  | .func g xs, .fresh n, h, tv, tv' => by
      simp only [clashGated, Bool.or_eq_true] at h
      rcases h with h | h
      · refine ne_of_topShape_ne ?_
        simp only [eval_fresh, eval_func]
        rw [topShape_atom hN (t := .fresh n) rfl, hN.shape g h]
        simp
      · exact fun he => towerApart_sound hN hT h tv tv' he
  | .func g xs, .const c, h, tv, tv' => by
      simp only [clashGated, Bool.or_eq_true] at h
      rcases h with h | h
      · refine ne_of_topShape_ne ?_
        simp only [eval_const, eval_func]
        rw [topShape_atom hN (t := .const c) rfl, hN.shape g h]
        simp
      · exact fun he => towerApart_sound hN hT h tv tv' he

theorem clashGatedList_sound (hN : GatedShape N isOpaque shapeSafe) {tower : TSig.FunSym → Bool}
    {sinks : TSig.FunSym → List TSig.FunSym} (hT : ∀ f, tower f = true → TowerLaw N f (sinks f)) :
    ∀ {xs ys : List (GTermPattern TSig)},
    clashGatedList N isOpaque shapeSafe tower sinks xs ys = true →
    ∀ tv tv', (xs.map (eval · tv)).map N ≠ (ys.map (eval · tv')).map N
  | x :: xs, y :: ys, h, tv, tv' => by
      simp only [clashGatedList, Bool.or_eq_true] at h
      simp only [List.map_cons]
      rcases h with hxy | hxs
      · exact fun he => clashGated_sound hN hT hxy tv tv' (by injection he)
      · exact fun he => clashGatedList_sound hN hT hxs tv tv' (by injection he)
  | [], _, h, _, _ => by simp [clashGatedList] at h
  | _ :: _, [], h, _, _ => by simp [clashGatedList] at h
end

end

end GTermPattern

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {TSig : GTermSignature}

namespace AC
open Tamalean.Engine.AC

theorem acGatedShape (A : ACSpec TSig) :
    GTermPattern.GatedShape (acNorm A) (fun f => (A.declFor f).isNone) (fun _ => true) where
  fresh _ := rfl
  const _ := rfl
  shape f _ args := by
    rw [topShape_acNorm]; rfl
  argwise f h args :=
    acNorm_func_id A f args (Or.inl (Option.isNone_iff_eq_none.mp h))
  opaque_shape _ _ := rfl

theorem acClash_sound (A : ACSpec TSig) {p q : GTermPattern TSig} :
    acClash A p q = true → ∀ tv tv', acNorm A (p.eval tv) ≠ acNorm A (q.eval tv') :=
  GTermPattern.clashGated_sound (acGatedShape A) (fun _ h => by cases h)

end AC

end Tamalean.Metatheory
