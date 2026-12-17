module

import Tamalean.Metatheory.Theories.DHGroup.Theory
public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Metatheory.Theory.TableArgs
import Tamalean.Metatheory.Theory.SpineSubterm
public import Tamalean.Metatheory.Theories.DHGroup.NormalizeSpec
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
public import Mathlib.Data.Finset.Basic

/-!
# The DH group is composable

`DHGroup.rtheory S` satisfies the destructor layer's `Composable` obligations, so
`builtins: diffie-hellman` combines with a model's own destructor equations.  The one
substantive fact is that `top` never manufactures foreign structure: every subterm of a
group normal form is a `mult`/`inv`/`one` node or a subterm of an argument's signed bag,
and the bags' atoms are subterms of the arguments (`gflat_atoms`).

Its table of exponentiation has its argument patterns as the closer of irreducible
applications reads them over every layer (`rtheory_caseArgs`), so the carrier of every model
over the group has the law where its ground equations do
(`Search.TablesArgsNormal.withDestructors`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Spec.Theories.DHGroup
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Spine Tamalean.Engine.Spine
open Tamalean.Engine.Theories.Xor (encode)

variable {TSig : GTermSignature}

section Generic

variable {mult inv one : TSig.FunSym}

/-- A subterm of an encoding is a `mult`-application, the unit, or a subterm of an element. -/
theorem subterm_encode (l : List (GTerm TSig)) (u : GTerm TSig)
    (h : u.IsSubterm (encode mult one l)) :
    (∃ bs, u = .func mult bs) ∨ u = .func one [] ∨ ∃ e ∈ l, u.IsSubterm e := by
  match l with
  | [] =>
      simp only [encode, Xor.zeroT] at h
      cases h with
      | refl => exact Or.inr (Or.inl rfl)
      | func ha _ => simp at ha
  | c :: cs =>
      simp only [encode] at h
      rcases subterm_rebuild mult cs c u h with h' | h' | ⟨e, he, hue⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inr ⟨c, by simp, h'⟩)
      · exact Or.inr (Or.inr ⟨e, by simp [he], hue⟩)

/-- A subterm of a Lankford normal form is a `mult`/`inv` application, the unit, or a
subterm of a bag element. -/
theorem subterm_genc (P Q : List (GTerm TSig)) (u : GTerm TSig)
    (h : u.IsSubterm (genc mult inv one P Q)) :
    (∃ bs, u = .func mult bs) ∨ (∃ bs, u = .func inv bs) ∨ u = .func one [] ∨
      ∃ v, InBag v (P, Q) ∧ u.IsSubterm v := by
  rw [genc_def] at h
  rcases subterm_encode _ u h with h' | h' | ⟨e, he, hue⟩
  · exact Or.inl h'
  · exact Or.inr (Or.inr (Or.inl h'))
  · match Q, he with
    | [], he => exact Or.inr (Or.inr (Or.inr ⟨e, Or.inl (by simpa using he), hue⟩))
    | q :: qs, he =>
        rw [gList_cons] at he
        rcases sortedInsert_mem he with rfl | he'
        · cases hue with
          | refl => exact Or.inr (Or.inl ⟨_, rfl⟩)
          | func ha hsub =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              subst ha
              rcases subterm_encode _ u hsub with h'' | h'' | ⟨e', he', hue'⟩
              · exact Or.inl h''
              · exact Or.inr (Or.inr (Or.inl h''))
              · exact Or.inr (Or.inr (Or.inr ⟨e', Or.inr he', hue'⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨e, Or.inl he', hue⟩))

/-- …and a subterm of `gNF X` that is none of those is a subterm of an atom of `X`. -/
theorem subterm_gNF (X : SBag TSig) (u : GTerm TSig) (h : u.IsSubterm (gNF mult inv one X)) :
    (∃ bs, u = .func mult bs) ∨ (∃ bs, u = .func inv bs) ∨ u = .func one [] ∨
      ∃ v, InBag v X ∧ u.IsSubterm v := by
  rw [gNF_def] at h
  rcases subterm_genc _ _ u h with h' | h' | h' | ⟨v, hv, huv⟩
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr (Or.inl h'))
  · exact Or.inr (Or.inr (Or.inr ⟨v, mem_nfPair hv, huv⟩))

end Generic

variable (S : Symbols TSig)

/-- The group's own `Canon` is the generic one at `top S`. -/
theorem canon_iff : ∀ t : GTerm TSig, Canon S t ↔ Normalization.Canon (top S) t
  | .fresh _ => Iff.rfl
  | .const _ => Iff.rfl
  | .func f args => by
      rw [Normalization.canon_func]
      simp only [Canon]
      constructor
      · rintro ⟨hl, hfix⟩
        exact ⟨fun a ha => (canon_iff a).mp (canonList_mem hl a ha), hfix⟩
      · rintro ⟨hl, hfix⟩
        exact ⟨canonList_of_forall fun a ha => (canon_iff a).mpr (hl a ha), hfix⟩
where
  canonList_mem : ∀ {l : List (GTerm TSig)}, CanonList S l → ∀ a ∈ l, Canon S a
    | [], _, a, ha => by simp at ha
    | _ :: _, ⟨h1, h2⟩, a, ha => by
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact h1
        · exact canonList_mem h2 a ha
  canonList_of_forall : ∀ {l : List (GTerm TSig)}, (∀ a ∈ l, Canon S a) → CanonList S l
    | [], _ => trivial
    | _ :: _, h => ⟨h _ (by simp), canonList_of_forall fun a ha => h a (by simp [ha])⟩

theorem top_topCanon : TopCanon (top S) := by
  intro f args hargs
  rw [← canon_iff]
  exact canon_top S f args fun a ha => (canon_iff S a).mpr (Normalization.canonList_iff.mp hargs a ha)

/-- A "foreign" subterm: not headed by one of the five DH symbols. -/
def Alien (u : GTerm TSig) : Prop := ∀ g bs, u = .func g bs → opaqueGate S g = true

private theorem alien_not_mult {u : GTerm TSig} (h : Alien S u) : ¬ ∃ bs, u = .func S.mult bs := by
  rintro ⟨bs, rfl⟩; have := h _ _ rfl; simp [opaqueGate] at this
private theorem alien_not_inv {u : GTerm TSig} (h : Alien S u) : ¬ ∃ bs, u = .func S.inv bs := by
  rintro ⟨bs, rfl⟩; have := h _ _ rfl; simp [opaqueGate] at this
private theorem alien_not_one {u : GTerm TSig} (h : Alien S u) : u ≠ .func S.one [] := by
  rintro rfl; have := h _ _ rfl; simp [opaqueGate] at this
private theorem alien_not_exp {u : GTerm TSig} (h : Alien S u) : ¬ ∃ bs, u = .func S.exp bs := by
  rintro ⟨bs, rfl⟩; have := h _ _ rfl; simp [opaqueGate] at this
private theorem alien_not_neutral {u : GTerm TSig} (h : Alien S u) : u ≠ .func S.neutral [] := by
  rintro rfl; have := h _ _ rfl; simp [opaqueGate] at this

/-- An alien subterm of the group product of two terms is a subterm of one of them. -/
theorem alien_subterm_gmul {a b u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (gmul S.mult S.inv S.one a b)) : u.IsSubterm a ∨ u.IsSubterm b := by
  rcases subterm_gNF _ u h with h' | h' | h' | ⟨v, hv, huv⟩
  · exact absurd h' (alien_not_mult S halien)
  · exact absurd h' (alien_not_inv S halien)
  · exact absurd h' (alien_not_one S halien)
  · rcases inBag_gadd hv with hv | hv
    · exact Or.inl (huv.trans (gflat_atoms a v hv).2)
    · exact Or.inr (huv.trans (gflat_atoms b v hv).2)

theorem alien_subterm_ginv {a u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (ginv S.mult S.inv S.one a)) : u.IsSubterm a := by
  rcases subterm_gNF _ u h with h' | h' | h' | ⟨v, hv, huv⟩
  · exact absurd h' (alien_not_mult S halien)
  · exact absurd h' (alien_not_inv S halien)
  · exact absurd h' (alien_not_one S halien)
  · have hv' : InBag v (gflat S.mult S.inv S.one a) := by
      rcases hv with hv | hv
      · exact Or.inr hv
      · exact Or.inl hv
    exact huv.trans (gflat_atoms a v hv').2

theorem alien_subterm_expTop {b e u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (DHMonoid.expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) b e)) :
    u.IsSubterm b ∨ u.IsSubterm e := by
  by_cases he : e = .func S.one []
  · subst he; rw [DHMonoid.expTop_one] at h; exact Or.inl h
  by_cases hb : b = .func S.neutral []
  · subst hb; rw [DHMonoid.expTop_neutral he] at h
    cases h with
    | refl => exact absurd rfl (alien_not_neutral S halien)
    | func ha _ => simp at ha
  by_cases hna : Spine.IsApp S.exp b
  · obtain ⟨b', e', rfl⟩ := hna
    rw [DHMonoid.expTop_exp he] at h
    split at h
    · exact Or.inl (h.trans (.func (by simp) (.refl _)))
    · cases h with
      | refl => exact absurd ⟨_, rfl⟩ (alien_not_exp S halien)
      | func ha hsub =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact Or.inl (hsub.trans (.func (by simp) (.refl _)))
          · rcases alien_subterm_gmul S halien hsub with h' | h'
            · exact Or.inl (h'.trans (.func (by simp) (.refl _)))
            · exact Or.inr h'
  · rw [DHMonoid.expTop_other he hb hna] at h
    cases h with
    | refl => exact absurd ⟨_, rfl⟩ (alien_not_exp S halien)
    | func ha hsub =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact Or.inl hsub
        · exact Or.inr hsub

theorem rtheory_alien_subterm :
    ∀ f, (rtheory S).isOpaque f = false → ∀ (args : List (GTerm TSig)) (u : GTerm TSig),
      u.IsSubterm ((rtheory S).top f args) →
      (∀ g bs, u = .func g bs → (rtheory S).isOpaque g = true) →
      ∃ a ∈ args, u.IsSubterm a := by
  intro f hf args u hu halien
  change u.IsSubterm (top S f args) at hu
  have halien' : Alien S u := halien
  by_cases h₂ : (f = S.mult ∨ f = S.exp) ∧ args.length = 2
  · obtain ⟨hf₂, hl⟩ := h₂
    match args, hl with
    | [a, b], _ =>
        rcases hf₂ with rfl | rfl
        · rw [top_mult] at hu
          rcases alien_subterm_gmul S halien' hu with h | h
          · exact ⟨a, by simp, h⟩
          · exact ⟨b, by simp, h⟩
        · rw [top_exp] at hu
          rcases alien_subterm_expTop S halien' hu with h | h
          · exact ⟨a, by simp, h⟩
          · exact ⟨b, by simp, h⟩
  · by_cases h₁ : f = S.inv ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := h₁
      match args, hl with
      | [a], _ =>
          rw [top_inv] at hu
          exact ⟨a, by simp, alien_subterm_ginv S halien' hu⟩
    · rw [top_id S f args h₂ h₁] at hu
      cases hu with
      | refl =>
          have := halien f args rfl
          change opaqueGate S f = true at this
          have hf' : opaqueGate S f = false := hf
          rw [hf'] at this; cases this
      | func ha hsub => exact ⟨_, ha, hsub⟩

theorem rtheory_equations_inTheory :
    ∀ e ∈ (rtheory S).equations,
      patInTheory (rtheory S).isOpaque e.1 = true ∧ patInTheory (rtheory S).isOpaque e.2 = true := by
  intro e he
  have hin : ∀ g, (g = S.exp ∨ g = S.mult ∨ g = S.inv ∨ g = S.one ∨ g = S.neutral) →
      (rtheory S).isOpaque g = false := by
    rintro g (rfl | rfl | rfl | rfl | rfl) <;> simp [rtheory, opaqueGate]
  have hexp := hin S.exp (Or.inl rfl)
  have hmul := hin S.mult (Or.inr (Or.inl rfl))
  have hinv := hin S.inv (Or.inr (Or.inr (Or.inl rfl)))
  have hone := hin S.one (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hneu := hin S.neutral (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  simp only [RTheory.equations, rtheory, List.mem_append] at he
  rcases he with he | he
  · simp only [AC.ACSpec.equations, AC.acSpec₁, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, AC.SpineDecl.equations, Spine.swapEq, List.mem_append,
      List.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [patInTheory, patInTheoryList, hmul]
  · simp only [eqsWithoutAC, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [patInTheory, patInTheoryList, hexp, hmul, hinv, hone, hneu]

/-- **The DH group is composable.** -/
theorem rtheory_composable : (rtheory S).Composable where
  topCanon := top_topCanon S
  alien_subterm := rtheory_alien_subterm S
  equations_inTheory := rtheory_equations_inTheory S

/-- **The argument patterns of the table of exponentiation are as the closer of irreducible
applications reads them over every layer** (`RTheory.CaseArgs`): the base `exp(?0, ?1)` of a
tower that collapses or does not, under the case's normal-form condition, at `exp`, whose table
the search splits on; the metavariables; and `one` and `DH-neutral`, closed and their own normal
forms (`canon_one`, `canon_neutral`). -/
theorem rtheory_caseArgs : (rtheory S).CaseArgs := by
  intro V hV c hc
  obtain rfl : V = expVariants S := List.mem_singleton.mp hV
  have hone := canon_norm_eq S _ (canon_one S)
  have hneu := canon_norm_eq S _ (canon_neutral S)
  simp only [expVariants, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    simp [RTheory.caseArgsB, RTheory.splitTableOf, RTheory.rNorm, rtheory, expVariants,
      variantUnitExponent, variantNeutralBase, variantCollapse, variantTower, variantIrreducible,
      mv, hone, hneu]

end Tamalean.Metatheory.Theories.DHGroup
