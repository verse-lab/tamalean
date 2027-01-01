module

public import Tamalean.Metatheory.Theory.TableArgs
import Tamalean.Metatheory.Theory.SpineSubterm
public import Tamalean.Metatheory.Theories.DHGroup.SymbolNormalizer
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
public import Mathlib.Data.Finset.Basic

/-!
# Subterms of the DH group's normal forms, and its table of exponentiation

The DH group is composable by its table (`DHGroup.rtheory_composable`,
`DHGroup/SymbolNormalizer.lean`).  This file keeps what the table does not give: where the subterms
of a group normal form come from (`subterm_gNF`, generic in the group's symbols, which the module
reads), and that the table of exponentiation has its argument patterns as the closer of irreducible
applications reads them over every layer (`rtheory_caseArgs`), so the carrier of every model over
the group has the law where its ground equations do (`Search.TablesArgsNormal.withDestructors`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.SymbolNormalizer (actionTable actionUnitExponent actionNeutralBase
  actionCollapse actionTower actionIrreducible)
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Engine.Theories.DHGroup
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

/-- **The argument patterns of the table of exponentiation are as the closer of irreducible
applications reads them over every layer** (`RTheory.CaseArgs`): the base `exp(?0, ?1)` of a
tower that collapses or does not, under the case's normal-form condition, at `exp`, whose table
the search splits on; the metavariables; and `one` and `DH-neutral`, closed and their own normal
forms (`canon_one`, `canon_neutral`). -/
theorem rtheory_caseArgs : (rtheory S).CaseArgs := by
  intro V hV c hc
  obtain rfl : V = expVariants S :=
    List.mem_singleton.mp (rtheory_variants S ▸ (hV : V ∈ (rtheory S).variants))
  have hone := canon_norm_eq S _ (canon_one S)
  have hneu := canon_norm_eq S _ (canon_neutral S)
  simp only [expVariants, actionTable, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    simp [RTheory.caseArgsB, RTheory.splitTableOf, rtheory_rNorm, dhgNorm, rtheory_variants,
      expVariants, actionTable, actionUnitExponent,
      actionNeutralBase, actionCollapse,
      actionTower, actionIrreducible, hone, hneu]

end Tamalean.Metatheory.Theories.DHGroup
