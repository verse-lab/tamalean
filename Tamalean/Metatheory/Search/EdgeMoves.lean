module

import Tamalean.Metatheory.Normalized.ConstraintNormalSound
import Tamalean.Metatheory.Search.EagerMoves
public import Tamalean.Engine.Search.SolvedCheck
public import Tamalean.Engine.Search.Driver
import Tamalean.Metatheory.Proof.Checker.NodeEqSound
import Tamalean.Metatheory.Search.AttackerMoves
import Tamalean.Metatheory.Search.GraphProgress
import Tamalean.Metatheory.Search.ReachedSound
import Tamalean.Metatheory.Search.RealizationSound
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.GetD

/-!
# Two edges that edge uniqueness makes one

The solved check fails a leaf with two edges into one premise from two conclusions, or two edges
out of one linear conclusion into two premises, that the leaf does not identify
(`SolvedForm.PremiseFailure.sharedEdge`, the pairs `edgeUniqueMoves` proposes).  Tamarin enforces
edge uniqueness in its simplifier (`enforceEdgeUniqueness`, `Theory/Constraint/Solver/
Simplify.hs`), so its solved systems have no such pair.  The search proposes `edgeUnique` on such
a pair among its eager collision moves (`collisionMoves`), and the checker accepts it with
progress (`acceptedMoves_ne_nil_of_sharedEdge`): where the indices that edge uniqueness makes
equal differ there is no case, and otherwise the one case adds the equality of the two other
slots, which the leaf lacks, since they are of two classes.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search.AttackerMoves
  Tamalean.Metatheory.Refutation.Search.FormulaMoves

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **What `edgeUniqueMoves` proposes**: two edges of the context into one premise, whose sources
are not one class or not one conclusion; or two edges of the context out of one linear conclusion,
whose targets are not one class or not one premise. -/
theorem of_mem_edgeUniqueMoves {ctx : Ctx Sig} {s t s' t' : TimeMetaId} {k l k' l' : Nat}
    (h : Reduction.edgeUnique (s, k, t, l) (s', k', t', l') ∈ edgeUniqueMoves ctx) :
    Constraint.edge s k t l ∈ ctx ∧ Constraint.edge s' k' t' l' ∈ ctx ∧
      ((l = l' ∧ sameSlot ctx t t' = true ∧ ¬(k = k' ∧ sameSlot ctx s s' = true)) ∨
        (¬(l = l' ∧ sameSlot ctx t t' = true) ∧ k = k' ∧ sameSlot ctx s s' = true ∧
          (linearConclusionAt ctx s k || linearConclusionAt ctx s' k) = true)) := by
  unfold edgeUniqueMoves at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  · obtain ⟨⟨e₁, e₂⟩, hp, he⟩ := List.mem_filterMap.mp h
    obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
    have hedge : ∀ {e : EdgePos}, e ∈ ctx.filterMap (fun c => match c with
        | .edge s k t l => some (s, k, t, l)
        | _ => none) → Constraint.edge e.1 e.2.1 e.2.2.1 e.2.2.2 ∈ ctx := fun he => by
      obtain ⟨c, hc, hce⟩ := List.mem_filterMap.mp he
      cases c with
      | edge s k t l =>
          simp only [Option.some.injEq] at hce
          subst hce
          exact hc
      | _ => simp at hce
    obtain ⟨a, b, c, d⟩ := e₁
    obtain ⟨a', b', c', d'⟩ := e₂
    have hsame : ∀ x y : TimeMetaId, (x == y || classRep (slotClasses ctx) x.val ==
        classRep (slotClasses ctx) y.val) = sameSlot ctx x y := fun _ _ => rfl
    dsimp only at he
    split at he
    · rename_i hlt
      split at he
      · cases he
      · rename_i hks
        simp only [Option.some.injEq, Reduction.edgeUnique.injEq, Prod.mk.injEq] at he
        obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := he
        rw [hsame] at hlt hks
        simp only [Bool.and_eq_true, beq_iff_eq] at hlt hks
        exact ⟨hedge h₁, hedge h₂, .inl ⟨hlt.1, hlt.2, hks⟩⟩
    · rename_i hlt
      split at he
      · rename_i hks
        simp only [Option.some.injEq, Reduction.edgeUnique.injEq, Prod.mk.injEq] at he
        obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := he
        rw [hsame] at hlt hks
        simp only [Bool.and_eq_true, beq_iff_eq] at hlt hks
        exact ⟨hedge h₁, hedge h₂, .inr ⟨hlt, hks.1.1, hks.1.2, hks.2⟩⟩
      · cases he

/-- **The checker's `edgeUnique` on a pair `edgeUniqueMoves` proposes is a collision move the
search takes**: its case, where there is one, adds the equality of two slots of two classes. -/
theorem collisionCases_edgeUnique {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {next : Supply} {e₁ e₂ : EdgePos}
    (h : Reduction.edgeUnique e₁ e₂ ∈ edgeUniqueMoves ctx) :
    ∃ cases, collisionCases registry D next ctx (.edgeUnique e₁ e₂) (readCtx ctx) =
      some cases := by
  obtain ⟨s, k, t, l⟩ := e₁
  obtain ⟨s', k', t', l'⟩ := e₂
  obtain ⟨h₁, h₂, hcase⟩ := of_mem_edgeUniqueMoves h
  have hin : ∀ {x y : TimeMetaId}, sameSlot ctx x y = false →
      Constraint.eqIdx x y ∉ readCtx ctx := fun hxy hin => by
    have := classRep_eq_of_eqIdx hin
    rw [SolvedForm.slotClasses_readCtx] at this
    simp [sameSlot, this] at hxy
  -- the cases of the checker, each of which progresses
  obtain ⟨cs, hc, hprog⟩ : ∃ cs, checkReductionFromR registry D next ctx
      (.edgeUnique (s, k, t, l) (s', k', t', l')) = some cs ∧
        ∀ c ∈ cs, progresses ctx [c] (readCtx ctx) = true := by
    show ∃ cs, checkEdgeUniqueReduction registry.theory next ctx (s, k, t, l) (s', k', t', l') =
      some cs ∧ _
    unfold checkEdgeUniqueReduction
    simp only [List.contains_iff_mem.mpr h₁, List.contains_iff_mem.mpr h₂, Bool.and_self,
      ↓reduceIte]
    rcases hcase with ⟨rfl, ht, hks⟩ | ⟨hlt, rfl, hs, hlin⟩
    · simp only [beq_self_eq_true, ht, Bool.and_self, ↓reduceIte]
      by_cases hk : k = k'
      · subst hk
        have hs : sameSlot ctx s s' = false := by simpa using hks
        refine ⟨[next.case registry.theory [Constraint.eqIdx s s'] ctx], by simp,
          fun c hcm => ?_⟩
        rw [List.mem_singleton.mp hcm]
        exact progresses_case List.mem_cons_self (isNode_eqIdx s s')
          (by rw [Constraint.toNormal_eqIdx]; exact hin hs)
      · exact ⟨[], by simp [hk], fun _ h => nomatch h⟩
    · have hlt' : (l == l' && sameSlot ctx t t') = false := by
        cases hll : l == l'
        · rfl
        · simp only [beq_iff_eq] at hll
          subst hll
          simpa using hlt
      simp only [hlt', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hs, hlin,
        Bool.and_self]
      by_cases hl : l = l'
      · subst hl
        have ht : sameSlot ctx t t' = false := by simpa using hlt
        refine ⟨[next.case registry.theory [Constraint.eqIdx t t'] ctx], by simp,
          fun c hcm => ?_⟩
        rw [List.mem_singleton.mp hcm]
        exact progresses_case List.mem_cons_self (isNode_eqIdx t t')
          (by rw [Constraint.toNormal_eqIdx]; exact hin ht)
      · exact ⟨[], by simp [hl], fun _ h => nomatch h⟩
  unfold collisionCases
  simp only [prunedCasesR, checkReductionFromG, hc, Option.map_some, 
    ]
  rcases progresses_filter hprog (fun br => !prunedCase registry br.2) with h | h
  · simp [h]
  · generalize List.filter _ _ = F at h ⊢
    cases F with
    | nil => simp
    | cons c cs => simp [h]

open Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm in
/-- **A pair of edges the check reports is one `edgeUniqueMoves` proposes**: the condition on
supplies reports the pairs of that generator, on the leaf with its nodes. -/
theorem mem_edgeUniqueMoves_of_leafFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig}
    {e₁ e₂ : EdgePos}
    (hf : leafFailure registry D lemmas l = .ok (some (.goal (.premise (.sharedEdge e₁ e₂))))) :
    Reduction.edgeUnique e₁ e₂ ∈ edgeUniqueMoves l.ctx := by
  obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
  have h' := supplyFailure_of_firstFailure hff
  rw [supplyFailure_eq] at h'
  obtain ⟨f, hf', hfe⟩ := Option.map_eq_some_iff.mp h'
  cases hfe
  rcases orElse_eq_some' hf' with h1 | h2
  · obtain ⟨⟨F', s', pos'⟩, -, he⟩ := Option.map_eq_some_iff.mp h1
    cases he
  · rcases orElse_eq_some' h2 with h2 | h2
    · obtain ⟨r, hr, hre⟩ := List.exists_of_findSome?_eq_some h2
      cases r <;> cases hre
      exact hr
    · dsimp only at h2
      obtain ⟨_, -, h3⟩ := List.exists_of_findSome?_eq_some h2
      split at h3 <;> cases h3

/-- **Two edges that edge uniqueness makes one, and the leaf does not, have a move**: `edgeUnique`
on them, which the eager collision tier proposes (`edgeUniqueMoves`) and the search accepts
(`collisionCases_edgeUnique`). -/
theorem acceptedMoves_ne_nil_of_sharedEdge {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig}
    {e₁ e₂ : EdgePos}
    (hf : SolvedForm.leafFailure registry D lemmas l =
      .ok (some (.goal (.premise (.sharedEdge e₁ e₂))))) :
    acceptedMoves registry D l.ctx l.memo l.next ≠ [] := by
  have hmem := mem_edgeUniqueMoves_of_leafFailure hf
  obtain ⟨cases, hc⟩ := collisionCases_edgeUnique (registry := registry) (D := D)
    (next := l.next) hmem
  exact SolvedForm.acceptedMoves_ne_nil_of_collision
    (by simp only [collisionMoves, List.mem_append, hmem, true_or, or_true]) hc

end Tamalean.Metatheory.Refutation.Search
