import Tamalean.Core.Search.Invariant.GuardedUniversals
import Tamalean.Core.Proof.Checker.SubstituteSound
import Tamalean.Core.Proof.Checker.NormalizeSound

/-!
# A realization of a context the checker reaches realizes the seed

Every case of a reduction the checker accepts puts constraints in front of the context (the
shapes `AddsGuarded` records, `GuardedUniversals.lean`), or, for the substitution of a
definition and for a rewriting, says what the context says, under the same valuations and the
same provider assignment (`checkSubstituteReduction_iff`, `checkNormalizeReduction_iff`).  Over a
carrier without tables of variants and without groups, no reduction replaces a constraint:
`solveFor` and the variants do not apply.  So the valuations and the provider assignment under
which a trace realizes a context the checker reaches from a seed realize the seed
(`Reached.holds_seed`): a leaf of the search forgets nothing of the lemma's negation.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **Every case keeps the context**: valuations and a provider assignment under which a trace
realizes a case realize the context. -/
def KeepsCtx (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) :
    Prop :=
  ∀ c ∈ cases, ∀ (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (π : Nat → Nat → Option (Nat × Nat)), (∀ d ∈ c.2, d.holds registry dt tv iv π) →
      ∀ d ∈ ctx, d.holds registry dt tv iv π

/-- A case that puts constraints in front of the context keeps it. -/
theorem AddsGuarded.keeps {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cases : List (Supply × Ctx Sig)} (h : AddsGuarded ctx cases) : KeepsCtx registry ctx cases :=
  fun c hc _ _ _ _ hall d hd => by
    obtain ⟨X, hX, -⟩ := h c hc
    exact hall d (by rw [hX]; exact List.mem_append_right _ hd)

/-- **Every case of a reduction keeps the context**, from a context whose universals are decided
(which the shapes read), from a supply that bounds it, over a carrier without tables of
variants and without groups. -/
theorem checkReductionFrom_keeps (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hctx : GuardedIn ctx) (hnext : next.Bounds ctx)
    (h : checkReductionFrom registry refs next ctx r = some cases) :
    KeepsCtx registry ctx cases := by
  cases r with
  | producer F => exact (producer_guarded registry refs h).keeps
  | producerAt F slot => exact (producerAt_guarded registry refs h).keeps
  | substitute x t =>
      intro c hc dt tv iv π hall
      obtain ⟨c', rfl, hiff⟩ :=
        checkSubstituteReduction_iff registry (dt := dt) (π := π) h tv iv
      rw [List.mem_singleton.mp hc] at hall
      exact hiff.mp hall
  | solveFor l r x t =>
      have h' : checkSolveForReduction registry next ctx l r x t = some cases := h
      rw [solveFor_eq_none registry hg] at h'
      cases h'
  | defVariants x t =>
      have h' : checkDefVariantsReduction registry next ctx x t = some cases := h
      rw [defVariants_eq_none registry hv] at h'
      cases h'
  | sortVariants c =>
      have h' : checkSortVariantsReduction registry next ctx c = some cases := h
      rw [sortVariants_eq_none registry hv] at h'
      cases h'
  | variants l r =>
      have h' : checkVariantsReduction registry next ctx l r = some cases := h
      rw [variants_eq_none registry hv] at h'
      cases h'
  | normalize p q =>
      intro c hc dt tv iv π hall
      obtain ⟨c', rfl, hiff⟩ :=
        checkNormalizeReduction_iff registry (dt := dt) (π := π) h tv iv
      rw [List.mem_singleton.mp hc] at hall
      exact hiff.mp hall
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_guarded registry h).keeps
  | openExistsAction φ => exact (openExistsAction_guarded h).keeps
  | decomposeFormula φ => exact (decomposeFormula_guarded hctx h).keeps
  | rewriteObserved A src dst => exact (rewriteObserved_guarded h).keeps
  | rewriteFact F src dst => exact (rewriteFact_guarded h).keeps
  | decomposeTermEq l r => exact (decomposeTermEq_guarded registry h).keeps
  | openExistsFormula φ => exact (openExistsFormula_guarded hctx h).keeps
  | chainUnique A n chain off => exact (chainUnique_guarded registry h).keeps
  | splitEq a b => exact (splitEq_guarded h).keeps
  | consumerCollide n chain off => exact (consumerCollide_guarded registry h).keeps
  | splitAtoms l r => exact (splitAtoms_guarded registry h).keeps
  | instantiate φ σ ρ => exact (instantiate_guarded registry hctx h).keeps
  | openExistsMsg φ => exact (openExistsMsg_guarded hctx h).keeps
  | kuLog t s => exact (kuLog_guarded registry h).keeps
  | kuFact t j => exact (kuFact_guarded registry hnext h).keeps
  | splitNotBefore i j => exact (splitNotBefore_guarded h).keeps
  | nodeEq s t => exact (nodeEq_guarded h).keeps
  | solvePremise t l => exact (solvePremise_guarded registry h).keeps
  | edgeUnique e₁ e₂ => exact (edgeUnique_guarded h).keeps
  | solveAction s A => exact (solveAction_guarded registry h).keeps
  | irreducibleEq l r p q => exact (irreducibleEq_guarded registry h).keeps
  | chainStep s k t l => exact (chainStep_guarded registry h).keeps

/-- **Every case of a reduction over the traces the criteria keep keeps the context**, with the
conditions of `checkReductionFrom_keeps`, where the source table's leaves have their universals
decided. -/
theorem checkReductionFromR_keeps (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ht : TableGuarded D.table)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : GuardedIn ctx) (hnext : next.Bounds ctx)
    (h : checkReductionFromR registry refs D next ctx r = some cases) :
    KeepsCtx registry ctx cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_guarded registry h).keeps
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_guarded registry hi).keeps
  | kuUnique t i j => exact (kuUnique_guarded registry h).keeps
  | kdUnique t i j => exact (kdUnique_guarded registry h).keeps
  | kdBeforeKu t i j => exact (kdBeforeKu_guarded registry h).keeps
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_guarded registry h).keeps
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_guarded registry ht hi).keeps
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_keeps registry hv hg refs hctx hnext h

/-- **A realization of a context the checker reaches realizes the seed**, under the same
valuations and provider assignment: every case of a reduction keeps its context
(`checkReductionFromR_keeps`), over a carrier without tables of variants and without groups,
where the contexts the checker reaches and the source table's leaves have their universals
decided (`Reached.guardedUniversals`). -/
theorem Reached.holds_seed {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    {table : List (SourceEntry Sig)}
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (hD : GraphTable D table)
    (ht : TableGuarded table)
    (hgu : ∀ ctx, Reached registry refs D ctx₀ ctx → GuardedIn ctx)
    (h : Reached registry refs D ctx₀ ctx) {dt : GDetailedTrace Sig} {tv : Sig.TermValuation}
    {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    (hall : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ c ∈ ctx₀, c.holds registry dt tv iv π := by
  revert hall
  induction h with
  | seed => exact id
  | step hr _ _ _ hb hcs hc ih =>
      rw [hD.checkReductionFromG_eq] at hcs
      intro hall
      exact ih (checkReductionFromR_keeps registry hv hg refs
        (D.withTable table) ht (hgu _ hr) hb hcs _ hc
        dt tv iv π hall)

end Tamalean.Core.Refutation.Search
