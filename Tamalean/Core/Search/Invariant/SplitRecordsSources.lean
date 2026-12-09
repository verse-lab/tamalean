module

public import Tamalean.Core.Search.SaturationBinds
public import Tamalean.Core.Proof.Sources.GraphSourceNames
public import Tamalean.Core.Search.GraphSourceNamesScope
import Tamalean.Core.Search.PremiseSources

/-!
# The graph sources bring in no name a recorded split could meet

The fresh-name proof (`SearchReachable.splitsHeld_of_argwise`) asks of the data's graph sources
that a case brings in no metavariable below the supply that the using context lacks
(`GraphCasesFrom`).  The checker renames a graph source's case apart from the using context: a
metavariable of the case that is not the goal's moves above the supply (`GraphSource.renameAt`),
as Tamarin renames a precomputed source's case apart before it unifies the source's goal with the
system's goal.  Where the goal has every metavariable free outside its normal-form conditions
(`GraphSource.NamesOutsideNormal`), a case at a use the check accepts names below the supply only
the using context's free metavariables (`GraphSource.caseAt_freeMetas_of_goalAt`).  So the data
whose graph sources all have that property have `GraphCasesFrom`
(`GraphCasesFrom.of_namesOutsideNormal`).  The graph sources of the scope have it where the rules
of the premise sources number their parameters without a gap (`GraphScope.namesOutsideNormal`),
which the registry's rules do wherever the frontend reads the model: it decides that for every
model and emits the fact (`registry_paramsGapFree`, `premiseGoals_paramsGapFree`).  So every
recorded split holds at every leaf the search reaches (`SearchReachable.splitsHeld_of_sources`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **A source's cases at a use the check accepts bring in no name below the supply that the
context lacks**, where its goal has every metavariable free outside its normal-form conditions
(`GraphSource.caseAt_freeMetas_of_goalAt`); each case's supply is at least the context's. -/
theorem casesFrom_of_casesAt? {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {g : GraphSource Sig} (hg : g.NamesOutsideNormal) {next : Supply} {ctx : Ctx Sig}
    {u : EntryUse Sig} {cases : List (Supply × Ctx Sig)}
    (h : g.casesAt? registry next ctx u = some cases) : CasesFrom next ctx cases := by
  unfold GraphSource.casesAt? at h
  split at h
  · split at h
    · rename_i happ
      cases h
      have hgoal : g.goalAt registry ctx u = true := by
        simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
        exact happ.1.1
      intro c hc
      obtain ⟨leaf, -, rfl⟩ := List.mem_map.mp hc
      exact ⟨Nat.le_max_left _ _,
        fun d hd m hm hlt => GraphSource.caseAt_freeMetas_of_goalAt hgoal hg d hd m hm hlt⟩
    · cases h
  · cases h

/-- **Data whose graph sources each have their goal's metavariables free outside its normal-form
conditions bring in, through them, no name below the supply that the using context lacks**: a
source's cases at an action or at a premise are its cases at a use the check accepts
(`casesFrom_of_casesAt?`). -/
theorem GraphCasesFrom.of_namesOutsideNormal {registry : GRuleRegistry Sig}
    [RegistryEvidence registry] {D : CriteriaData Sig}
    (hD : ∀ g ∈ D.graphSources, g.NamesOutsideNormal) : GraphCasesFrom registry D := by
  refine ⟨fun next ctx s A cases h => ?_, fun next ctx t l cases h => ?_⟩
  · unfold graphActionCases? at h
    split at h
    · cases h
    · split at h
      · obtain ⟨g, hg, hgc⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hgc
        exact casesFrom_of_casesAt? (hD g hg) hu
      · cases h
  · unfold graphPremiseCases? at h
    split at h
    · cases h
    · split at h
      · obtain ⟨g, hg, hgc⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hgc
        exact casesFrom_of_casesAt? (hD g hg) hu
      · cases h

/-- **The rules of the premise sources of a model's tables number their parameters without a
gap**, where the registry's rules do (`GLawfulProtocolRule.paramsGapFreeB`, which the frontend
decides for every model it reads, `registry_paramsGapFree`): an entry of a source table of the
scope has a goal without a node (`SourceEntry.goal_formulasSortsAndNormalB`), and an entry of a
table of premise goals of the scope has the premise goal of one of the registry's rules
(`SourceEntry.premiseScopeB_spec`). -/
theorem premiseGoals_paramsGapFree {registry : GRuleRegistry Sig} {D D' D'' : CriteriaData Sig}
    {table premises : List (SourceEntry Sig)}
    (h : D.graphSources =
      SourceEntry.graphSources table ++ SourceEntry.graphSourcesWithPremises premises)
    (hT : TableScope registry D'' table) (hp : PremiseTableScope registry D' premises)
    (hr : registry.rules.all GLawfulProtocolRule.paramsGapFreeB = true) :
    ∀ g ∈ D.graphSources, ∀ s lr, g.goal = [.node s (Node.ofSubst lr .metaVar)] →
      lr.paramsGapFreeB = true := by
  intro g hg s lr hgoal
  rw [h] at hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    have hf := SourceEntry.goal_formulasSortsAndNormalB (hT.entries e he)
    have hn := List.all_eq_true.mp hf (.node s (Node.ofSubst lr .metaVar))
      (by rw [show e.goal = (e.toGraphSource).goal from rfl, hgoal]; exact List.mem_singleton_self _)
    simp [Constraint.isFormulaSortOrNormal] at hn
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    obtain ⟨-, -, -, -, -, -, s', lr', hgoal', hlr', -, -⟩ :=
      SourceEntry.premiseScopeB_spec (hp.entries e he)
    have he' : e.goal = [.node s (Node.ofSubst lr .metaVar)] := hgoal
    rw [hgoal', List.cons.injEq, Constraint.node.injEq] at he'
    have hlr : lr' = lr := congrArg Node.rule he'.1.2
    exact hlr ▸ List.all_eq_true.mp hr lr' hlr'

/-- **Every recorded split holds at every leaf the search reaches**, over a carrier whose normal
forms invent no name and that has the shape law, where every leaf the search reaches passes the
scope's tests and binds the binders of its universals at argument-wise positions, and the data's
graph sources are in the scope with a table (`TableScope`, `GraphScope`, which
`ModelScope.graphSources` gives) whose premise sources' rules number their parameters without a
gap (`premiseGoals_paramsGapFree`): every graph source then has its goal's metavariables free
outside its normal-form conditions (`GraphScope.namesOutsideNormal`), so its cases bring in no
name a recorded split could meet (`GraphCasesFrom.of_namesOutsideNormal`). -/
theorem SearchReachable.splitsHeld_of_sources {registry : GRuleRegistry Sig}
    {D D' : CriteriaData Sig} {table : List (SourceEntry Sig)} {ctx₀ : Ctx Sig}
    (ht : TableLaws registry) (hs : SearchNamesUnprimed registry D ctx₀)
    (hT : TableScope registry D' table) (hG : GraphScope registry D table)
    (hp : ∀ g ∈ D.graphSources, ∀ s lr, g.goal = [.node s (Node.ofSubst lr .metaVar)] →
      lr.paramsGapFreeB = true)
    (hK : registry.theory.NamesKept) (hlaw : registry.theory.ShapeLaw)
    (hscope : ∀ {l : OpenLeaf Sig}, SearchReachable registry D ctx₀ l →
      Passes ShapeTest.scope l.ctx)
    (hargw : ∀ {l : OpenLeaf Sig}, SearchReachable registry D ctx₀ l →
      GuardsArgwiseIn registry.theory l.ctx)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l) :
    SplitsHeld registry.theory l.ctx l.memo.variantSplit :=
  hl.splitsHeld_of_argwise ht hs
    (GraphCasesFrom.of_namesOutsideNormal (GraphScope.namesOutsideNormal hT hG hp))
    hK hlaw hscope hargw

end Tamalean.Core.Refutation.Search
