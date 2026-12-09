module

public import Tamalean.Core.Search.SaturationBinds
public import Tamalean.Core.Proof.Sources.GraphSourceNames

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
(`GraphCasesFrom.of_namesOutsideNormal`), and every recorded split holds at every leaf the search
reaches (`SearchReachable.splitsHeld_of_sources`).  The property is decided
(`GraphSource.namesOutsideNormalB`), and checked by the kernel for WireGuard's and `dh.spthy`'s
data in `Test/Search/SplitRecordsSources.lean`.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- A constraint other than a normal-form condition `irreducible`. -/
@[expose] def _root_.Tamalean.Core.Refutation.Checker.Constraint.notIrreducible :
    Constraint Sig → Bool
  | .irreducible _ => false
  | _ => true

theorem _root_.Tamalean.Core.Refutation.Checker.Constraint.ne_irreducible_of_notIrreducible
    {c : Constraint Sig} (h : c.notIrreducible = true) : ∀ q, c ≠ .irreducible q := by
  intro q hq
  subst hq
  cases h

/-- **The goal has each of its metavariables free outside its normal-form conditions**, as a
test (`GraphSource.NamesOutsideNormal`). -/
@[expose] def _root_.Tamalean.Core.Refutation.Checker.GraphSource.namesOutsideNormalB
    (g : GraphSource Sig) : Bool :=
  (goalMetas g.goal).all fun m => g.goal.any fun c => decide (m ∈ c.freeMetas) && c.notIrreducible

theorem _root_.Tamalean.Core.Refutation.Checker.GraphSource.namesOutsideNormal_of_B
    {g : GraphSource Sig} (h : g.namesOutsideNormalB = true) : g.NamesOutsideNormal := by
  intro m hm
  obtain ⟨c, hc, hmc⟩ := List.any_eq_true.mp (List.all_eq_true.mp h m hm)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmc
  exact ⟨c, hc, hmc.1, Constraint.ne_irreducible_of_notIrreducible hmc.2⟩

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

/-- **Every recorded split holds at every leaf the search reaches**, over a carrier whose normal
forms invent no name and that has the shape law, where every leaf the search reaches passes the
scope's tests and binds the binders of its universals at argument-wise positions, and every graph
source of the data has its goal's metavariables free outside its normal-form conditions, as a
test (`GraphCasesFrom.of_namesOutsideNormal`, `SearchReachable.splitsHeld_of_argwise`). -/
theorem SearchReachable.splitsHeld_of_sources {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} (ht : TableLaws registry)
    (hs : SearchNamesUnprimed registry D ctx₀)
    (hD : D.graphSources.all GraphSource.namesOutsideNormalB = true)
    (hK : registry.theory.NamesKept) (hlaw : registry.theory.ShapeLaw)
    (hscope : ∀ {l : OpenLeaf Sig}, SearchReachable registry D ctx₀ l →
      Passes ShapeTest.scope l.ctx)
    (hargw : ∀ {l : OpenLeaf Sig}, SearchReachable registry D ctx₀ l →
      GuardsArgwiseIn registry.theory l.ctx)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l) :
    SplitsHeld registry.theory l.ctx l.memo.variantSplit :=
  hl.splitsHeld_of_argwise ht hs
    (GraphCasesFrom.of_namesOutsideNormal fun g hg =>
      GraphSource.namesOutsideNormal_of_B (List.all_eq_true.mp hD g hg))
    hK hlaw hscope hargw

end Tamalean.Core.Refutation.Search
