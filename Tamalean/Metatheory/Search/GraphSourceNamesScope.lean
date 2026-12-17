module

public import Tamalean.Metatheory.Search.Completeness
public import Tamalean.Metatheory.Proof.Sources.GraphSourceNames

/-!
# The graph sources of the scope have their goals' metavariables outside normal-form conditions

Under the graph sources the completeness statements admit (`GraphScope`, with the source table's
`TableScope`), every graph source has every metavariable of its goal free outside the goal's
normal-form conditions (`GraphSource.NamesOutsideNormal`), where each premise source's rule numbers
its parameters from `0` without a gap (`GLawfulProtocolRule.paramsGapFreeB`), as the Tamarin
frontend numbers them (`GraphScope.namesOutsideNormal`):

* an entry of the source table starts from formulas, sort conditions and normal-form conditions
  (`SourceEntry.inScopeB`), so its goal has no node;
* an action source the scope admits has such a goal too (`GraphSource.RecordsGoalStep`);
* a premise source's goal is the node of a rule with a metavariable for each parameter
  (`GraphSource.PremiseKeepsInvariant`), whose every position is a parameter where the rule's
  parameters have no gap.

So a case of any of them at a use the check accepts names below the supply only metavariables
the using context has free (`GraphSource.caseAt_freeMetas_of_goalAt`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **An entry of a source table of the scope has a goal of formulas, sort conditions and
normal-form conditions**: its start, the seeds in front of the goal, has no other constraint
(`SourceEntry.inScopeB`). -/
theorem _root_.Tamalean.Engine.Refutation.Checker.SourceEntry.goal_formulasSortsAndNormalB
    {e : SourceEntry Sig} (h : e.inScopeB = true) : e.goal.formulasSortsAndNormalB = true := by
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at h
  have hs : e.start.formulasSortsAndNormalB = true := h.1.1.1.1.1.1.1.1.2
  simp only [SourceEntry.start, Ctx.formulasSortsAndNormalB, List.all_append,
    Bool.and_eq_true] at hs
  exact hs.2

/-- **The graph sources of the scope have their goals' metavariables free outside normal-form
conditions** (`GraphSource.NamesOutsideNormal`), where each premise source's rule numbers its
parameters without a gap: an entry of the table and an action source the scope admits have goals
without a node (`GraphSource.namesOutsideNormal_of_formulasSortsAndNormal`), and a premise source
the scope admits has the premise goal of its rule (`GraphSource.namesOutsideNormal_premiseGoal`). -/
theorem GraphScope.namesOutsideNormal {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D D' : CriteriaData Sig}
    {table : List (SourceEntry Sig)} (hT : TableScope registry D' table)
    (hG : GraphScope registry D table)
    (hp : ∀ g ∈ D.graphSources, ∀ s lr, g.goal = [.node s (Node.ofSubst lr .metaVar)] →
      lr.paramsGapFreeB = true) :
    ∀ g ∈ D.graphSources, g.NamesOutsideNormal := by
  intro g hg
  rcases hG.sources g hg with ⟨e, he, rfl⟩ | hin
  · exact GraphSource.namesOutsideNormal_of_formulasSortsAndNormal
      (SourceEntry.goal_formulasSortsAndNormalB (hT.entries e he))
  · rcases hin with hk | hpk
    · exact GraphSource.namesOutsideNormal_of_formulasSortsAndNormal hk.toRecordsGoalStep.goal
    · obtain ⟨s, lr, hgoal⟩ := hpk.goal
      exact GraphSource.namesOutsideNormal_premiseGoal hgoal (hp g hg s lr hgoal)

end Tamalean.Metatheory.Refutation.Search
