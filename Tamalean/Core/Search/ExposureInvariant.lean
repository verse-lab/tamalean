module

public import Tamalean.Core.Search.CaseParts
public import Tamalean.Engine.Proof.Invariants.ExposureCover
import Tamalean.Core.Search.Invariant.Decompositions

/-!
# The exposure analysis keeps the invariant of the completeness statements

The exposure analysis as a graph source (`Exposure.graphSource`) gives, at `KU(?0)` of a name an
honest rule took, one case per step that can log the name's `KU` at the goal and per terminal
site of the rule's entry of the table (`siteGraphCase`): the step at the goal at `#0`
(`goalStepCase`), and the site's step, the witness, at `#1`, before it (`witnessCase`).  Each
case, with the goal `KU(?0)` logged at `#0` behind it, is built of parts (`CasePart`): the two
steps, the equation of the step at the goal where its action is no metavariable, the ordering
`#1 < #0`, and the goal's action.  So its cases keep the invariant
(`graphSource_keepsInvariant`, by `GraphSource.KeepsInvariant.ofParts`), and the completeness
statements' scope admits the source (`GraphScope`), on a registry with:

* the hypotheses of `Reached.invariantOn` on the registry, which the model's part of the scope
  has: its rules pass the shape tests (so the equation of the step at the goal, the rule's action
  under new metavariables, applies no destructor), it has the attacker's rules the exploitations
  add steps of, its side conditions are sort conditions on variables, and its evidence logs every
  `KU` premise of a node before the node;
* a table that is the analysis's (`entryValid`, which a model decides when it states the table):
  each witness is then a rule of the registry, and concludes no attacker knowledge, a `KD`
  included (the cover check allows a terminal site only in an output of such a rule);
* **witnesses that are followed wherever they stand** (`witnessesFollowedB`, decided per model):
  the rule of each terminal site logs an action, or reads no `KD`.  The invariant asks of a step
  without actions that reads or concludes a `KD` an edge or a chain from its slot
  (`Invariant.followed`), and a case adds none from its witness.  No witness of the tests and
  the examples reads a `KD`: protocol rules do not, Tamarin reserving `KD` for the attacker.

In `dh.spthy`, `KU(~x)` where `Alice_send` took `~x`, the case of the site `'g'^~x` of
`Alice_send` is a `coerce` at `#0` with its `KD` premise left open, and `Alice_send` at `#1` with
`~x` at its `Fr` parameter, its `Fr` premise exploited by an `fr` step with the edge into it, and
`#1 < #0`.  `Alice_send` logs no action and has no edge from its slot; it reads no `KD`, so the
invariant asks nothing of it.  The source under the criteria has these cases only; over every
trace, the constructions of `exp`, `mult` and `inv` at the goal come with the equation of `?0`
with their application to new metavariables.
-/

@[expose] public section

namespace Tamalean.Core.Exposure

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search

variable {Sig : GProtocolSignature}

/-- **Every witness of the table is followed wherever it stands**: the rule of each terminal site
logs an action, or reads no `KD`.  With the table's validity, which gives that it concludes no
`KD` (`concludesKD_of_entryValid`), the invariant then asks no edge or chain from its slot
(`FollowedIn`).  Decided per model. -/
def witnessesFollowedB (table : List (ExposureEntry Sig)) : Bool :=
  table.all fun e => e.sites.all fun s =>
    !s.1.rule.actions.isEmpty || !DeconstructionFirst.readsKD s.1.rule

/-- A rule that concludes no attacker knowledge concludes no `KD`. -/
theorem concludesKD_of_noKnowledge {R : GLawfulProtocolRule Sig} (h : noKnowledge R = true) :
    DeconstructionFirst.concludesKD R.rule = false := by
  unfold noKnowledge at h
  unfold DeconstructionFirst.concludesKD
  rw [List.any_eq_false]
  intro F hF
  have := List.all_eq_true.mp h F hF
  cases F <;> simp_all [DeconstructionFirst.kdArg?]

/-- **The witness of a terminal site of a valid entry is a rule of the registry that concludes no
`KD`**: the site is among the outputs of `rules`, and the cover check allows a terminal site only
in an output of a rule that concludes no attacker knowledge. -/
theorem concludesKD_of_entryValid {argw : Sig.FunSym → Bool} {opn : OpenTable Sig}
    {unions : List Sig.FunSym} {rules : List (GLawfulProtocolRule Sig)} {e : ExposureEntry Sig}
    (hv : entryValid argw opn unions rules e = true)
    {s : GLawfulProtocolRule Sig × Sig.GTermPattern × TermMetaId} (hs : s ∈ e.sites) :
    s.1 ∈ rules ∧ DeconstructionFirst.concludesKD s.1.rule = false := by
  simp only [entryValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hcov, heq⟩ := hv
  rw [heq] at hs
  simp only [terminalSites, List.mem_flatMap] at hs
  obtain ⟨R, hR, F, hF, hs⟩ := hs
  cases F with
  | Out q =>
      simp only [List.mem_filterMap] at hs
      obtain ⟨m, hm, hs⟩ := hs
      split at hs
      · rename_i hterm
        cases hs
        refine ⟨hR, concludesKD_of_noKnowledge ?_⟩
        have hrc := List.all_eq_true.mp hcov R hR
        simp only [ruleCheck, List.all_eq_true] at hrc
        have h := hrc (.Out q) hF q (by simp [focusArgs])
        simp only [Bool.and_eq_true, List.all_eq_true] at h
        have h2 := h.2 m hm
        rw [hterm] at h2
        simpa [isOut] using h2
      · cases hs
  | _ => simp at hs

/-- **The cases of the analysis**: where it gives cases, they are, for an entry of the table and
the steps some test keeps at the goal, the case of each such step and each terminal site of the
entry. -/
theorem graphSource_cases {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {collapse : Sig.FunSym → Bool} {table : List (ExposureEntry Sig)} {u : EntryUse Sig}
    {ctx : Ctx Sig} {cs : List (Ctx Sig)}
    (h : (graphSource registry collapse table).cases u ctx = some cs) :
    ∃ e ∈ table, ∃ keep, ∀ leaf ∈ cs, ∃ st ∈ goalSteps registry keep, ∃ site ∈ e.sites,
      leaf = siteGraphCase registry st site := by
  simp only [graphSource, graphCases] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i Rs _
  split at h
  · cases h
  rename_i e he
  cases h
  refine ⟨e, List.mem_of_find?_eq_some he, nameStep collapse Rs, fun leaf hl => ?_⟩
  obtain ⟨st, hst, hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨site, hsite, rfl⟩ := List.mem_map.mp hl
  exact ⟨st, hst, site, hsite, rfl⟩

/-- **The exposure analysis keeps the invariant of the completeness statements**
(`GraphSource.KeepsInvariant`), whatever its collapsing symbols, where its table is the
analysis's (`entryValid`) and its witnesses are followed wherever they stand
(`witnessesFollowedB`), on a registry with the hypotheses of `Reached.invariantOn`: each case,
with the goal behind it, is the step at the goal, its equation, the witness before it, and the
goal's action (`CasePart`), which fit (`goalStepParts_fit`, `witnessParts_fit`), and its first
constraint is the node of the step at the goal, at the goal's slot. -/
theorem graphSource_keepsInvariant (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (hrules : RulesPass ShapeTest.scope registry) (ha : registry.attackerRulesB = true)
    (hsv : registry.sidesOnVariablesB = true) (hku : E.kuLogged = true)
    (collapse : Sig.FunSym → Bool) {argw : Sig.FunSym → Bool} {opn : OpenTable Sig}
    {unions : List Sig.FunSym} {table : List (ExposureEntry Sig)}
    (hvalid : table.all (entryValid argw opn unions registry.rules) = true)
    (hfollow : witnessesFollowedB table = true) :
    (graphSource registry collapse table).KeepsInvariant registry := by
  refine .ofParts hrules ha hsv hku rfl rfl (fun u ctx cs hcs leaf hl => ?_)
    (fun u ctx cs hcs leaf hl A s hA => ?_)
  · obtain ⟨e, he, keep, h⟩ := graphSource_cases hcs
    obtain ⟨st, hst, site, hsite, rfl⟩ := h leaf hl
    obtain ⟨hR, hkd⟩ := concludesKD_of_entryValid (List.all_eq_true.mp hvalid e he) hsite
    have hrd := List.all_eq_true.mp (List.all_eq_true.mp hfollow e he) site hsite
    let pinned := decide (GTermCondition.isFresh (.metaVar site.2.2) ∈ site.1.rule.sideConditions)
    let ps : List (CasePart Sig) :=
      goalStepParts (.metaVar ⟨0⟩) st.2 st.1 (1 + Node.paramCeil site.1)
          (2 + 2 * site.1.rule.premises.length) ++
        witnessParts site.1 (siteWitnessSubst pinned site.2.2) ⟨1⟩ 2 ++
        [.observed (.KU (.metaVar ⟨0⟩)) ⟨0⟩]
    refine ⟨ps, ?_, fun x hx => ?_⟩
    · simp only [ps, CasePart.ctx_append, ← goalStepCase_eq, ← witnessCase_eq]
      simp [siteGraphCase, graphSource, kuGoal, pinned, CasePart.ctx, CasePart.denote]
    · simp only [ps, List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | rfl
      · exact goalStepParts_fit hrules hst rfl _ _ _ x hx
      · refine witnessParts_fit hR (fun x => by unfold siteWitnessSubst; split <;> rfl)
          (fun hnil hk => ?_) 2 x hx
        have hnil : site.1.rule.actions = [] := hnil
        rw [hnil] at hrd
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.not_eq_eq_eq_not,
          Bool.not_true] at hrd
        have hk : (DeconstructionFirst.readsKD site.1.rule ||
            DeconstructionFirst.concludesKD site.1.rule) = true := hk
        rw [hrd, hkd] at hk
        cases hk
      · rfl
  · obtain ⟨e, he, keep, h⟩ := graphSource_cases hcs
    obtain ⟨st, hst, site, hsite, rfl⟩ := h leaf hl
    simp only [GraphSource.goalAction?, graphSource, kuGoal, Constraint.observed,
      Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨-, rfl⟩ := hA
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _
      (subset_withExploit registry _ _ List.mem_cons_self))⟩

end Tamalean.Core.Exposure
