module

public import Tamalean.Metatheory.Search.CaseParts
public import Tamalean.Engine.Proof.Invariants.ExposureCover
import Tamalean.Metatheory.Search.Invariant.Decompositions
import Tamalean.Metatheory.Proof.Invariants.ExposureGraphSound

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
* a table that is the analysis's (`TableValid`, which a model checks when it states the table):
  each witness is then a rule of the registry, and concludes no attacker knowledge, a `KD`
  included (the cover check allows a terminal site only in an output of such a rule);
* **witnesses that are followed wherever they stand** (`witnessesFollowedB`, decided per model):
  the rule of each terminal site logs an action, or reads no `KD`.  The invariant asks of a step
  without actions that reads or concludes a `KD` an edge or a chain from its slot
  (`Invariant.followed`), and a case adds none from its witness.  No witness of the tests and
  the examples reads a `KD`: protocol rules do not, Tamarin reserving `KD` for the attacker.

In LAK06, at `KU(~r0)` where `initiatereader` took `~r0`, the case of the site `~r0` of
`initiatereader`'s output is a `coerce` at `#0` with its `KD` premise left open, and
`initiatereader` at `#1` with `~r0` at its `Fr` parameter, its `Fr` premise exploited by an `fr`
step with the edge into it, and `#1 < #0`.  `initiatereader` logs an action, so it is followed
wherever it stands.  With `⊕` among the collapsing symbols, the construction of `⊕` at the goal
comes too, with the equation of `?0` with its application to new metavariables.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Exposure
open Tamalean.Engine Tamalean.Engine.Exposure

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Every witness of the table is followed wherever it stands**: the rule of each terminal site
logs an action, or reads no `KD`.  With the table's validity, which gives that it concludes no
`KD` (`concludesKD_of_entryValidAt`), the invariant then asks no edge or chain from its slot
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

/-- **The sites of a valid entry of names are metavariable sites of outputs**: a name has no
application sites. -/
theorem mvar_of_entryValidAt_name {argw : Sig.FunSym → Bool} {opn : OpenTable Sig}
    {unions : List Sig.FunSym} {rules : List (GLawfulProtocolRule Sig)}
    {P : List (Sig.FactSym × Nat)} {e : ExposureEntry Sig} {Rs : GLawfulProtocolRule Sig}
    (hv : entryValidAt argw opn unions rules P e = true) (htgt : e.target = .name Rs)
    {s : GLawfulProtocolRule Sig × Site Sig} (hs : s ∈ e.sites) : ∃ m, s.2 = .mvar m := by
  simp only [entryValidAt, Bool.and_eq_true, decide_eq_true_eq] at hv
  rw [hv.2, htgt] at hs
  simp only [terminalSites, List.mem_flatMap] at hs
  obtain ⟨R, -, F, -, hs⟩ := hs
  cases F with
  | Out q =>
      simp only [appSites, Target.head?, List.map_nil, List.append_nil, List.mem_filterMap] at hs
      obtain ⟨m, -, hs⟩ := hs
      split at hs
      · cases hs
        exact ⟨m, rfl⟩
      · cases hs
  | KU q => simp [appSites, Target.head?] at hs
  | _ => simp at hs

/-- **The witness of a site of a valid entry of names is a rule of the registry that concludes no
`KD`**: the site is among the outputs of `rules`, and the cover check allows a terminal site only
in an output of a rule that concludes no attacker knowledge. -/
theorem concludesKD_of_entryValidAt {argw : Sig.FunSym → Bool} {opn : OpenTable Sig}
    {unions : List Sig.FunSym} {rules : List (GLawfulProtocolRule Sig)}
    {P : List (Sig.FactSym × Nat)} {e : ExposureEntry Sig}
    (hv : entryValidAt argw opn unions rules P e = true)
    {s : GLawfulProtocolRule Sig × Site Sig} (hs : s ∈ e.sites) (hku : s.2.isKU = false) :
    s.1 ∈ rules ∧ DeconstructionFirst.concludesKD s.1.rule = false := by
  simp only [entryValidAt, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hcov, heq⟩ := hv
  have hs' := hs
  rw [heq] at hs'
  refine ⟨?_, concludesKD_of_noKnowledge (noKnowledge_of_site hcov hs' hku)⟩
  simp only [terminalSites, List.mem_flatMap] at hs'
  obtain ⟨R, hR, F, -, hs'⟩ := hs'
  cases F with
  | Out q =>
      rcases List.mem_append.mp hs' with h | h
      · obtain ⟨m, -, h⟩ := List.mem_filterMap.mp h
        split at h
        · cases h; exact hR
        · cases h
      · obtain ⟨q', -, rfl⟩ := List.mem_map.mp h; exact hR
  | KU q => obtain ⟨q', -, rfl⟩ := List.mem_map.mp hs'; exact hR
  | _ => simp at hs'

/-- **The cases of the analysis**: where it gives cases, they are, for an entry of the table of the
names some rule `Rs` consumes and the steps some test keeps at the goal, the case of each such
step and each site of the entry. -/
theorem graphSource_cases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {collapse : Sig.FunSym → Bool} {argw : Sig.FunSym → Bool} {opn : OpenTable Sig}
    {unions : List Sig.FunSym} {table : List (ExposureEntry Sig)}
    (hvalid : TableValid argw opn unions registry.rules table) {u : EntryUse Sig}
    {ctx : Ctx Sig} {cs : List (Ctx Sig)}
    (h : (graphSource registry collapse table).cases u ctx = some cs) :
    ∃ e ∈ table, ∃ Rs, e.target = .name Rs ∧ ∃ keep, ∀ leaf ∈ cs, ∃ st ∈ goalSteps registry keep,
      ∃ site ∈ e.sites, leaf = siteGraphCase registry (.name Rs) st site := by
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
  have hemem := List.mem_of_find?_eq_some he
  have htgt : e.target = .name Rs := by
    have hfind := List.find?_some he
    cases h : e.target with
    | name R =>
        rw [h] at hfind
        simp only [Target.isName, Bool.and_eq_true, decide_eq_true_eq] at hfind
        rw [hfind.2]
    | head _ => rw [h] at hfind; simp [Target.isName] at hfind
  obtain ⟨P, hP⟩ := hvalid e hemem
  have hmv := fun s hs => mvar_of_entryValidAt_name hP htgt (s := s) hs
  have hku : ∀ s ∈ e.sites, s.2.isKU = false := fun s hs => by
    obtain ⟨m, hm⟩ := hmv s hs
    rw [hm]
    rfl
  refine ⟨e, hemem, Rs, htgt, targetStep collapse e.target, fun leaf hl => ?_⟩
  simp only [entryCases, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hl
  rcases hl with ⟨st, hst, hl⟩ | ⟨site, ⟨hsite, hk⟩, -⟩
  · have hcon : e.constructs st.1 = false := by
      simp only [ExposureEntry.constructs, List.any_eq_false, Bool.and_eq_true, not_and]
      intro s hs h
      rw [hku s hs] at h
      cases h
    simp only [hcon, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_filter] at hl
    obtain ⟨site, ⟨hsite, -⟩, rfl⟩ := hl
    exact ⟨st, hst, site, hsite, by rw [htgt]⟩
  · rw [hku site hsite] at hk
    cases hk

/-- **The exposure analysis keeps the invariant of the completeness statements**
(`GraphSource.KeepsInvariant`), whatever its collapsing symbols, where its table is the
analysis's (`TableValid`) and its witnesses are followed wherever they stand
(`witnessesFollowedB`), on a registry with the hypotheses of `Reached.invariantOn`: each case,
with the goal behind it, is the step at the goal, its equation, the witness before it, and the
goal's action (`CasePart`), which fit (`goalStepParts_fit`, `witnessParts_fit`), and its first
constraint is the node of the step at the goal, at the goal's slot. -/
theorem graphSource_keepsInvariant (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    (hrules : RulesPass ShapeTest.scope registry) (ha : registry.attackerRulesB = true)
    (hsv : registry.sidesOnVariablesB = true) (hku : E.kuLogged = true)
    (collapse : Sig.FunSym → Bool) {argw : Sig.FunSym → Bool} {opn : OpenTable Sig}
    {unions : List Sig.FunSym} {table : List (ExposureEntry Sig)}
    (hvalid : TableValid argw opn unions registry.rules table)
    (hfollow : witnessesFollowedB table = true) :
    (graphSource registry collapse table).KeepsInvariant registry := by
  refine .ofParts hrules ha hsv hku rfl rfl (fun u ctx cs hcs leaf hl => ?_)
    (fun u ctx cs hcs leaf hl A s hA => ?_)
  · obtain ⟨e, he, Rs, htgt, keep, h⟩ := graphSource_cases hvalid hcs
    obtain ⟨st, hst, site, hsite, rfl⟩ := h leaf hl
    obtain ⟨_, hP⟩ := hvalid e he
    obtain ⟨m, hm⟩ := mvar_of_entryValidAt_name hP htgt hsite
    obtain ⟨hR, hkd⟩ := concludesKD_of_entryValidAt hP hsite (by rw [hm]; rfl)
    have hrd := List.all_eq_true.mp (List.all_eq_true.mp hfollow e he) site hsite
    let ps : List (CasePart Sig) :=
      goalStepParts (.metaVar ⟨0⟩) st.2 st.1 (1 + Node.paramCeil site.1)
          (2 + 2 * site.1.rule.premises.length) ++
        witnessParts site.1 (witnessSubst (.name Rs) (site.2.pin site.1)) ⟨1⟩ 2 ++
        [.observed (.KU (.metaVar ⟨0⟩)) ⟨0⟩]
    refine ⟨ps, ?_, fun x hx => ?_⟩
    · simp only [ps, CasePart.ctx_append, ← goalStepCase_eq, ← witnessCase_eq]
      simp [siteGraphCase, siteWitness, hm, Site.equations, Target.goalTerm, Target.arity,
        graphSource, kuGoal, CasePart.ctx, CasePart.denote]
    · simp only [ps, List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | rfl
      · exact goalStepParts_fit hrules hst rfl _ _ _ x hx
      · refine witnessParts_fit hR (fun x => by unfold witnessSubst; split <;> rfl)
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
  · obtain ⟨e, he, Rs, htgt, keep, h⟩ := graphSource_cases hvalid hcs
    obtain ⟨st, hst, site, hsite, rfl⟩ := h leaf hl
    simp only [GraphSource.goalAction?, graphSource, kuGoal, Constraint.observed,
      Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨-, rfl⟩ := hA
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _
      (subset_withExploit registry _ _ List.mem_cons_self))⟩

end Tamalean.Metatheory.Exposure
