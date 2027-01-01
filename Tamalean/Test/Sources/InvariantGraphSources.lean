module

public import Tamalean.Metatheory
public import Tamalean.Examples.Xor.ExposureLaw
public import Tamalean.Examples.DH.Model
public import Tamalean.Test.Sources.MultisetSources
meta import Tamalean.Metatheory
meta import Tamalean.Examples.Xor.ExposureLaw
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Test.Sources.MultisetSources
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The sources an invariant proves, as graph sources

* **The exposure analysis** on LAK06's table (`Examples/Xor`), with `⊕` and the projections as
  collapsing symbols: at the reader's challenge `~r0`, logged as `KU` at a slot without a node in
  a context with the step of `initiatereader` that drew it, the graph source gives two cases: the
  step at the `KU`'s slot a `coerce` or a construction of `⊕` (whose application can be `~r0`),
  each with the witness, a step of `initiatereader` before it with the name at the site the rule
  pins fresh.  A term the context pins as no honest name, and a slot with a node, get none.
  Over every trace the frontend registers the analysis as LAK06's graph source, with the open
  table of the xor theory; for its criteria the frontend registers its source table
  (`LAK06.registry_sourceTable`), whose entry of `KU` of a fresh name receives the outputs and
  unfolds the chains.
* **A step without actions**: a step of `dh.spthy`'s `Alice_send`, which logs no action and
  neither reads nor concludes a `KD`, is followed in every context (`Invariant.followed`).
* **The exposure analysis keeps the invariant of the completeness statements**
  (`Exposure.graphSource_keepsInvariant`), on LAK06's table, with collapsing symbols and without,
  and on a model over multiset union that the frontend reads (`multiset_secrecy.spthy`): each
  case, with the goal behind it, is built of parts that fit (`CasePart`), on registries whose
  rules pass the shape tests, whose tables are the analysis's, and whose witnesses log an action
  or read no `KD` (`Exposure.witnessesFollowedB`).  On the multiset model the scope admits it as
  a graph source, with its certificate.
* **LAK06's sources for its criteria are its table's entries**, which the scope admits with the
  table (`GraphScope.ofTable`, `SourcesCertified.ofTable`).
* The certificates' axioms, and those of the sources keeping the invariant.
-/

public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Spec

namespace Tamalean.Test.Sources.InvariantGraphSources

/-! ## The exposure analysis on LAK06 -/

section Xor

open Tamalean.Examples.Xor Tamalean.Examples.Xor.LAK06

abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- A step of `initiatereader` at `#0`, which draws `~r0` (`?1`), and `KU(?1)` logged at `#1`,
before it. -/
private def ctx : Ctx S :=
  [.node ⟨0⟩ (Node.ofSubst initiatereader fun x => .metaVar x),
   Constraint.observed (.KU (mv 1)) ⟨1⟩]

/-- The exposure analysis as a graph source on LAK06's table, with the symbols at which the
carrier is not argument-wise (`⊕` and the projections) as collapsing symbols. -/
private abbrev exposure : GraphSource S :=
  Exposure.graphSource registry (fun f => !registry.theory.argwise f) ExposureLaw.table

/-- The cases it gives at `KU(?1)` logged at `#1`. -/
private def cases? : Option (List (Supply × Ctx S)) :=
  graphActionCases? registry [exposure] (Supply.ofCtx ctx) ctx ⟨1⟩ (.KU (mv 1))

/-- The rules of the nodes of a case, in order. -/
private def nodeRules (c : Ctx S) : List String :=
  c.filterMap fun d => match d with
    | .node _ n => some n.rule.rule.name
    | _ => none

-- Two cases: a `coerce` at the `KU`'s slot, or a construction of `⊕`, each with the witness, the
-- step of `initiatereader` that output the name, and the `fr` its `Fr` premise is exploited to.
#guard (cases?.map fun cs => cs.map fun c => nodeRules (c.2.take (c.2.length - ctx.length))) ==
  some [["coerce", "initiatereader", "fr"], ["ku_xor", "initiatereader", "fr"]]

-- The step at the `KU`'s slot is at `#1`, the other steps at new slots above the context's.
#guard (cases?.map fun cs => cs.map fun c =>
    (c.2.take (c.2.length - ctx.length)).filterMap fun d => match d with
      | .node s _ => some s.val
      | _ => none) ==
  some [[1, 2, 5], [1, 2, 5]]

-- The `coerce`'s instance is the name.
#guard (cases?.bind fun cs => cs.head?.map fun c => (c.2.filterMap fun d => match d with
    | .node _ n => if n.rule.rule.name == "coerce" then some n.inst else none
    | _ => none)) == some [[mv 1]]

-- A term the context does not pin as an honest name gets no case: the source declines.
#guard (graphActionCases? registry [exposure] (Supply.ofCtx ctx) ctx ⟨1⟩
  (.KU (mv 0))).isNone

-- At a slot with a node the graph sources read nothing.
#guard (graphActionCases? registry [exposure] (Supply.ofCtx ctx) ctx ⟨0⟩
  (.KU (mv 1))).isNone

/-- Over every trace the frontend registers the exposure analysis as the model's graph sources,
with the open table of the xor theory and the projections, which `certify_all_traces` reads: the
source of fresh names (`Exposure.theoryGraphSource`) and the sources of the protocol symbols at
which the carrier is argument-wise (`Exposure.theoryHeadSources`)… -/
example : DefaultGraphSources.sources (registry := registry) =
    registry_exposureGraphSource :: registry_headSources := rfl

/-- …here `h` alone: its construction, and the outputs of `tag1` and `acceptreader`, which send a
hash. -/
example : registry_headTable.map (fun e => (e.target.head?, e.sites.map (·.1.rule.name))) =
    [(some Fun.h, ["ku_h", "tag1", "acceptreader"])] := by
  decide

/-- Its table is the analysis this file's source reads. -/
example : registry_exposureTable = ExposureLaw.table := rfl

/-- With it `certify_all_traces` proves, over every trace, that a key is created once. -/
example : model.Holds
    (tamarinFormula All k #i #j. Create(k) @ #i & Create(k) @ #j ==> #i = #j) := by
  certify_all_traces

/-- The same context with the name sorted fresh, as the `fr` node of the step that takes it brings
(`withExploit`): the table entry of a fresh name asks it. -/
private def ctxFresh : Ctx S := ctx ++ [.termCondition (.isFresh (mv 1))]

/-- The cases for the criteria's traces at the same goal: the table entry's. -/
private def casesUnder? : Option (List (Supply × Ctx S)) :=
  graphActionCases? registry (SourceEntry.graphSources registry_sourceTable)
    (Supply.ofCtx ctxFresh) ctxFresh ⟨1⟩ (.KU (mv 1))

-- For the criteria's traces, the table entry's cases at the same goal, each with the steps it
-- adds: the receipt of an output of `initiatereader` or of `tag1`, with the chain from it, and the
-- attacker's generation of the name.
/--
info: (some [[setup, fr, initiatereader, fr, irecv, coerce], [kd_fst, setup, fr, tag1, fr, isend, irecv, coerce], [gen_fresh, fr]])
-/
#guard_msgs in
#eval IO.println (casesUnder?.map fun cs => cs.map fun c =>
    nodeRules (c.2.take (c.2.length - ctxFresh.length)))

/-- For its criteria the frontend registers the model's source table
(`LAK06.registry_sourceTable`: the entries of `KU(h(?0))` and of `KU` of a fresh name) and, the
model being outside the completeness scope by its carrier, the table of its premise goals
(`LAK06.registry_premiseTable`), with their certificate over the traces the criteria keep. -/
example : DefaultGraphSourcesUnderCriteria.sources (registry := registry) =
    SourceEntry.graphSources registry_sourceTable ++
      SourceEntry.graphSourcesWithPremises registry_premiseTable := by
  rw [← SourceEntry.graphSourcesD_map_eq registry_sourceTable_data_eq,
    ← SourceEntry.graphSourcesD_true_eq registry_premiseTable_data_eq]
  rfl

example : CertifiedGraphSourcesOn registry
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant
    (SourceEntry.graphSources registry_sourceTable ++
      SourceEntry.graphSourcesWithPremises registry_premiseTable) := by
  rw [← SourceEntry.graphSourcesD_map_eq registry_sourceTable_data_eq,
    ← SourceEntry.graphSourcesD_true_eq registry_premiseTable_data_eq]
  exact inferInstance

-- The table has the entries of `KU(h(?0))` and of a fresh name, both in the scope.
#guard registry_sourceTable.length == 2 && registry_sourceTable.all SourceEntry.inScopeB

/-! ### The exposure analysis keeps the invariant -/

/-- LAK06's rules pass the shape tests of the scope: no destructor, every application at its
arity, no public name with a prime, side conditions that are sort conditions on variables. -/
private theorem xorRulesPass : Search.RulesPass ShapeTest.scope registry :=
  Search.rulesPass_scope registry_facts.rules (by decide +kernel) registry_facts.sides

-- The witnesses, `initiatereader` and `tag1`, log actions, so they are followed wherever they
-- stand.
#guard Exposure.witnessesFollowedB ExposureLaw.table

/-- **The exposure analysis keeps the invariant of the completeness statements on LAK06**
(`GraphSource.KeepsInvariant`), without collapsing symbols (a `coerce` at the goal) and with them
(also a construction of `⊕`, with the equation of the name with `?a ⊕ ?b`): its table is the
analysis's, its witnesses log actions, and the registry has the attacker's rules, sort
conditions on variables as side conditions, and evidence that logs every `KU` premise. -/
example :
    (Exposure.graphSource registry (fun _ => false) ExposureLaw.table).KeepsInvariant registry ∧
      (Exposure.graphSource registry (fun f => !registry.theory.argwise f)
        ExposureLaw.table).KeepsInvariant registry :=
  ⟨Exposure.graphSource_keepsInvariant registry xorRulesPass (by decide +kernel)
      (by decide +kernel) (by decide +kernel) _ (.of_entryValid ExposureLaw.table_valid)
      (by decide),
    Exposure.graphSource_keepsInvariant registry xorRulesPass (by decide +kernel)
      (by decide +kernel) (by decide +kernel) _ (.of_entryValid ExposureLaw.table_valid)
      (by decide)⟩

/-! ### LAK06's sources for its criteria in the scope -/

/-- The data of LAK06's criteria, with its graph sources for the criteria's traces. -/
private abbrev lak06Data : CriteriaData S :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData.withGraphSources
    (SourceEntry.graphSources registry_sourceTable)

/-- **The completeness statements' scope admits LAK06's graph sources in the form `certify`
reads**: they are the entries of its table (`GraphScope.ofTable`, `SourcesCertified.ofTable`). -/
example : Search.GraphScope registry lak06Data registry_sourceTable ∧
    Search.SourcesCertified registry lak06Data registry_sourceTable
      (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  ⟨Search.GraphScope.ofTable rfl, Search.SourcesCertified.ofTable rfl (.unseeded rfl)⟩

end Xor

/-! ## `dh.spthy`: a step without actions -/

section DH

open Tamalean.Examples.DH.Dh

/-- A step of `Alice_send`, which logs no action and neither reads nor concludes a `KD`, is
followed in every context. -/
example (C : Ctx protocolSig) (s : TimeMetaId) (θ : TermMetaId → protocolSig.GTermPattern) :
    Refutation.Search.FollowedIn C s (Node.ofSubst Alice_send θ) :=
  .of_noKD (show (DeconstructionFirst.readsKD Alice_send.rule ||
    DeconstructionFirst.concludesKD Alice_send.rule) = false by decide)

end DH

/-! ## The exposure analysis on a frontend model over multiset union -/

section Multiset

open Tamalean.Test.Sources.MultisetSecrecy

/-- `multiset_secrecy.spthy`'s rules pass the shape tests of the scope. -/
private theorem multisetRulesPass : Search.RulesPass ShapeTest.scope registry :=
  Search.rulesPass_scope registry_facts.rules (by decide +kernel) registry_facts.sides

-- The one witness, `Send`, which sends `senc(~s ++ 'a', k)`, logs `Secret`.
#guard Exposure.witnessesFollowedB registry_exposureTable

-- The steps that can log the `KU` of a name `Send` took, with the destructors as collapsing
-- symbols: only `coerce`, since no rule logs the `KU` of an application of a destructor.
#guard (goalSteps registry
    (Exposure.targetStep (fun f => protocolSig.isDestructor f) (.name Send))).map
  (·.1.rule.name) == ["coerce"]

/-- **The exposure analysis the frontend registers for a model over multiset union keeps the
invariant of the completeness statements** (`GraphSource.KeepsInvariant`): its collapsing symbols
are the destructors, at which no rule of the model logs a `KU`, so the one step at the goal is a
`coerce`, and its table is the one the kernel checked when the model was read. -/
theorem multisetExposure_keepsInvariant : registry_exposureGraphSource.KeepsInvariant registry :=
  Exposure.graphSource_keepsInvariant registry multisetRulesPass (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ registry_exposureTable_valid (by decide)

/-- The data of the model's criteria, with the exposure analysis as their graph source. -/
private abbrev multisetData : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData.withGraphSources
    [registry_exposureGraphSource]

/-- **So the completeness statements' scope admits it as a graph source** (`GraphScope`), with its
certificate over every trace, and so over the traces the criteria keep (`SourcesCertified`). -/
example : Search.GraphScope registry multisetData [] ∧
    Search.SourcesCertified registry multisetData []
      (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  ⟨⟨fun g hg => .inr (.inl (by
      rw [List.mem_singleton.mp hg]
      exact multisetExposure_keepsInvariant))⟩,
    ⟨fun g hg => .inr (by
      rw [List.mem_singleton.mp hg]
      exact registry_exposureGraphSource_extendsOn.weaken fun _ _ => trivial)⟩⟩

end Multiset

/-! ## The axioms -/

/--
info: 'Tamalean.Engine.Refutation.Checker.GraphSource.extendsOn_of_goalCoversOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GraphSource.extendsOn_of_goalCoversOn

/--
info: 'Tamalean.Metatheory.Exposure.graphSource_extendsOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Exposure.graphSource_extendsOn

/--
info: 'Tamalean.Metatheory.Exposure.graphSource_keepsInvariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Exposure.graphSource_keepsInvariant

/--
info: 'Tamalean.Test.Sources.InvariantGraphSources.multisetExposure_keepsInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multisetExposure_keepsInvariant

end Tamalean.Test.Sources.InvariantGraphSources
