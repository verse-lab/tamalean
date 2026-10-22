import Tamalean.Core
import Tamalean.Test.Sources.SourceCases

/-!
# Graph sources: a table entry as one, a premise goal, and the plan checker reading them

On `chain_wrapped.spthy`, with the entry of `KU(senc(?0, ?1))` and the using context of
`SourceCases.lean`, each by the kernel:

* **A table entry is a graph source** (`SourceEntry.toGraphSource`): at the use, it gives the
  entry's two cases (`SourceEntry.casesAt?_toGraphSource`), and the plan that solves the goal at
  the use has the same leaves with the entry as a graph source as with the table.  The entry's
  certificate gives its certificate as a graph source (`SourceEntry.graphExtendsOn`), the table's
  certificate follows from it (`TableCoversOn.of_graphExtendsOn`), and the refutation goes
  through `checkLeafPlan_sound_graph`, over every trace through `checkLeafPlan_sound_all_graph`.
  At a slot with a node the source declines, and the checker takes the rules' cases.
* **A premise goal**: the node of `Wrap` at `#0`, whose premise `!Key(k)` the entry's plan solves
  (`solvePremise`): one case, the step of `Setup` that concluded the key, with the edge from its
  conclusion to the premise and the step of `fr` that generated the key.  At a node of `Wrap` in
  a using context, `solvePremise` at that premise takes the source's case, renamed above the
  using context's supply, and that is the rules' case there.  At the other premise, `In(x)`, and
  at a node of another rule, the source declines.
* **A plan with the premise source**, and its refutation through `checkLeafPlan_sound_graph`.
* The axioms.
-/

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Test.Sources.SourceCases.ChainWrapped

namespace Tamalean.Test.Sources.GraphSources

private abbrev S := protocolSig
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
private abbrev D : CriteriaData S := criteria.checkerData
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
private def sencP (m k : S.GTermPattern) : S.GTermPattern := .func .senc [m, k]

/-- A context, printed. -/
private def render (ctx : Ctx S) : List String :=
  ctx.map (Search.constraintText Graph.Printer.plain)

/-! ## A table entry as a graph source -/

/-- The entry of `KU(senc(?0, ?1))` (`SourceCases.lean`), as a graph source with an action
goal. -/
def entrySource : GraphSource S := entry.toGraphSource

-- At the use of `SourceCases.lean`, the entry's two cases, renamed above the supply.
example : entrySource.casesAt? registry (Supply.ofCtx useCtx) useCtx use = some useCases := by
  decide +kernel

-- The use is the entry's: the match of the goal's action against the context's.
#guard (entrySource.useAtAction? (.KU (sencP (mv 3) (mv 4))) ⟨2⟩).map (fun u => (u.terms, u.slots))
  == (entry.useAt? (.KU (sencP (mv 3) (mv 4))) ⟨2⟩).map (fun u => (u.terms, u.slots))

/-- **The entry's certificate as a graph source**, over the traces the criteria keep, from its
certificate as an entry. -/
theorem entrySource_checked : entrySource.ExtendsOn registry criteria.NonRedundant :=
  SourceEntry.graphExtendsOn registry [] criteria (by simp) (by simp) entry_checked

/-- **The table's certificate, from its entry's as a graph source.** -/
example : TableCoversOn registry criteria.NonRedundant table :=
  TableCoversOn.of_graphExtendsOn fun e he => by
    rw [table, List.mem_singleton] at he
    subst he
    exact entrySource_checked

-- **The plan checker takes the graph source's cases**: the plan that solves the goal at the use
-- has the leaves it has with the table, the entry's two cases at the use, where the rules give
-- four.
example : checkLeafPlan registry [] (D.withGraphSources [entrySource]) useCtx usePlan =
    some (useCases.map (·.2)) := by
  decide +kernel
example : checkLeafPlan registry [] (D.withTable table) useCtx usePlan =
    some (useCases.map (·.2)) := by
  decide +kernel

/-- `solveAction` on `KU(senc(?3, ?4)) @ #2`. -/
private def solveSenc : Reduction S := .solveAction ⟨2⟩ (.KU (sencP (mv 3) (mv 4)))

-- **The fall-back**: at a slot with a node, `#2` in the first case, where `coerce` logs the goal,
-- the source declines, and the checker takes the rules' cases, as without it.
example : graphActionCases? registry [entrySource] (useCases.headD default).1
    (useCases.headD default).2 ⟨2⟩ (.KU (sencP (mv 3) (mv 4))) = none := by
  decide +kernel
example : checkReductionFromG registry [] (D.withGraphSources [entrySource])
    (useCases.headD default).1 (useCases.headD default).2 solveSenc =
    checkReductionFromG registry [] D (useCases.headD default).1 (useCases.headD default).2
      solveSenc := by
  decide +kernel

/-- **The refutation with the graph source**: the using context is refuted where both cases at
the use are, by the plan that reads the entry as a graph source, through
`checkLeafPlan_sound_graph` and the entry's certificate as a graph source. -/
theorem useCtx_by_graph {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt)
    (hcases : ∀ c ∈ useCases, CtxRealized registry dt c.2 → False) :
    CtxRealized registry dt useCtx → False :=
  checkLeafPlan_sound_graph registry [] criteria (by simp) [] TableCoversOn.nil [entrySource]
    (fun g hg => by rw [List.mem_singleton.mp hg]; exact entrySource_checked) hv hn usePlan useCtx
    (useCases.map (·.2)) (by decide +kernel) fun l hl => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      exact hcases c hc

/-- **Over every trace**: the same, with the data of no criteria and the entry certified over every
trace (`checkLeafPlan_sound_all_graph`, `SourceEntry.graphExtendsOn_all`). -/
theorem useCtx_by_graph_all {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hcases : ∀ c ∈ useCases, CtxRealized registry dt c.2 → False) :
    CtxRealized registry dt useCtx → False :=
  checkLeafPlan_sound_all_graph registry [] (by simp) [] (@TableCoversOn.nil S registry _ _)
    [entrySource]
    (fun g hg => by
      rw [List.mem_singleton.mp hg]
      exact SourceEntry.graphExtendsOn_all registry [] (by simp) (by simp) entry_checked_all)
    hv usePlan useCtx (useCases.map (·.2)) (by decide +kernel) fun l hl => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      exact hcases c hc

/-! ## A premise goal -/

/-- The node of `Wrap`, its parameters the metavariables `?0` and `?1`: it receives `In(?0)` and
reads `!Key(?1)`. -/
def wrapNode : Node S := Node.ofSubst Wrap fun m => .metaVar m

/-- **The premise goal**: the node of `Wrap` at `#0`. -/
def premiseGoal : Ctx S := [.node ⟨0⟩ wrapNode]

#guard render premiseGoal == ["the step Wrap(?0, ?1) at #0"]
-- its premises: `In(?0)` at position `0`, `!Key(?1)` at position `1`
#guard (wrapNode.premises.map fun F =>
    Search.constraintText Graph.Printer.plain (.factInState F ⟨0⟩)) ==
  ["In(?0) in the state at #0", "Key(?1) in the state at #0"]

/-- The plan: `solvePremise` at the premise `!Key(?1)`, position `1`. -/
def premisePlan : LeafPlan S := .reduce (.solvePremise ⟨0⟩ 1) [.leaf .lean]

/-- The leaves the plan checker returns, with the criteria's data. -/
def premiseLeaves : List (Ctx S) := (checkLeafPlan registry [] D premiseGoal premisePlan).getD []

/-- **The entry of the premise goal**: one case, no closed leaf. -/
def premiseEntry : SourceEntry S :=
  { goal := premiseGoal, plan := premisePlan, leaves := premiseLeaves.map (·, false) }

-- one case: the step of `Setup` at `#1` that concludes the key, the edge from its conclusion to
-- the premise, and the step of `fr` at `#2` that generated the key, with its edge
#guard premiseEntry.cases.map render ==
  [["the edge from conclusion 0 at #1 to premise 1 at #0", "the step Setup(?1) at #1",
      "isFresh(?1)", "the step fr(?1) at #2", "isFresh(?1)", "FreshBuiltin(?1) @ #2",
      "the edge from conclusion 0 at #2 to premise 0 at #1", "the step Wrap(?0, ?1) at #0"]]

/-- The entry's certificate, over the traces the criteria keep. -/
theorem premiseEntry_checked : premiseEntry.CheckedOn registry [] D criteria.NonRedundant where
  checks := by decide +kernel
  closed := fun l hl => by
    have h : premiseEntry.closed = [] := by decide +kernel
    rw [h] at hl
    cases hl

/-- **The premise source**: the entry, with its goal as the premise goal of `Wrap`'s premise
`1`. -/
def premiseSource : GraphSource S := premiseEntry.toGraphSource (some 1)

/-- **Its certificate as a graph source**, from the entry's. -/
theorem premiseSource_checked : premiseSource.ExtendsOn registry criteria.NonRedundant :=
  SourceEntry.graphExtendsOn registry [] criteria (by simp) (by simp) premiseEntry_checked (some 1)

/-- A using context: `Wrapped(?3) @ #2`, solved by the rules: the node of `Wrap` at `#2`, its
`In` premise exploited, its `!Key` premise open. -/
def wrapCtx : Ctx S :=
  ((checkReductionR registry [] D [Constraint.observed (.ProtoAction .Wrapped [mv 3]) ⟨2⟩]
    (.solveAction ⟨2⟩ (.ProtoAction .Wrapped [mv 3]))).getD []).headD []

#guard render wrapCtx ==
  ["the step Wrap(?3, ?5) at #2", "Wrapped(?3) @ #2", "the step isend(?3) at #3", "K(?3) @ #3",
    "the edge from conclusion 0 at #3 to premise 0 at #2", "KU(?3) @ #4", "#4 < #3",
    "Wrapped(?3) @ #2"]
example : Supply.ofCtx wrapCtx = ⟨6, 5⟩ := by decide +kernel

/-- `solvePremise` at the premise `!Key` of the node of `Wrap` at `#2`. -/
private def solveKey : Reduction S := .solvePremise ⟨2⟩ 1

/-- **The premise source's cases at the node of `Wrap`.** -/
def keyCases : List (Supply × Ctx S) :=
  (checkReductionFromG registry [] (D.withGraphSources [premiseSource]) (Supply.ofCtx wrapCtx)
    wrapCtx solveKey).getD []

-- The case renamed at the use: `?1` is `?5`, the key of the node of `Wrap` at `#2`, and the local
-- slots `#1`, `#2` are `#5`, `#6`, above the supply; the goal's own node is not added again.
#guard keyCases.map (fun c => (c.1, (render c.2).take 7)) ==
  [(⟨6, 7⟩, ["the edge from conclusion 0 at #5 to premise 1 at #2", "the step Setup(?5) at #5",
      "isFresh(?5)", "the step fr(?5) at #6", "isFresh(?5)", "FreshBuiltin(?5) @ #6",
      "the edge from conclusion 0 at #6 to premise 0 at #5"])]
example : keyCases.map (·.2.drop 7) = [wrapCtx] := by decide +kernel

-- The source applies there.
example : (graphPremiseCases? registry [premiseSource] (Supply.ofCtx wrapCtx) wrapCtx ⟨2⟩
    1).isSome = true := by
  decide +kernel

-- **The source's case is the rules' case**: the plan checker takes the same case with the
-- premise source as without it.
example : checkReductionFromG registry [] (D.withGraphSources [premiseSource])
    (Supply.ofCtx wrapCtx) wrapCtx solveKey =
    checkReductionFromG registry [] D (Supply.ofCtx wrapCtx) wrapCtx solveKey := by
  decide +kernel

-- **The source declines** at the other premise of the node, `In(?3)`, and at the node of
-- another rule, the step of `isend` at `#3`.
example : graphPremiseCases? registry [premiseSource] (Supply.ofCtx wrapCtx) wrapCtx ⟨2⟩ 0 =
    none := by
  decide +kernel
example : graphPremiseCases? registry [premiseSource] (Supply.ofCtx wrapCtx) wrapCtx ⟨3⟩ 1 =
    none := by
  decide +kernel

/-- **A plan with the premise source**: `solvePremise` at the premise `!Key`, its one case left
to Lean's context. -/
def keyPlan : LeafPlan S := .reduce solveKey [.leaf .lean]

/-- **The refutation with the premise source**: the using context is refuted where the case of
the premise source is, through `checkLeafPlan_sound_graph` and the source's certificate. -/
theorem wrapCtx_by_premise {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt)
    (hcases : ∀ c ∈ keyCases, CtxRealized registry dt c.2 → False) :
    CtxRealized registry dt wrapCtx → False :=
  checkLeafPlan_sound_graph registry [] criteria (by simp) [] TableCoversOn.nil [premiseSource]
    (fun g hg => by rw [List.mem_singleton.mp hg]; exact premiseSource_checked) hv hn keyPlan
    wrapCtx (keyCases.map (·.2)) (by decide +kernel) fun l hl => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      exact hcases c hc

/-- **The premise source at the use, in the extending form** (`GraphSource.ExtendsOn.covers`):
where the using context holds, its case holds under valuations that agree with the context's
below its supply. -/
theorem wrapCtx_extends {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) {π : Nat → Nat → Option (Nat × Nat)} (hπ : Providers dt π)
    {tv : S.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ wrapCtx, c.holds registry dt tv iv π) :
    ∃ c ∈ keyCases, CaseExtends registry dt π (Supply.ofCtx wrapCtx) tv iv c :=
  graphPremiseCases?_extends (sources := [premiseSource]) (t := ⟨2⟩) (l := 1)
    (fun g hg => by rw [List.mem_singleton.mp hg]; exact premiseSource_checked) hv hn hπ
    (Supply.ofCtx_bounds wrapCtx) (by decide +kernel) henv

end Tamalean.Test.Sources.GraphSources

/-! ## Axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.SourceEntry.graphExtendsOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SourceEntry.graphExtendsOn

/--
info: 'Tamalean.Core.Refutation.Checker.TableCoversOn.of_graphExtendsOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TableCoversOn.of_graphExtendsOn

/--
info: 'Tamalean.Core.Refutation.Checker.checkReductionFromG_caseExtends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkReductionFromG_caseExtends

/--
info: 'Tamalean.Core.Refutation.Checker.checkLeafPlan_sound_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkLeafPlan_sound_graph

/--
info: 'Tamalean.Core.Refutation.Checker.checkLeafPlan_sound_all_graph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkLeafPlan_sound_all_graph

/--
info: 'Tamalean.Test.Sources.GraphSources.wrapCtx_by_premise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Test.Sources.GraphSources.wrapCtx_by_premise

/--
info: 'Tamalean.Core.Refutation.Checker.checkReductionFromG_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkReductionFromG_sound

/--
info: 'Tamalean.Core.Refutation.Checker.checkReductionFromG_of_nil' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms checkReductionFromG_of_nil

/--
info: 'Tamalean.Core.Refutation.Checker.SourceEntry.graphExtendsOn_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SourceEntry.graphExtendsOn_all

/--
info: 'Tamalean.Core.Refutation.Checker.graphPremiseCases?_extends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms graphPremiseCases?_extends

/--
info: 'Tamalean.Test.Sources.GraphSources.useCtx_by_graph_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Test.Sources.GraphSources.useCtx_by_graph_all

/--
info: 'Tamalean.Test.Sources.GraphSources.wrapCtx_extends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Test.Sources.GraphSources.wrapCtx_extends
