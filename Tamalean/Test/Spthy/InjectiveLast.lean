module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The contradiction to injective fact instances where the edge ends at the last position

`spthy/injective_last.spthy` has a state `St(id)` that `Create` makes from `Fr(~id)` and `Use`
takes two at a time, `[ St(a), St(b) ] --[ Use(a, b) ]-> [ ]`; `Keep` consumes and concludes `St`
and a restriction rules it out.  Tamarin's analysis finds `St` injective
(`simpleInjectiveFactInstances`, `lib/theory/src/Theory/Tools/InjectiveFactInstances.hs:81`).
`one_use` says that a state taken as the second argument of a `Use` after its creation is not
also taken as the first argument of a `Use`.  Tamarin 1.12 proves it by induction: where `#j` is
the last position, the edge of `St(~id)` from the `Create` at `#i` to premise 1 of the `Use` at
`#j`, and the `Use` at `#k`, which has `St(~id)` as its premise 0 and comes after `#i`, close the
case (`non-injective facts (#i,#k,#j)`, `Contradictions.hs:185-210`, with `isLast se k`).

Here the plan has `injectiveEdge` in both cases of the induction step.  The edge ends at the
last position, so its cases are the node before the edge's start or at it (cycles), after the
last position (`lastClash`), or at the edge's end; that last case is dropped because the node
there has the edge's `St(~id)` as its other premise, which the step at the edge's end cannot take
beside the edge's (`injectiveEndApartB`).  Without the drop the search solves the remaining
premises and closes each case by the two edges out of the one conclusion of the `Create`
(`edgeUnique`): 33 nodes instead of 27, as the search settles its plans.

The last section reads the cases of the step on contexts written by hand, one for each kind of
node at `#j`: the case `#j = #t` is dropped exactly where the node there has a second premise
`St(u)` or the premise `Fr(u)`, and kept where it may be the step at `#t` itself (the premise at
the edge's position, or the loop step that renews `St(u)`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/injective_last.spthy"

namespace InjectiveLast

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

-- `St` is the registry's one injective fact, by Tamarin's check
#guard (injectiveFactSyms registry).length == 1

set_option tamalean.certifyStats true in
/--
info: certify: plan of 24 nodes, 2 leaves, all by a reflected closer: cyclicOrder ×1, lastClash ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 6, substituteSlot 6, solvePremise 5, freshUnique 3, solveAction 3, splitNotBefore 2, decomposeFormula 1, edgeUnique 1, injectiveEdge 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem one_use : Lemmas.one_use := by
  certify by_induction ranked_by (.tamarinSmart registry)

/--
info: 'Tamalean.Test.Spthy.InjectiveLast.one_use' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms one_use

end InjectiveLast

/-! ## The case `#j = #t`, on contexts written by hand -/

tamarin_theory InjectiveSpawn
rule Root: [ Fr(~r) ] --[ Root(~r) ]-> [ St(~r) ]
rule Spawn: [ St(p), Fr(~c) ] --[ Spawn(p, ~c) ]-> [ St(p), St(~c) ]
rule Pair: [ St(a), St(b) ] --[ Pair(a, b) ]-> [ St(a), St(b) ]
end

namespace InjectiveSpawn

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

private def v (k : Nat) : protocolSig.GTermPattern := .metaVar ⟨20 + k⟩

/-- The number of cases of `injectiveEdge ⟨0⟩ 0 ⟨1⟩ 0 ⟨2⟩` on the context with the edge from
conclusion 0 of the node `s` at `#0` to premise 0 of the node `t` at `#1`, and the node `j` at
`#2`.  The edge carries `St(?20)`. -/
private def cases? (s t j : Node protocolSig) : Option Nat :=
  let ctx : Ctx protocolSig := [.edge ⟨0⟩ 0 ⟨1⟩ 0, .node ⟨0⟩ s, .node ⟨1⟩ t, .node ⟨2⟩ j]
  (checkInjectiveEdgeReduction registry (Supply.ofCtx ctx) ctx ⟨0⟩ 0 ⟨1⟩ 0 ⟨2⟩).map List.length

-- `#j` takes `Fr(?20)`: it creates the state, so it is not the step that takes it (3 cases)
#guard cases? ⟨«Spawn», [v 0, v 1]⟩ ⟨«Spawn», [v 0, v 2]⟩ ⟨«Spawn», [v 3, v 0]⟩ == some 3
-- `#j` takes `St(?20)` at the edge's premise and renews it: the loop step, kept (4 cases)
#guard cases? ⟨«Spawn», [v 0, v 1]⟩ ⟨«Spawn», [v 0, v 2]⟩ ⟨«Spawn», [v 0, v 3]⟩ == some 4
-- `#j` takes `St(?20)` as its premise 1, the edge's end as its premise 0 (3 cases)
#guard cases? ⟨«Pair», [v 0, v 1]⟩ ⟨«Pair», [v 0, v 2]⟩ ⟨«Pair», [v 3, v 0]⟩ == some 3
-- `#j` takes `St(?20)` at the edge's premise: kept (4 cases)
#guard cases? ⟨«Pair», [v 0, v 1]⟩ ⟨«Pair», [v 0, v 2]⟩ ⟨«Pair», [v 0, v 3]⟩ == some 4
-- another rule at `#j` than at the edge's ends: both equalities dropped (2 cases)
#guard cases? ⟨«Pair», [v 0, v 1]⟩ ⟨«Pair», [v 0, v 2]⟩ ⟨«Spawn», [v 3, v 0]⟩ == some 2
-- no `St(?20)` at `#j`: no step
#guard cases? ⟨«Pair», [v 0, v 1]⟩ ⟨«Pair», [v 0, v 2]⟩ ⟨«Pair», [v 3, v 4]⟩ == none

end InjectiveSpawn

end Tamalean.Test.Spthy
