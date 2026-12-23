module

import Tamalean.Metatheory
import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The order in which the search takes its moves

The search takes its moves in the order of a heuristic (`Refutation.Heuristic`), Tamarin's smart
ranking by default: a model gives one as an instance (`DefaultHeuristic`), and `certify … ranked_by
h` overrides it for one call.  What is checked here:

* the model the completeness statements are about steps by any accepted move, not only the first
  (`Search.SearchReachable.step`), so the statements hold whatever the heuristic;
* the search's own order leaves the moves as they are, and the keys compare lexicographically,
  the larger first;
* `certify` proves one lemma under each built-in order, Tamarin's `S` among them, by plans of
  different sizes, and with a model's own heuristic, which an instance gives.
-/

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Spec

namespace Tamalean.Test.Search.Heuristics

/-! ## The model steps by any accepted move -/

/-- **The weak form of the model's step**: any member of `acceptedMoves` is a step, whatever the
heuristic puts first, and whether or not the search closes the leaf at once.  A proof that needs
the first move would undo this. -/
example {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} {l : Search.OpenLeaf Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} {k : Nat} {c : Supply × Ctx Sig}
    (hl : Search.SearchReachable registry D ctx₀ l)
    (hmem : (r, cases) ∈ Search.acceptedMoves registry D l.ctx l.memo l.next)
    (hk : cases[k]? = some c) :
    Search.SearchReachable registry D ctx₀
      { next := c.1, ctx := c.2,
        memo := Search.Memo.atCase registry D l.next l.ctx
          (Search.Memo.step registry D l.ctx l.memo r l.next) r c,
        fuelOut := false, path := l.path ++ [⟨l.next, l.ctx, r, k, cases.length⟩] } :=
  .step hl hmem hk

/-! ## The order -/

/-- The search's own order leaves the goal moves as they are. -/
example {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig)
    (memo : Search.Memo Sig) (next : Supply) (gs : List (Search.GoalMove Sig)) :
    Search.orderGoalMoves registry ({} : CriteriaData Sig) ctx memo next gs = gs := rfl

-- The keys compare lexicographically, the larger first; a missing component counts as `0`.
#guard keyGE [2] [1]
#guard !keyGE [1] [2]
#guard keyGE [1, 0] [1, -1]
#guard keyGE [] [-1]
#guard !keyGE [] [1]
#guard keyGE [0] []

/-! ## One lemma under each order

Nonce secrecy under a key the protocol never sends: the search's own order closes it in 8 nodes,
and each built-in order in 9, by an extra premise step, as the search settles its plans (8 and 13
as the read trace slices them, `tamalean.settle "slice"`, the default); the default is Tamarin's smart ranking,
which solves the premise `!Key` of the `Secret` step before the `KU` of the nonce, as Tamarin ranks
a protocol premise before the `KU` of a fresh value. -/

tamarin_theory Wrap
builtins: symmetric-encryption
rule Key: [ Fr(~k) ] --> [ !Key(~k) ]
rule Send: [ !Key(k), Fr(~m) ] --[ Secret(~m) ]-> [ Out(senc(~m, k)) ]
end

/--
info: certify: plan of 13 nodes, 3 leaves, all by a reflected closer: freshTwiceClash ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 4, substituteSlot 4, substitute 3, freshUnique 2, nodeEq 1, openExistsAction 1, solvePremise 1; 2 substitute steps right after a source case or table entry; 14 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.certifyStats true in
open Wrap in
example : ModuloTheory.Holds registry
    (tamarinFormula All m #i. Secret(m) @ #i ==> not (Ex #j. K(m) @ #j)) := by
  certify

-- the search's own order
/--
info: certify: plan of 8 nodes, 3 leaves, all by a reflected closer: freshTwiceClash ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 4, substitute 3, substituteSlot 2, freshUnique 1, nodeEq 1, openExistsAction 1; 2 substitute steps right after a source case or table entry; 11 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.certifyStats true in
open Wrap in
example : ModuloTheory.Holds registry
    (tamarinFormula All m #i. Secret(m) @ #i ==> not (Ex #j. K(m) @ #j)) := by
  certify ranked_by .searchOrder

/--
info: certify: plan of 13 nodes, 3 leaves, all by a reflected closer: freshTwiceClash ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 4, substituteSlot 4, substitute 3, freshUnique 2, nodeEq 1, openExistsAction 1, solvePremise 1; 2 substitute steps right after a source case or table entry; 14 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.certifyStats true in
open Wrap in
example : ModuloTheory.Holds registry
    (tamarinFormula All m #i. Secret(m) @ #i ==> not (Ex #j. K(m) @ #j)) := by
  certify ranked_by .oldestFirst

/--
info: certify: plan of 13 nodes, 3 leaves, all by a reflected closer: freshTwiceClash ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 4, substituteSlot 4, substitute 3, freshUnique 2, nodeEq 1, openExistsAction 1, solvePremise 1; 2 substitute steps right after a source case or table entry; 14 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.certifyStats true in
open Wrap in
example : ModuloTheory.Holds registry
    (tamarinFormula All m #i. Secret(m) @ #i ==> not (Ex #j. K(m) @ #j)) := by
  certify ranked_by .fewestCases

/--
info: certify: plan of 13 nodes, 3 leaves, all by a reflected closer: freshTwiceClash ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 4, substituteSlot 4, substitute 3, freshUnique 2, nodeEq 1, openExistsAction 1, solvePremise 1; 2 substitute steps right after a source case or table entry; 14 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.certifyStats true in
open Wrap in
example : ModuloTheory.Holds registry
    (tamarinFormula All m #i. Secret(m) @ #i ==> not (Ex #j. K(m) @ #j)) := by
  certify ranked_by .reverse

-- Tamarin's smart ranking reads the model's registry
/--
info: certify: plan of 13 nodes, 3 leaves, all by a reflected closer: freshTwiceClash ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 4, substituteSlot 4, substitute 3, freshUnique 2, nodeEq 1, openExistsAction 1, solvePremise 1; 2 substitute steps right after a source case or table entry; 14 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.certifyStats true in
open Wrap in
example : ModuloTheory.Holds registry
    (tamarinFormula All m #i. Secret(m) @ #i ==> not (Ex #j. K(m) @ #j)) := by
  certify ranked_by (.tamarinSmart registry)

/-! ## Tamarin's loop breakers

The loop breakers of `Heuristic.tamarinSmart` are Tamarin's: for this model, Tamarin 1.12.0
prints `loop breaker: [0]` for `Step`, `[1]` for `Walk` and `[0]` for `Ping`.  `Step` and `Walk`
supply their own premise; `Ping` and `Pong` supply each other's, and the depth-first search meets
the cycle at `Ping`'s premise. -/

tamarin_theory Loops
functions: f/1
rule Start: [ Fr(~s) ] --> [ Gen(~s, ~s), Out(~s) ]
rule Step: [ Gen(s, c) ] --[ Key(c) ]-> [ Gen(s, f(c)) ]
rule Stop: [ Gen(s, k) ] --> [ !Final(k) ]
rule Open: [ In(k), Fr(~l) ] --> [ Walk(~l, k) ]
rule Walk: [ !Final(z), Walk(l, k) ] --[ At(l, k) ]-> [ Walk(l, f(k)) ]
rule Ping: [ Pong(x), In(y) ] --> [ Ping(f(x)) ]
rule Pong: [ In(y), Ping(x) ] --> [ Pong(x) ]
end

#guard TamarinRanking.loopBreakers Loops.registry == [("Step", 0), ("Walk", 1), ("Ping", 0)]

/-! Tamarin's `S` (`Heuristic.tamarinS`) delays no loop breaker: the same ranking, with no premise
read as one. -/

#guard (Heuristic.tamarinS Loops.registry).name ==
  "Tamarin's smart ranking, loop breakers not delayed"

open Wrap in
example : ModuloTheory.Holds registry
    (tamarinFormula All m #i. Secret(m) @ #i ==> not (Ex #j. K(m) @ #j)) := by
  certify ranked_by (.tamarinS registry)

-- a model without a loop has none
#guard TamarinRanking.loopBreakers Wrap.registry == []

/-! ## A model's own heuristic -/

section Instance

/-- The model's heuristic: the search's own order. -/
local instance : DefaultHeuristic Wrap.registry := ⟨.searchOrder⟩

-- `certify` takes the instance: the plan is the one `ranked_by .searchOrder` gives, not the
-- default's
/--
info: certify: plan of 8 nodes, 3 leaves, all by a reflected closer: freshTwiceClash ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 4, substitute 3, substituteSlot 2, freshUnique 1, nodeEq 1, openExistsAction 1; 2 substitute steps right after a source case or table entry; 11 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.certifyStats true in
open Wrap in
example : ModuloTheory.Holds registry
    (tamarinFormula All m #i. Secret(m) @ #i ==> not (Ex #j. K(m) @ #j)) := by
  certify

-- a step case of `certify by_induction` ranks by Tamarin's treatment of the hypothesis within that
-- order
#guard (DefaultHeuristic.heuristic (registry := Wrap.registry)).forInduction.name == "induction"

end Instance

-- by default a step case ranks by the model's heuristic, Tamarin's smart ranking, as any goal
#guard ((inferInstance : DefaultHeuristic Wrap.registry).heuristic).name ==
  "Tamarin's smart ranking"
#guard ((inferInstance : DefaultHeuristic Wrap.registry).heuristic).forInduction.name ==
  "Tamarin's smart ranking"

end Tamalean.Test.Search.Heuristics
