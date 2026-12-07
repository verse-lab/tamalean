module

public import Tamalean.Core
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Tamarin's hash chain, by induction, with the contradiction to injective fact instances

`spthy/minimal_hashchain.spthy` is Tamarin's `examples/loops/Minimal_HashChain.spthy`.  A key
checker runs a loop state `Loop(loopId, k, kOrig)` that `Check0` creates from `Fr(loopId)` and
`Check` renews while keeping its first argument, `[ Loop(loopId, k, kOrig) ] --> [ Loop(loopId,
f(k), kOrig) ]`; the hash-chain generator's `Gen(seed, chain)` is another such state.  Tamarin's
analysis finds both injective (`simpleInjectiveFactInstances`,
`lib/theory/src/Theory/Tools/InjectiveFactInstances.hs:81`).  Tamarin 1.12 proves the seven
lemmas, the `[use_induction]` ones by induction, and its proof of `Helper_Loop_and_success` closes
four cases by `non-injective facts (#vr,#y,#x)` (`Contradictions.hs:185`): in the induction's case
`#vr < #y`, the edge of `Loop(~n, …)` from the `Check` at `#vr` to the `Check` at `#x` has the
`Check` at `#y` between its ends.

Here each `[use_induction]` lemma is proved by `certify by_induction`, the `[reuse]` lemmas before
it seeded (`with`), ranked as Tamarin's default ranking (`tamarinSmart`).  The plans of
`Loop_Success_ord`, `Helper_Loop_and_success` and `Loop_and_success` take the checker's
`injectiveEdge`, and `Loop_Success_ord` also `injectiveMono` (`Loop`'s second argument strictly
increases under `Check`, its third is constant): an edge of `Loop` and a step with an instance of its first
argument between its ends.  On main, with the same file and ranking, these three run out of fuel
at 26, chasing `Loop` back through `Check`; the other four are proved there too.
-/

@[expose] public section

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/minimal_hashchain.spthy"

namespace Minimal_HashChain

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Search

-- `Loop` and `Gen` are the registry's injective facts, by Tamarin's check
#guard (injectiveFactSyms registry).length == 2

set_option tamalean.certifyStats true in
/--
info: certify: plan of 13 nodes, 4 leaves, all by a reflected closer: timeGuardClash ×3, lastClash ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem loop_start : Lemmas.Loop_Start := by
  certify by_induction ranked_by (.tamarinSmart registry)

def loopStart : ReusableLemma registry := ReusableLemma.ofFullAttacker
  (show ModuloTheory.Holds registry.withDestructorConstructions _ from loop_start)

set_option tamalean.certifyStats true in
/--
info: certify: plan of 55 nodes, 14 leaves, all by a reflected closer: syntactic ×6, cyclicOrder ×4, orderClash ×2, lastClash ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solvePremise 8, instantiate 6, freshUnique 5, injectiveEdge 4, solveAction 4, substituteSlot 3, edgeUnique 2, nodeEq 2, openExistsFormula 2, splitNotBefore 2, substitute 2, decomposeFormula 1; 1 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem loop_success_ord : Lemmas.Loop_Success_ord := by
  certify by_induction with [loopStart] ranked_by (.tamarinSmart registry)

def loopSuccessOrd : ReusableLemma registry := ReusableLemma.ofFullAttacker
  (show ModuloTheory.Holds registry.withDestructorConstructions _ from loop_success_ord)

set_option tamalean.certifyStats true in
/--
info: certify: plan of 16 nodes, 4 leaves, all by a reflected closer: openContra ×1, syntactic ×2, lastClash ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 3, openExistsFormula 3, solveAction 2, decomposeFormula 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem loop_charn : Lemmas.Loop_charn := by
  certify by_induction with [loopStart, loopSuccessOrd] ranked_by (.tamarinSmart registry)

set_option tamalean.certifyStats true in
/--
info: certify: the kernel checks the plan of 334 nodes in 2 pieces: 171 nodes in the goal's declaration, [164] in auxiliary theorems
---
info: certify: plan of 334 nodes, 127 leaves, all by a reflected closer: openContra ×22, syntactic ×37, orderClash ×38, cyclicOrder ×28, lastClash ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 31, openExistsFormula 31, solvePremise 24, decomposeFormula 22, injectiveEdge 22, splitNotBefore 18, substitute 18, nodeEq 16, substituteSlot 8, chainUnique 6, freshUnique 6, solveAction 5; 18 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem helper_loop_and_success : Lemmas.Helper_Loop_and_success := by
  certify by_induction with [loopStart, loopSuccessOrd] ranked_by (.tamarinSmart registry)

def helperLoop : ReusableLemma registry := ReusableLemma.ofFullAttacker
  (show ModuloTheory.Holds registry.withDestructorConstructions _ from helper_loop_and_success)

set_option tamalean.certifyStats true in
/--
info: certify: plan of 32 nodes, 8 leaves, all by a reflected closer: cyclicOrder ×3, syntactic ×3, openContra ×1, orderClash ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 4, solveAction 4, solvePremise 3, freshUnique 2, injectiveEdge 2, nodeEq 2, openExistsFormula 2, decomposeFormula 1, openExistsAction 1, splitNotBefore 1, substitute 1, substituteSlot 1; 1 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem loop_and_success : Lemmas.Loop_and_success := by
  certify with [loopStart, loopSuccessOrd, helperLoop] ranked_by (.tamarinSmart registry)

set_option tamalean.certifyStats true in
/--
info: certify: plan of 64 nodes, 18 leaves, all by a reflected closer: openContra ×6, occursClash ×1, lastClash ×4, syntactic ×7, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 8, solvePremise 8, openExistsFormula 6, solveAction 6, decomposeFormula 4, splitNotBefore 4, substitute 4, substituteSlot 4, openExistsAction 2; 4 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem helper_success_charn : Lemmas.Helper_Success_charn := by
  certify by_induction with [loopStart, loopSuccessOrd, helperLoop]
    ranked_by (.tamarinSmart registry)

def helperSuccess : ReusableLemma registry := ReusableLemma.ofFullAttacker
  (show ModuloTheory.Holds registry.withDestructorConstructions _ from helper_success_charn)

set_option tamalean.certifyStats true in
/--
info: certify: plan of 15 nodes, 3 leaves, all by a reflected closer: syntactic ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solvePremise 4, instantiate 2, solveAction 2, substitute 2, openExistsAction 1, openExistsFormula 1; 2 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem success_charn : Lemmas.Success_charn := by
  certify with [loopStart, loopSuccessOrd, helperLoop, helperSuccess]
    ranked_by (.tamarinSmart registry)

/--
info: 'Tamalean.Test.Spthy.Minimal_HashChain.helper_loop_and_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helper_loop_and_success

end Minimal_HashChain

end Tamalean.Test.Spthy
