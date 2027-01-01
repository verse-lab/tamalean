module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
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

open Tamalean.Spec

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/minimal_hashchain.spthy"

namespace Minimal_HashChain

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

-- `Loop` and `Gen` are the registry's injective facts, by Tamarin's check
#guard (injectiveFactSyms registry).length == 2

set_option tamalean.certifyStats true in
/--
info: certify: plan of 12 nodes, 3 leaves, all by a reflected closer: timeGuardClash ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substitute 1, substituteSlot 1; 1 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem loop_start : Lemmas.Loop_Start := by
  certify by_induction ranked_by (.tamarinSmart registry)

def loopStart : ReusableLemma registry := ReusableLemma.ofHolds
  ((model_holds_iff (by decide +kernel) (by decide +kernel)).mp loop_start)

set_option tamalean.certifyStats true in
/--
info: certify: plan of 56 nodes, 12 leaves, all by a reflected closer: syntactic ×6, cyclicOrder ×4, orderClash ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: substituteSlot 16, substitute 13, instantiate 10, solvePremise 6, edgeUnique 5, freshUnique 5, openExistsFormula 5, injectiveEdge 4, solveAction 4, chainUnique 3, kuUnique 3, nodeEq 2, splitNotBefore 2; 11 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem loop_success_ord : Lemmas.Loop_Success_ord := by
  certify by_induction with [loopStart] ranked_by (.tamarinSmart registry)

def loopSuccessOrd : ReusableLemma registry := ReusableLemma.ofHolds
  ((model_holds_iff (by decide +kernel) (by decide +kernel)).mp loop_success_ord)

set_option tamalean.certifyStats true in
/--
info: certify: plan of 15 nodes, 3 leaves, all by a reflected closer: openContra ×1, syntactic ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 4, openExistsFormula 4, solveAction 2, substituteSlot 2, chainUnique 1, decomposeFormula 1, solvePremise 1, splitNotBefore 1, substitute 1; 1 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem loop_charn : Lemmas.Loop_charn := by
  certify by_induction with [loopStart, loopSuccessOrd] ranked_by (.tamarinSmart registry)

set_option tamalean.certifyStats true in
/--
info: certify: the kernel checks the plan of 234 nodes in 2 pieces of [120, 115] nodes
---
info: certify: plan of 234 nodes, 81 leaves, all by a reflected closer: openContra ×14, syntactic ×25, orderClash ×22, cyclicOrder ×20, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: substituteSlot 65, openExistsFormula 37, substitute 34, instantiate 33, solvePremise 24, decomposeFormula 22, injectiveEdge 22, splitNotBefore 18, nodeEq 16, chainUnique 15, edgeUnique 12, freshUnique 12, kuUnique 12, solveAction 5; 34 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem helper_loop_and_success : Lemmas.Helper_Loop_and_success := by
  certify by_induction with [loopStart, loopSuccessOrd] ranked_by (.tamarinSmart registry)

def helperLoop : ReusableLemma registry := ReusableLemma.ofHolds
  ((model_holds_iff (by decide +kernel) (by decide +kernel)).mp helper_loop_and_success)

set_option tamalean.certifyStats true in
/--
info: certify: plan of 33 nodes, 8 leaves, all by a reflected closer: cyclicOrder ×3, syntactic ×3, openContra ×1, orderClash ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: substituteSlot 8, substitute 5, instantiate 4, solveAction 4, nodeEq 3, edgeUnique 2, freshUnique 2, injectiveEdge 2, kuUnique 2, openExistsFormula 2, solvePremise 2, decomposeFormula 1, openExistsAction 1, splitNotBefore 1; 3 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem loop_and_success : Lemmas.Loop_and_success := by
  certify with [loopStart, loopSuccessOrd, helperLoop] ranked_by (.tamarinSmart registry)

set_option tamalean.certifyStats true in
/--
info: certify: plan of 61 nodes, 14 leaves, all by a reflected closer: openContra ×6, occursClash ×1, syntactic ×7, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 16, openExistsFormula 10, solvePremise 8, substitute 8, substituteSlot 8, solveAction 6, chainUnique 4, decomposeFormula 4, openExistsAction 4, splitNotBefore 4; 8 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem helper_success_charn : Lemmas.Helper_Success_charn := by
  certify by_induction with [loopStart, loopSuccessOrd, helperLoop]
    ranked_by (.tamarinSmart registry)

def helperSuccess : ReusableLemma registry := ReusableLemma.ofHolds
  ((model_holds_iff (by decide +kernel) (by decide +kernel)).mp helper_success_charn)

set_option tamalean.certifyStats true in
/--
info: certify: plan of 13 nodes, 4 leaves, all by a reflected closer: syntactic ×4, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solvePremise 3, substitute 3, instantiate 2, solveAction 2, openExistsAction 1, openExistsFormula 1; 3 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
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
