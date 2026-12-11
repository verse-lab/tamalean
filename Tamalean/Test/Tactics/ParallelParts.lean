module

public import Tamalean.Core
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The searches of a goal's parts, at once

`certify` and `certify_all_traces` search the parts of a goal that each have a search of their
own, the step cases of `by_induction` and the conjuncts of a lemma that is a conjunction at the
top, at once, and close the parts in order (`onEachPartSearched`): with `tamalean.threads` `0`
(the default) every part's search runs as a task of Lean's thread pool, with `k` at most `k` at
once, with `1` one after the other.  Each part's search is the one it has alone, so the plans, the
messages and the first error are the same whatever the number.  Each test below runs a goal with
`1` and with `0` (or `2`, where there are three parts) and pins the same messages, on the model
of mutual induction (`spthy/induction_mutual.spthy`, as in `TraceInduction.lean`).

* The plans of the step cases and of the conjuncts, their census, and the plans in Tamarin's
  syntax.
* A failing part: the error is that of the first part that fails, in the parts' order, after the
  messages of the parts before it, as one search after the other reports it; also where a later
  part fails first, its entry refused before any search while the search of the part before it
  runs out of fuel.
* The cases of a move explored as tasks inside one search (`tamalean.searchThreads`): the same
  plans, the same attack and the same failure as one case after the other.
-/

@[expose] public section

namespace Tamalean.Test.Tactics.ParallelParts

tamarin_theory_file "../Spthy/spthy/induction_mutual.spthy"

namespace InductionMutual

open Tamalean.Core Tamalean.Core.Refutation

/-- A value starts once. -/
abbrev startsOnce : TraceFormula protocolSig :=
  tamarinFormula All x #i #j. Start(x) @ #i & Start(x) @ #j ==> #i = #j

/-- A hand-over forth follows a start. -/
abbrev startsA : TraceFormula protocolSig :=
  tamarinFormula All x #i. LoopA(x) @ #i ==> Ex #j. Start(x) @ #j

/-- A hand-over back follows a start. -/
abbrev startsB : TraceFormula protocolSig :=
  tamarinFormula All x #i. LoopB(x) @ #i ==> Ex #j. Start(x) @ #j

/-- A formula about `KU`, which the bridge to non-redundant traces does not take. -/
abbrev knows : TraceFormula protocolSig :=
  tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. KU(x) @ #j

/-! ## Step cases: the same plans with one search after the other and at once -/

set_option tamalean.certifyStats true in
set_option tamalean.threads 1 in
/--
info: certify: plan of 12 nodes, 3 leaves, all by a reflected closer: syntactic ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: plan of 11 nodes, 2 leaves, all by a reflected closer: syntactic ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : Lemmas.BothStart := by
  certify by_induction

set_option tamalean.certifyStats true in
set_option tamalean.threads 0 in
/--
info: certify: plan of 12 nodes, 3 leaves, all by a reflected closer: syntactic ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: plan of 11 nodes, 2 leaves, all by a reflected closer: syntactic ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : Lemmas.BothStart := by
  certify by_induction

-- the plans themselves, in Tamarin's syntax (a case line ends with a space, which the comparison
-- ignores)
set_option tamalean.certifyTrace true in
set_option tamalean.threads 1 in
/--
info: certify: the plan in Tamarin's proof syntax:
[instantiate]
solve( LoopA( ?0 ) @ #0 )
solve( (φ)  ∥ (ψ) )
  case 1/2 
    [splitNotBefore]
    [substituteSlot]
    solve( A( ?0 ) ▶0 #2 )
      case 1/2 start+fr
        by contradiction
      case 2/2 ba
        [instantiate]
        [openExistsFormula]
        by contradiction
  case 2/2 
    [openExistsFormula]
    by contradiction
---
info: certify: the plan in Tamarin's proof syntax:
[instantiate]
solve( LoopB( ?0 ) @ #0 )
solve( (φ)  ∥ (ψ) )
  case 1/2 
    [splitNotBefore]
    [substituteSlot]
    solve( B( ?0 ) ▶0 #2 )
    [instantiate]
    [openExistsFormula]
    by contradiction
  case 2/2 
    [openExistsFormula]
    by contradiction
-/
#guard_msgs (whitespace := lax) in
example : Lemmas.BothStart := by
  certify by_induction

set_option tamalean.certifyTrace true in
set_option tamalean.threads 0 in
/--
info: certify: the plan in Tamarin's proof syntax:
[instantiate]
solve( LoopA( ?0 ) @ #0 )
solve( (φ)  ∥ (ψ) )
  case 1/2 
    [splitNotBefore]
    [substituteSlot]
    solve( A( ?0 ) ▶0 #2 )
      case 1/2 start+fr
        by contradiction
      case 2/2 ba
        [instantiate]
        [openExistsFormula]
        by contradiction
  case 2/2 
    [openExistsFormula]
    by contradiction
---
info: certify: the plan in Tamarin's proof syntax:
[instantiate]
solve( LoopB( ?0 ) @ #0 )
solve( (φ)  ∥ (ψ) )
  case 1/2 
    [splitNotBefore]
    [substituteSlot]
    solve( B( ?0 ) ▶0 #2 )
    [instantiate]
    [openExistsFormula]
    by contradiction
  case 2/2 
    [openExistsFormula]
    by contradiction
-/
#guard_msgs (whitespace := lax) in
example : Lemmas.BothStart := by
  certify by_induction

-- three step cases, at most two searches at once
set_option tamalean.certifyStats true in
set_option tamalean.threads 1 in
/--
info: certify: plan of 12 nodes, 3 leaves, all by a reflected closer: syntactic ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: plan of 11 nodes, 2 leaves, all by a reflected closer: syntactic ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: plan of 12 nodes, 3 leaves, all by a reflected closer: syntactic ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : ModuloTheory.Holds registry.withDestructorConstructions
    (.and startsA (.and startsB startsA)) := by
  certify by_induction

set_option tamalean.certifyStats true in
set_option tamalean.threads 2 in
/--
info: certify: plan of 12 nodes, 3 leaves, all by a reflected closer: syntactic ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: plan of 11 nodes, 2 leaves, all by a reflected closer: syntactic ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: plan of 12 nodes, 3 leaves, all by a reflected closer: syntactic ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : ModuloTheory.Holds registry.withDestructorConstructions
    (.and startsA (.and startsB startsA)) := by
  certify by_induction

-- over every trace
set_option tamalean.certifyStats true in
set_option tamalean.threads 1 in
/--
info: certify_all_traces: plan of 12 nodes, 3 leaves, all by a reflected closer: syntactic ×3, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify_all_traces: plan of 11 nodes, 2 leaves, all by a reflected closer: syntactic ×2, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : Lemmas.BothStart := by
  certify_all_traces by_induction

set_option tamalean.certifyStats true in
set_option tamalean.threads 0 in
/--
info: certify_all_traces: plan of 12 nodes, 3 leaves, all by a reflected closer: syntactic ×3, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify_all_traces: plan of 11 nodes, 2 leaves, all by a reflected closer: syntactic ×2, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : Lemmas.BothStart := by
  certify_all_traces by_induction

/-! ## Conjuncts: the same plans with one search after the other and at once -/

set_option tamalean.certifyStats true in
set_option tamalean.threads 1 in
/--
info: certify: plan of 2 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: chainUnique 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: plan of 3 nodes, 1 leaf, by a reflected closer: timeGuardClash ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 1, solvePremise 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : Lemmas.Ordered := by
  certify

set_option tamalean.certifyStats true in
set_option tamalean.threads 0 in
/--
info: certify: plan of 2 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: chainUnique 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: plan of 3 nodes, 1 leaf, by a reflected closer: timeGuardClash ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 1, solvePremise 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : Lemmas.Ordered := by
  certify

-- three conjuncts, at most two searches at once, over every trace
set_option tamalean.certifyStats true in
set_option tamalean.threads 1 in
/--
info: certify_all_traces: plan of 2 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: chainUnique 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify_all_traces: plan of 2 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: chainUnique 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify_all_traces: plan of 2 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: chainUnique 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : ModuloTheory.Holds registry.withDestructorConstructions
    (.and startsOnce (.and startsOnce startsOnce)) := by
  certify_all_traces

set_option tamalean.certifyStats true in
set_option tamalean.threads 2 in
/--
info: certify_all_traces: plan of 2 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: chainUnique 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify_all_traces: plan of 2 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: chainUnique 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify_all_traces: plan of 2 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: chainUnique 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : ModuloTheory.Holds registry.withDestructorConstructions
    (.and startsOnce (.and startsOnce startsOnce)) := by
  certify_all_traces

/-! ## A failing part: the first error in the parts' order -/

-- the first conjunct is out of fuel
/--
error: certify: conjunct 1 of 2:
certify: out of fuel
-/
#guard_msgs (substring := true) in
set_option tamalean.threads 1 in
example : Lemmas.BothStart := by
  certify

/--
error: certify: conjunct 1 of 2:
certify: out of fuel
-/
#guard_msgs (substring := true) in
set_option tamalean.threads 0 in
example : Lemmas.BothStart := by
  certify

-- the second conjunct is out of fuel; the first is proved
/--
info: certify: plan of 2 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: chainUnique 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
error: certify: conjunct 2 of 2:
certify: out of fuel: this path used up the fuel bound of 26 proof steps
-/
#guard_msgs (substring := true) in
set_option tamalean.certifyStats true in
set_option tamalean.threads 1 in
example : ModuloTheory.Holds registry.withDestructorConstructions (.and startsOnce startsA) := by
  certify

/--
info: certify: plan of 2 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: chainUnique 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
error: certify: conjunct 2 of 2:
certify: out of fuel: this path used up the fuel bound of 26 proof steps
-/
#guard_msgs (substring := true) in
set_option tamalean.certifyStats true in
set_option tamalean.threads 0 in
example : ModuloTheory.Holds registry.withDestructorConstructions (.and startsOnce startsA) := by
  certify

-- the second conjunct's entry is refused before any search: a formula about `KU`
/--
error: certify: conjunct 2 of 2:
certify: this lemma is stated against the full attacker, which also applies destructors (`registry.withDestructorConstructions`), and the bridge to the registry's attacker, where `certify` works, does not apply to it: its formula mentions `KU`.
-/
#guard_msgs (substring := true) in
set_option tamalean.threads 1 in
example : ModuloTheory.Holds registry.withDestructorConstructions (.and startsOnce knows) := by
  certify

/--
error: certify: conjunct 2 of 2:
certify: this lemma is stated against the full attacker, which also applies destructors (`registry.withDestructorConstructions`), and the bridge to the registry's attacker, where `certify` works, does not apply to it: its formula mentions `KU`.
-/
#guard_msgs (substring := true) in
set_option tamalean.threads 0 in
example : ModuloTheory.Holds registry.withDestructorConstructions (.and startsOnce knows) := by
  certify

-- the second conjunct's entry is refused before any search, and the first is out of fuel: the
-- first conjunct's error is reported, as when the second is never entered
/--
error: certify: conjunct 1 of 2:
certify: out of fuel: this path used up the fuel bound of 26 proof steps
-/
#guard_msgs (substring := true) in
set_option tamalean.threads 1 in
example : ModuloTheory.Holds registry.withDestructorConstructions (.and startsA knows) := by
  certify

/--
error: certify: conjunct 1 of 2:
certify: out of fuel: this path used up the fuel bound of 26 proof steps
-/
#guard_msgs (substring := true) in
set_option tamalean.threads 0 in
example : ModuloTheory.Holds registry.withDestructorConstructions (.and startsA knows) := by
  certify

/-- A false lemma: the first hand-over forth has no hand-over back before it. -/
abbrev backBefore : TraceFormula protocolSig :=
  tamarinFormula All x #i. LoopA(x) @ #i ==> Ex #j. LoopB(x) @ #j & #j < #i

-- by induction, the second step case is false: its search reports an attack, after the first is
-- proved
/--
info: certify: plan of 23 nodes, 5 leaves, all by a reflected closer: syntactic ×5, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 4, openExistsFormula 4, solvePremise 4, decomposeFormula 2, solveAction 2, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
error: certify by_induction: step case 2 of 2:
certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (3 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. start: [Fr(~0)] --[Start(~0)]-> [A(~0)]
  2. ab: [A(~0)] --[LoopA(~0)]-> [B(~0)]
-/
#guard_msgs in
set_option tamalean.certifyStats true in
set_option tamalean.threads 1 in
example : ModuloTheory.Holds registry.withDestructorConstructions (.and startsA backBefore) := by
  certify by_induction

/--
info: certify: plan of 23 nodes, 5 leaves, all by a reflected closer: syntactic ×5, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 4, openExistsFormula 4, solvePremise 4, decomposeFormula 2, solveAction 2, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
error: certify by_induction: step case 2 of 2:
certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (3 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. start: [Fr(~0)] --[Start(~0)]-> [A(~0)]
  2. ab: [A(~0)] --[LoopA(~0)]-> [B(~0)]
-/
#guard_msgs in
set_option tamalean.certifyStats true in
set_option tamalean.threads 0 in
example : ModuloTheory.Holds registry.withDestructorConstructions (.and startsA backBefore) := by
  certify by_induction

-- the first step case is false, and the second is proved
/--
error: certify by_induction: step case 1 of 2:
certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (3 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. start: [Fr(~0)] --[Start(~0)]-> [A(~0)]
  2. ab: [A(~0)] --[LoopA(~0)]-> [B(~0)]
-/
#guard_msgs in
set_option tamalean.certifyStats true in
set_option tamalean.threads 1 in
example : ModuloTheory.Holds registry.withDestructorConstructions (.and backBefore startsA) := by
  certify by_induction

/--
error: certify by_induction: step case 1 of 2:
certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (3 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. start: [Fr(~0)] --[Start(~0)]-> [A(~0)]
  2. ab: [A(~0)] --[LoopA(~0)]-> [B(~0)]
-/
#guard_msgs in
set_option tamalean.certifyStats true in
set_option tamalean.threads 0 in
example : ModuloTheory.Holds registry.withDestructorConstructions (.and backBefore startsA) := by
  certify by_induction

/-! ## The cases of a move as tasks: the same plans, the same attack, the same failure

With `tamalean.searchThreads` above `1` the search explores the later cases of a move as a task while
it explores the first (`goUntilTreeCases`), here at every depth (`tamalean.searchTaskDepth`); it
takes the results in the cases' order, so the plans, the attack and the failure are those pinned
above for one search after the other. -/

set_option tamalean.certifyTrace true in
set_option tamalean.searchThreads 4 in
set_option tamalean.searchTaskDepth 100 in
/--
info: certify: the plan in Tamarin's proof syntax:
[instantiate]
solve( LoopA( ?0 ) @ #0 )
solve( (φ)  ∥ (ψ) )
  case 1/2 
    [splitNotBefore]
    [substituteSlot]
    solve( A( ?0 ) ▶0 #2 )
      case 1/2 start+fr
        by contradiction
      case 2/2 ba
        [instantiate]
        [openExistsFormula]
        by contradiction
  case 2/2 
    [openExistsFormula]
    by contradiction
---
info: certify: the plan in Tamarin's proof syntax:
[instantiate]
solve( LoopB( ?0 ) @ #0 )
solve( (φ)  ∥ (ψ) )
  case 1/2 
    [splitNotBefore]
    [substituteSlot]
    solve( B( ?0 ) ▶0 #2 )
    [instantiate]
    [openExistsFormula]
    by contradiction
  case 2/2 
    [openExistsFormula]
    by contradiction
-/
#guard_msgs (whitespace := lax) in
example : Lemmas.BothStart := by
  certify by_induction

/--
info: certify: plan of 23 nodes, 5 leaves, all by a reflected closer: syntactic ×5, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 4, openExistsFormula 4, solvePremise 4, decomposeFormula 2, solveAction 2, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
error: certify by_induction: step case 2 of 2:
certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (3 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. start: [Fr(~0)] --[Start(~0)]-> [A(~0)]
  2. ab: [A(~0)] --[LoopA(~0)]-> [B(~0)]
-/
#guard_msgs in
set_option tamalean.certifyStats true in
set_option tamalean.searchThreads 4 in
set_option tamalean.searchTaskDepth 100 in
example : ModuloTheory.Holds registry.withDestructorConstructions (.and startsA backBefore) := by
  certify by_induction

/--
info: certify: plan of 2 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: chainUnique 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
error: certify: conjunct 2 of 2:
certify: out of fuel: this path used up the fuel bound of 26 proof steps
-/
#guard_msgs (substring := true) in
set_option tamalean.certifyStats true in
set_option tamalean.searchThreads 4 in
set_option tamalean.searchTaskDepth 100 in
example : ModuloTheory.Holds registry.withDestructorConstructions (.and startsOnce startsA) := by
  certify

end InductionMutual


end Tamalean.Test.Tactics.ParallelParts
