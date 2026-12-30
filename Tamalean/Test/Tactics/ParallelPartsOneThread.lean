module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The searches of a goal's parts, on a thread pool of one thread

Lean compiles this file with `-j 1` (its library in `lakefile.toml`): Lean's thread pool has one
thread, the one that elaborates the file.  `certify` starts the searches of the step cases as
tasks of the pool and waits for them (`onEachPartSearched`); the wait must let the pool start
another thread, or no search starts and the file does not finish.  The goals are those of
`ParallelParts.lean`, with all the searches at once and with at most two, and the same messages.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Tactics.ParallelPartsOneThread

tamarin_theory_file "../Spthy/spthy/induction_mutual.spthy"

namespace InductionMutual

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation

/-- A hand-over forth follows a start. -/
abbrev startsA : TraceFormula protocolSig :=
  tamarinFormula All x #i. LoopA(x) @ #i ==> Ex #j. Start(x) @ #j

/-- A hand-over back follows a start. -/
abbrev startsB : TraceFormula protocolSig :=
  tamarinFormula All x #i. LoopB(x) @ #i ==> Ex #j. Start(x) @ #j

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
example : ModuloTheory.Holds registry.textbook
    (.and startsA (.and startsB startsA)) := by
  certify by_induction

end InductionMutual

end Tamalean.Test.Tactics.ParallelPartsOneThread
