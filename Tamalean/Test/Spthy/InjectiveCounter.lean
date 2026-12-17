module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Equations and orderings from the monotonic positions of an injective fact

`spthy/injective_counter.spthy` has a counter `C(id, n, k)` that `Start` creates from `Fr(~id)` and
`Inc` counts up, `[ C(id, n, k) ] --> [ C(id, s(n), k) ]`.  Tamarin finds `C` injective, its second
argument strictly increasing and its third constant (`simpleInjectiveFactInstances`,
`lib/theory/src/Theory/Tools/InjectiveFactInstances.hs:42, 166-187`), and proves each lemma in two
steps: its simplifier solves the two `Inc` actions and draws, from the two premises `C(id, …)`,
`#i = #j` where the counters are equal, `#i < #j` where one is inside the other, and `k = l` for
the keys (`simpInjectiveFactEqMon`, `Simplify.hs:539-628`), which the lemma's negation contradicts.
Without the analysis Tamarin 1.12 does not end on any of the three.

Here the checker's step is `injectiveMono`, which reads the position's analysis on the registry
(`injectiveMonotoneB`), and the search proposes it in its closing test (`injectiveMonos`): each plan
solves the two actions and closes by it, as Tamarin's proofs do.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/injective_counter.spthy"

namespace InjectiveCounter

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

-- `C` is the one injective fact; its second argument strictly increases, its third is constant
#guard (injectiveFactSyms registry).length == 1
#guard ((injectiveFactSyms registry).map fun f =>
  (injectiveMonotoneB registry f 1 .strict, injectiveMonotoneB registry f 1 .constant,
    injectiveMonotoneB registry f 2 .constant)) == [(true, false, true)]

set_option tamalean.certifyStats true in
set_option tamalean.certifyTrace true in
/--
info: certify: plan of 4 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 2, injectiveMono 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: the plan in Tamarin's proof syntax:
solve( Inc( ?0, ?1, ?3 ) @ #1 )
solve( Inc( ?0, ?1, ?2 ) @ #0 )
[injectiveMono]
by contradiction
-/
#guard_msgs in
theorem inc_once : Lemmas.inc_once := by
  certify ranked_by (.tamarinSmart registry)

set_option tamalean.certifyStats true in
set_option tamalean.certifyTrace true in
/--
info: certify: plan of 4 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 2, injectiveMono 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: the plan in Tamarin's proof syntax:
solve( Inc( ?0, s(?1), ?3 ) @ #1 )
solve( Inc( ?0, ?1, ?2 ) @ #0 )
[injectiveMono]
by contradiction
-/
#guard_msgs in
theorem inc_order : Lemmas.inc_order := by
  certify ranked_by (.tamarinSmart registry)

set_option tamalean.certifyStats true in
set_option tamalean.certifyTrace true in
/--
info: certify: plan of 4 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 2, injectiveMono 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: the plan in Tamarin's proof syntax:
solve( Inc( ?0, ?2, ?4 ) @ #1 )
solve( Inc( ?0, ?1, ?3 ) @ #0 )
[injectiveMono]
by contradiction
-/
#guard_msgs in
theorem key_kept : Lemmas.key_kept := by
  certify ranked_by (.tamarinSmart registry)

/--
info: 'Tamalean.Test.Spthy.InjectiveCounter.inc_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms inc_order

end InjectiveCounter

end Tamalean.Test.Spthy
