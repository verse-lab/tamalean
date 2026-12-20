module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The contradiction to injective fact instances, on a loop that keeps the first argument

`spthy/injective_loop.spthy` has a state `St(id, x)` that `Create` makes from `Fr(~id)` and `Next`
renews while keeping its first argument, `[ St(id, x), Fr(~v) ] --> [ St(id, ~v) ]`, and `Use`
consumes.  Tamarin's analysis finds `St` injective (`simpleInjectiveFactInstances`,
`lib/theory/src/Theory/Tools/InjectiveFactInstances.hs:81`): no state holds two instances of one
first argument.  An edge that carries `St(id, ~v)` from the `Next` at `#i` to the step at `#k`
leaves no step with an `St(id, …)` between them: Tamarin's contradiction to injective fact
instances (`nonInjectiveFactInstances`, `Contradictions.hs:185`), which closes `no_next_between`
in its proof, and the orderings its simplifier adds (`Simplify.hs:687`), which close
`no_use_between`.  Without the analysis Tamarin 1.12 does not end on either lemma.

Here the checker's step is `injectiveEdge`, which reads the analysis on the registry
(`injectiveFactB`), and the search proposes it in its closing test (`injectiveEdges`).  The loop
is no lineage chain (its producers consume `Fr` and `St`), so the lineage collisions cannot say
this.  The search ranks its goals as Tamarin's default does (`tamarinSmart`), and the plans follow
Tamarin's proofs: the sources of `St` at the middle step, then at the last one, where the edge
from the `Next` at `#0` (`freshUnique` merges the two `Next` steps that take `~v`) and the middle
step give `injectiveEdge`, every case of which the order refutes (`cyclicOrder`).  On main, with
the same ranking, neither lemma is proved (out of fuel at 26, chasing `St` back through `Next`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/injective_loop.spthy"

namespace InjectiveLoop

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

-- `St` is the registry's one injective fact, by Tamarin's check
#guard (injectiveFactSyms registry).length == 1

theorem no_use_between : Lemmas.no_use_between := by
  certify ranked_by (.tamarinSmart registry)

theorem no_next_between : Lemmas.no_next_between := by
  certify ranked_by (.tamarinSmart registry)

/--
info: 'Tamalean.Test.Spthy.InjectiveLoop.no_next_between' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_next_between

set_option tamalean.certifyStats true in
set_option tamalean.certifyTrace true in
/--
info: certify: plan of 11 nodes, 4 leaves, all by a reflected closer: sortConflict ×1, cyclicOrder ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: substituteSlot 4, solveAction 3, solvePremise 3, substitute 3, freshUnique 2, injectiveEdge 2, nodeEq 2; 1 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: the plan in Tamarin's proof syntax:
solve( Use( ?0, ?3 ) @ #2 )
solve( Use( ?0, ?2 ) @ #1 )
solve( Next( ?0, ?1, ?2 ) @ #0 )
solve( St( ?0, ?3 ) ▶0 #2 )
  case 1/2 Create+fr
    [substitute]
    solve( St( ~?0, ~?2 ) ▶0 #1 )
      case 1/2 Create+fr
        by contradiction
      case 2/2 Next+fr
        [freshUnique]
        [nodeEq]
        [substitute]
        [substituteSlot]
        [substituteSlot]
        [injectiveEdge]
          case 1/3 
            by contradiction
          case 2/3 
            by contradiction
          case 3/3 
            by contradiction
  case 2/2 Next+fr
    solve( St( ?0, ~?2 ) ▶0 #1 )
      case 1/2 Create+fr
        by contradiction
      case 2/2 Next+fr
        [freshUnique]
        [nodeEq]
        [substitute]
        [substituteSlot]
        [substituteSlot]
        [injectiveEdge]
          case 1/3 
            by contradiction
          case 2/3 
            by contradiction
          case 3/3 
            by contradiction
-/
#guard_msgs in
example : Lemmas.no_use_between := by
  certify ranked_by (.tamarinSmart registry)

set_option tamalean.certifyStats true in
set_option tamalean.certifyTrace true in
/--
info: certify: plan of 12 nodes, 5 leaves, all by a reflected closer: sortConflict ×1, cyclicOrder ×4, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: substituteSlot 4, solveAction 3, solvePremise 3, substitute 3, freshUnique 2, injectiveEdge 2, nodeEq 2; 1 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: the plan in Tamarin's proof syntax:
solve( Next( ?0, ?4, ?5 ) @ #2 )
solve( Next( ?0, ?2, ?3 ) @ #1 )
solve( Next( ?0, ?1, ?2 ) @ #0 )
solve( St( ?0, ?4 ) ▶0 #2 )
  case 1/2 Create+fr
    [substitute]
    solve( St( ~?0, ~?2 ) ▶0 #1 )
      case 1/2 Create+fr
        by contradiction
      case 2/2 Next+fr
        [freshUnique]
        [nodeEq]
        [substitute]
        [substituteSlot]
        [substituteSlot]
        [injectiveEdge]
          case 1/4 
            by contradiction
          case 2/4 
            by contradiction
          case 3/4 
            by contradiction
          case 4/4 
            by contradiction
  case 2/2 Next+fr
    solve( St( ?0, ~?2 ) ▶0 #1 )
      case 1/2 Create+fr
        by contradiction
      case 2/2 Next+fr
        [freshUnique]
        [nodeEq]
        [substitute]
        [substituteSlot]
        [substituteSlot]
        [injectiveEdge]
          case 1/4 
            by contradiction
          case 2/4 
            by contradiction
          case 3/4 
            by contradiction
          case 4/4 
            by contradiction
-/
#guard_msgs in
example : Lemmas.no_next_between := by
  certify ranked_by (.tamarinSmart registry)

end InjectiveLoop

end Tamalean.Test.Spthy
