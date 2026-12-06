module

public import Tamalean.Core
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The contradiction to injective fact instances

`spthy/injective_state.spthy` has a state `St(~id, x)` that `Create` makes from `Fr(~id)` and
`Renew` renews under a new fresh name, `[ St(~a, x), Fr(~b) ] --> [ St(~b, x) ]`, a rule `Use` that
consumes it, and the lemma that one state is not used at two ordered steps.  Tamarin's analysis
treats `St` as injective (`simpleInjectiveFactInstances`,
`lib/theory/src/Theory/Tools/InjectiveFactInstances.hs:100`: a linear fact that `Renew` both consumes
and concludes, each conclusion with the `Fr` of its first term among the premises), and two uses of
one state at ordered steps are its contradiction (`nonInjectiveFactInstances`,
`lib/theory/src/Theory/Constraint/Solver/Contradictions.hs:171`).

Here `St` is in the registry's injective facts (`injectiveFacts`): both of its producers take the
`Fr` of its first argument, so the lineage search finds a chain from `St(?0, ?x)` to `Fr(?0)`.  The
search solves the two `Use` actions, and the contradiction closes the leaf at once: the two steps
consume instances of `St` with one nonce, so they are one step (`consumerCollide`), against their
order (`cyclicOrder`).  Without the contradiction the search does not prove the lemma: it chases
the sources of `St` back through `Renew` without end (out of fuel at 26).
-/

@[expose] public section

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/injective_state.spthy"

namespace InjectiveState

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Search

-- `St`, at its first argument, is the registry's one injective fact
#guard (injectiveFacts registry).map (fun (_, p, args) => (p, args.length)) == [(0, 2)]

/-- **One state is not used at two ordered steps.** -/
theorem use_once : Lemmas.use_once := by
  certify

/--
info: 'Tamalean.Test.Spthy.InjectiveState.use_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms use_once

-- the plan: the two `Use` steps, then the contradiction to injective fact instances
set_option tamalean.certifyStats true in
set_option tamalean.certifyTrace true in
/--
info: certify: plan of 4 nodes, 1 leaf, by a reflected closer: cyclicOrder ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 2, consumerCollide 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: the plan in Tamarin's proof syntax:
solve( Use( ?0, ?1 ) @ #0 )
solve( Use( ~?0, ?2 ) @ #1 )
[consumerCollide]
by contradiction
-/
#guard_msgs in
example : Lemmas.use_once := by
  certify

end InjectiveState

end Tamalean.Test.Spthy
