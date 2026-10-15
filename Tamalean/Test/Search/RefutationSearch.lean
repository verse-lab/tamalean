import Tamalean.Engine.Search.RefutationSearch
import Tamalean.Examples.Minimal.MinimalPSK

/-!
# The plan search: its leaf test, and its collisions of fresh values

* **Tripwires**: the leaf test of the plan search (`Tamalean/Engine/Search/RefutationSearch.lean`)
  is the checker's closer on the context's expansion (`readCtx`), definitionally, with the closer
  for a step that takes one fresh name twice on the context itself.
* **Collisions of fresh values**, on small contexts over MinimalPSK's registry: two steps that
  consume one fresh name are identified before any other move, also when the context's equations
  give the name two metavariables (the fresh premise is restated first); and what the search
  reads off a merge: the renaming of the younger step's parameters, and the facts that are
  copies under it, which it does not chase.  `Tamalean/Test/Search/AttackExtraction.lean` has
  the two searches whose leaves these moves make into traces.
-/

namespace Tamalean.Test.Search.RefutationSearch

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Search
variable {Sig : GProtocolSignature}

/-- **Tripwire.**  `leafCloses` is `checkCloserT` written out (calling `checkCloserT` itself
from the interpreted search measured 14% slower on MinimalPSK), on the context's expansion
(`readCtx`), and the sort and the group conflicts, which no reflected closer reads and Lean's
automation closes (`sortConflict`, `groupConflict`), and, on the context itself, whose nodes it
reads, the reflected closer for a step that takes one fresh name twice (`freshTwiceClash`); if the
checker's closer changes, this stops being `rfl`. -/
example (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    leafCloses registry ctx =
      (Checker.checkCloserT registry (readCtx ctx) .contra || sortConflict registry (readCtx ctx)
        || groupConflict registry (readCtx ctx) || Checker.freshTwiceClash registry ctx) :=
  rfl

/-- The leaf test of `goGreedyMin` is the closer of the checker over non-redundant traces, the
sort and the group conflicts, and the step that takes one fresh name twice: the leaf closer on
the context's expansion, and a forbidden pattern and the last on the context itself, whose nodes
they may read. -/
example (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    (leafCloses registry ctx || patternCloses D ctx) =
      (Checker.checkCloserR registry D ctx || sortConflict registry (readCtx ctx)
        || groupConflict registry (readCtx ctx) || Checker.freshTwiceClash registry ctx) := by
  simp only [leafCloses, patternCloses, Checker.checkCloserR, Checker.checkCloserT, readCtx]
  cases sortConflict registry ctx.expand <;> cases groupConflict registry ctx.expand <;>
    cases Checker.freshTwiceClash registry ctx <;> simp

/-! ## Collisions of fresh values -/

section Collisions

open Tamalean.Examples.Minimal.MinimalPSK

private abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- The tags of the moves the search accepts at `ctx`, with the number of cases each leaves. -/
private def accepted (ctx : Ctx S) : List (String × Nat) :=
  (acceptedMoves registry [] {} ctx {}).map fun (r, cs) => (reductionTag r, cs.length)

/-- The context after the search's first accepted move at `ctx`, which leaves one case. -/
private def step (ctx : Ctx S) : Ctx S :=
  match acceptedMoves registry [] {} ctx {} with
  | (_, [c]) :: _ => c.2
  | _ => ctx

/-- Two steps consume `Fr(?0)`: one collision is pending, `freshUnique` is the one move, alone,
and after it none is. -/
private def twoConsumers : Ctx S := [.frPremise (mv 0) ⟨1⟩, .frPremise (mv 0) ⟨0⟩]

#guard (pendingFresh registry twoConsumers).length == 1
#guard accepted twoConsumers == [("freshUnique", 1)]
#guard (step twoConsumers).contains (Constraint.eqIdx ⟨0⟩ ⟨1⟩)
#guard (pendingFresh registry (step twoConsumers)).isEmpty
#guard accepted (step twoConsumers) == []

/-- The two steps consume `Fr(?1)` and `Fr(?0)`, and the context has `?1 = ?0`: the names are
compared after the context's definitions are substituted, so the collision is pending.  The
checker's `freshUnique` compares the recorded patterns under this carrier, so the premise on `?1`
is restated under `?0` first (`splitEq`, whose case `?1 ≠ ?0` the checker closes), and then the
steps are identified. -/
private def renamed : Ctx S :=
  [.frPremise (mv 1) ⟨1⟩, .frPremise (mv 0) ⟨0⟩, Constraint.eqTerm (mv 1) (mv 0)]

#guard (pendingFresh registry renamed).map (·.1) == [mv 0]
#guard accepted renamed == [("splitEq", 1)]
#guard (step renamed).contains (.frPremise (mv 0) ⟨1⟩)
#guard accepted (step renamed) == [("freshUnique", 1)]
#guard (step (step renamed)).contains (Constraint.eqIdx ⟨0⟩ ⟨1⟩)
#guard accepted (step (step renamed)) == []

/-- The equation the other way round: the split's case `?1 ≠ ?0` is no longer the negation of a
constraint of the context, and the leaf closer closes it, so the move leaves two cases. -/
private def renamedBack : Ctx S :=
  [.frPremise (mv 1) ⟨1⟩, .frPremise (mv 0) ⟨0⟩, Constraint.eqTerm (mv 0) (mv 1)]

#guard accepted renamedBack == [("splitEq", 2)]

/-! Both moves cost no fuel; a `splitEq` on metavariables the context does not equate does. -/
#guard ({} : Memo S).freeStep registry renamed (.freshUnique (mv 0))
#guard ({} : Memo S).freeStep registry renamed (.splitEq ⟨1⟩ ⟨0⟩)
#guard !({} : Memo S).freeStep registry twoConsumers (.splitEq ⟨1⟩ ⟨0⟩)

/-- Two `registerPsk` steps identified (`#4 = #10`), nodes whose key the `fr` step at `#2`
generates, with their conclusions: the conclusions are equated (`conclusionEq`), and from then
on the search reads the younger step's agents `?7`, `?5` as the older step's `?0`, `?2`. -/
private def merged : Ctx S :=
  [Constraint.eqIdx ⟨4⟩ ⟨10⟩, .node ⟨10⟩ ⟨registerPsk, [mv 3, mv 7, mv 5]⟩,
   .node ⟨4⟩ ⟨registerPsk, [mv 3, mv 0, mv 2]⟩, .node ⟨2⟩ ⟨AttackerRules.fr S, [mv 3]⟩,
   .edge ⟨2⟩ 0 ⟨10⟩ 0, .edge ⟨2⟩ 0 ⟨4⟩ 0]

#guard accepted merged == [("conclusionEq", 1)]
#guard mergeRenaming registry merged == []
#guard mergeRenaming registry (step merged) == [(⟨5⟩, ⟨2⟩), (⟨7⟩, ⟨0⟩)]
-- once the equations are there, the conclusions are equated, and no move is left
#guard accepted (step merged) == []

/-! A fact that is another fact of the context under a younger name is no premise to chase:
`KU(?7)` is `KU(?0)`, and `KU(?5)`, whose twin `KU(?2)` the context does not have, stays. -/
#guard (openPremises registry (.factInState (.KU (mv 7)) ⟨12⟩ :: .factInState (.KU (mv 5)) ⟨11⟩ ::
    .factInState (.KU (mv 0)) ⟨3⟩ :: step merged)).map (·.1) == [.KU (mv 5), .KU (mv 0)]

/-! No fact is renamed along the two names of a merged step's parameter. -/
#guard (rewriteFactMoves (.factInState (.KU (mv 7)) ⟨12⟩ :: step merged)
    (ρ := mergeRenaming registry (step merged))).isEmpty
#guard (rewriteFactMoves (.factInState (.KU (mv 7)) ⟨12⟩ :: step merged)).length == 1

end Collisions

end Tamalean.Test.Search.RefutationSearch
