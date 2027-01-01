module

public import Tamalean.Engine.Search.Driver
public import Tamalean.Examples.Minimal.MinimalPSK
meta import Tamalean.Engine.Search.Driver
meta import Tamalean.Examples.Minimal.MinimalPSK

/-!
# The plan search: its leaf test, and its collisions of fresh values

* **Tripwires**: the leaf test of the plan search (`Tamalean/Engine/Search/RefutationSearch.lean`)
  is the checker's closer on the context's expansion (`readCtx`), definitionally, with the closer
  for a fresh name taken twice on the context itself.
* **Collisions of fresh values**, on small contexts over MinimalPSK's registry: two steps that
  consume one fresh name are identified before any other move, also when the context's equations
  give the name two metavariables (the search substitutes the equation first); and what the search
  reads off a merge: the renaming of the younger step's parameters, and the facts that are
  copies under it, which it does not chase.  `Tamalean/Test/Search/AttackExtraction.lean` has
  the two searches whose leaves these moves make into traces.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Search.RefutationSearch

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Tripwire.**  `leafCloses` is `checkCloserT` written out (calling `checkCloserT` itself
from the interpreted search measured slower on MinimalPSK), on the context, and the sort,
group and atom conflicts on its expansion (`readCtx`), which no reflected closer reads and Lean's
automation closes (`sortConflict`, `groupConflict`, `atomConflict`), the reflected closer on a
sorted application with a table (`variantSortClash`) and on a name a sum keeps
(`sumAtomClash`), and, on the context itself, whose nodes it
reads, the reflected closer for a fresh name taken twice (`freshTwiceClash`), and, with the
nodes, the reflected closer for a step after the last position (`lastClash`); if
the checker's closer changes, this stops being `rfl`.  The search reads the syntactic closer with
its tests over the parts of the context they read (`closerFast`), equal to the checker's
(`leafCloses_eq`). -/
example (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) :
    leafCloses registry ctx =
      (Checker.checkCloserT registry ctx .contra || sortConflict registry (readCtx ctx)
        || Checker.variantSortClash registry (readCtx ctx)
        || groupConflict registry (readCtx ctx) || Checker.atomConflict registry (readCtx ctx)
        || Checker.sumAtomClash registry (readCtx ctx)
        || Checker.freshTwiceClash registry ctx || Checker.lastClash ctx.sourceView) :=
  (leafCloses_eq registry ctx).trans rfl

/-- The leaf test of `synthPlanE` is the closer of the checker over non-redundant traces, the
sort, group and atom conflicts, a name a sum keeps, the fresh name taken twice, and the step after the last position: the leaf closer on
the context's expansion, and a forbidden pattern and the last on the context itself, whose nodes
they may read. -/
example (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) :
    (leafCloses registry ctx || patternCloses D ctx) =
      (Checker.checkCloserR registry D ctx || sortConflict registry (readCtx ctx)
        || Checker.variantSortClash registry (readCtx ctx)
        || groupConflict registry (readCtx ctx) || Checker.atomConflict registry (readCtx ctx)
        || Checker.sumAtomClash registry (readCtx ctx)
        || Checker.freshTwiceClash registry ctx || Checker.lastClash ctx.sourceView) := by
  simp only [leafCloses_eq, patternCloses, Checker.checkCloserR, Checker.checkCloserT, readCtx]
  cases sortConflict registry ctx.expand <;> cases Checker.variantSortClash registry ctx.expand <;>
    cases groupConflict registry ctx.expand <;> cases Checker.atomConflict registry ctx.expand <;>
    cases Checker.sumAtomClash registry ctx.expand <;>
    cases Checker.freshTwiceClash registry ctx <;> cases Checker.lastClash ctx.sourceView <;> simp

/-! ## Collisions of fresh values -/

section Collisions

open Tamalean.Examples.Minimal.MinimalPSK

abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- The search's data here: without eager substitution, for measurements, so that the tests
below see what the search does without it; with it, as the search runs for every model, the
search substitutes an equation first. -/
private def restating : CriteriaData S := { eagerSubstitution := false }

/-- The tags of the moves the search accepts at `ctx` with the data `D`, with the number of cases
each leaves. -/
private def accepted (ctx : Ctx S) (D : CriteriaData S := restating) : List (String × Nat) :=
  (acceptedMoves registry D ctx {}).map fun (r, cs) => (reductionTag r, cs.length)

/-- The context after the search's first accepted move at `ctx`, which leaves one case. -/
private def step (ctx : Ctx S) (D : CriteriaData S := restating) : Ctx S :=
  match acceptedMoves registry D ctx {} with
  | (_, [c]) :: _ => c.2
  | _ => ctx

/-- A rule that takes a fresh name: `[Fr x] --> []`. -/
private def takeFr : GLawfulProtocolRule S :=
  ⟨{ name := "takeFr", params := [⟨0⟩], premises := [.Fr (mv 0)], actions := [],
      conclusions := [] }, .protocol, by decide⟩

/-- A step at `#s` that takes the fresh name `?n`. -/
private def takes (n s : Nat) : Constraint S := .node ⟨s⟩ ⟨takeFr, [mv n]⟩

/-- No collision of fresh values is left to take at `ctx`. -/
private def noCollision (ctx : Ctx S) : Bool :=
  !(accepted ctx).any (·.1 == "freshUnique")

/-- Two steps take `Fr(?0)`: one collision is pending, `freshUnique` is the one move, alone,
and after it none is. -/
private def twoConsumers : Ctx S := [takes 0 1, takes 0 0]

#guard (pendingFresh registry twoConsumers).length == 1
#guard accepted twoConsumers == [("freshUnique", 1)]
#guard (step twoConsumers).contains (Constraint.eqIdx ⟨0⟩ ⟨1⟩)
#guard (pendingFresh registry (step twoConsumers)).isEmpty
#guard noCollision (step twoConsumers)

/-- The two steps take `Fr(?1)` and `Fr(?0)`, and the context has `?1 = ?0`: the names are
compared after the context's definitions are substituted, so the collision is pending.  The
checker's `freshUnique` compares the patterns as they stand under this carrier: without eager
substitution the search has no collision to take… -/
private def renamed : Ctx S := [takes 1 1, takes 0 0, Constraint.eqTerm (mv 1) (mv 0)]

#guard (pendingFresh registry renamed).map (·.1) == [mv 0]
#guard noCollision renamed

/-- …nor with the equation the other way round. -/
private def renamedBack : Ctx S := [takes 1 1, takes 0 0, Constraint.eqTerm (mv 0) (mv 1)]

#guard noCollision renamedBack

/-! With eager substitution, as the search runs for every model, it substitutes the equation
first, so that the two premises are one pattern, and then identifies the steps. -/
#guard accepted renamed {} == [("substitute", 1)]
#guard accepted (step renamed {}) {} == [("freshUnique", 1)]
#guard accepted renamedBack {} == [("substitute", 1)]

/-! The collision costs no fuel; a `splitEq` does. -/
#guard ({} : Memo S).freeStep renamed (.freshUnique (mv 0))
#guard !({} : Memo S).freeStep renamed (.splitEq ⟨1⟩ ⟨0⟩)

/-- Two `registerPsk` steps identified (`#4 = #10`), nodes whose key the `fr` step at `#2`
generates: the two nodes are equated parameter by parameter (`nodeEq`), and from then on the
search reads the younger step's agents `?7`, `?5` as the older step's `?0`, `?2`. -/
private def merged : Ctx S :=
  [Constraint.eqIdx ⟨4⟩ ⟨10⟩, .node ⟨10⟩ ⟨registerPsk, [mv 3, mv 7, mv 5]⟩,
   .node ⟨4⟩ ⟨registerPsk, [mv 3, mv 0, mv 2]⟩, .node ⟨2⟩ ⟨TextbookAttacker.fr S, [mv 3]⟩,
   .edge ⟨2⟩ 0 ⟨10⟩ 0, .edge ⟨2⟩ 0 ⟨4⟩ 0]

#guard accepted merged == [("nodeEq", 1)]
#guard mergeRenaming registry merged == []
#guard mergeRenaming registry (step merged) == [(⟨5⟩, ⟨2⟩), (⟨7⟩, ⟨0⟩)]
-- once the equations are there, the nodes are one instance, and no move is left
#guard accepted (step merged) == []
-- with eager substitution, the search then substitutes the younger step's names
#guard accepted (step merged {}) {} == [("substitute", 1)]

/-! A fact that is another fact of the context under a younger name is no premise to chase:
`KU(?7)` is `KU(?0)`, and `KU(?5)`, whose twin `KU(?2)` the context does not have, stays. -/
#guard (openPremises registry (.node ⟨12⟩ ⟨AttackerRules.isend S, [mv 7]⟩ ::
    .node ⟨11⟩ ⟨AttackerRules.isend S, [mv 5]⟩ :: .node ⟨3⟩ ⟨AttackerRules.isend S, [mv 0]⟩ ::
    step merged)).map (·.1) == [.KU (mv 5), .KU (mv 0)]

end Collisions

end Tamalean.Test.Search.RefutationSearch
