import Tamalean.Engine.Search.RefutationSearch

/-!
# The leaves the search reaches

`certify` runs one greedy search (`goGreedyMin`).  At a context it does not close at once (its
leaf test, a forbidden pattern of the criteria, the closing suffix: `searchCloses`), it takes the
first move `acceptedMoves` offers, records it in its path's bookkeeping (`Memo.update`), and goes
to every case of the move, each with the case's supply.  The driver is a `partial def`, so a
proof cannot unfold it, and its fuel and its budget of open leaves cut it short; the steps it
takes are total functions.

`SearchReachable` states those steps as an inductive predicate: the leaves the search reaches
from a context, on any path and whatever its fuel, each as an open leaf records it (`OpenLeaf`:
its supply, its path's bookkeeping, and its path, from which the solved check recovers its
certificate).  The statements on where the search ends, that a solved leaf yields an attack and
that every other leaf it leaves open has a move, are over these leaves
(`Tamalean/Core/Search/Completeness.lean`).  That the driver visits exactly these leaves, up to
its fuel, is not proved: it is the first of the gaps listed there.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **The search closes the leaf at once**: by its leaf test (`leafCloses`), by a forbidden
pattern of the criteria (`patternCloses`), or by the closing suffix (`tryCloseSuffixMin`), the
three tests `goGreedyMin` makes, in this order, before it asks for a move.  `next` is the
supply of `ctx`. -/
def searchCloses (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : Bool :=
  leafCloses registry ctx || patternCloses D ctx ||
    (tryCloseSuffixMin registry refs next ctx D.eagerSubstitution).isSome

/-- **The leaves the search reaches from the context `ctx₀`**, with the sources `refs` and the
criteria's data `D`: the root, with the ceilings of `ctx₀` for its supply, the empty
bookkeeping and no path, as `synthPlanE` starts; and every case of the move the search takes at
a leaf it reaches and does not close at once (`searchCloses`), the head of `acceptedMoves`, with
the case's supply, the bookkeeping updated by the move (`Memo.update`), and the path extended by
the step, the index of the case and the number of cases, as `combineBranches` records them.  The
fuel is not counted: a leaf is reached when some fuel reaches it.  An open leaf's `fuelOut` and
`unexplored` say why the driver stopped there, and nothing below reads them. -/
inductive SearchReachable (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig) : OpenLeaf Sig → Prop where
  /-- The root: the context, its ceilings for its supply, the empty bookkeeping, no path. -/
  | root : SearchReachable registry refs D ctx₀
      { next := Supply.ofCtx ctx₀, ctx := ctx₀, memo := {}, fuelOut := false }
  /-- The case `c`, the `k`-th, of the move `r` the search takes at the leaf `l`. -/
  | step {l : OpenLeaf Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} {k : Nat}
      {c : Supply × Ctx Sig} :
      SearchReachable registry refs D ctx₀ l →
      searchCloses registry refs D l.next l.ctx = false →
      (acceptedMoves registry refs D l.ctx l.memo l.next).head? = some (r, cases) →
      cases[k]? = some c →
      SearchReachable registry refs D ctx₀
        { next := c.1, ctx := c.2, memo := Memo.update registry refs l.ctx l.memo r l.next,
          fuelOut := false, path := l.path ++ [⟨l.next, l.ctx, r, k, cases.length⟩] }

end Tamalean.Core.Refutation.Search
