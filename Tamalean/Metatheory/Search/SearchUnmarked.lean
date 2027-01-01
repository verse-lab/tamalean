module

import Tamalean.Metatheory.Search.MoveWalk
public import Tamalean.Metatheory.Search.ReachedSound
public import Tamalean.Metatheory.Search.Invariant.Pieces

/-!
# The search marks no construction node irreducible, but in a plan that closes the leaf

A construction node's normal-form condition (`Reduction.constructionNormal`) is a reduction a plan
may take, over the traces the criteria keep, at the symbols their data name
(`CriteriaData.constructionNormal`, `CriteriaData.constructionNormalAC`).  The search takes it only
inside the closing suffix, where the leaf closer closes its one case
(`constructionNormalCandidates`, in `tryCloseSuffixMin`), so no leaf the search reaches has such a
condition from it.  A node that `solveAction` or `solvePremise` inserts at the head of a table's
normal-form pattern has its condition from the insertion (`Checker.withConstructionNormal`), which
is no marking.  This module shows that no move the search takes at a leaf it leaves open is
one (`unm_of_mem_acceptedMoves`): the walk over the search's generators says so of every move
(`acceptedMoves_forall`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace SearchUnmarked

/-- A substitution of a round is no marking. -/
theorem unm_of_roundMove {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply} {ctx : Ctx Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (h : RoundMove registry next ctx m) :
    m.1.marksConstruction = false :=
  (Reduction.checked_of_plain (plain_of_roundMove h)).2

/-- **No move the search takes at a leaf it leaves open marks a construction node irreducible**
(`Reduction.constructionNormal`): no move of a generator is one (`acceptedMoves_forall`).  The
search marks one only in the closing suffix, in a plan that closes the leaf
(`constructionNormalCandidates`). -/
theorem unm_of_mem_acceptedMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ acceptedMoves registry D ctx memo next) :
    m.1.marksConstruction = false :=
  acceptedMoves_forall (fun _ h => (Reduction.checked_of_plain h).2) (fun _ _ h => h.2)
    (fun _ _ _ _ h => h.2) (fun _ _ _ _ h => h.2) (fun _ _ h => h.2) (fun _ _ h => h.2) h

end SearchUnmarked

end Tamalean.Metatheory.Refutation.Search
