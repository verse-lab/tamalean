import TamaleanEngine.Theory.DestructorLayer
import TamaleanEngine.Theory.Spine
import TamaleanEngine.Theory.NormalizationSpec

/-!
# The subterm freshness law

`NormFreshSubterm`: a fresh atom occurring in the normal form of an application occurs in the normal
form of one of its arguments.  The proofs about these definitions are in `FreshSubtermSound.lean`.
-/

namespace TamaleanCore

open Normalization

variable {TSig : GTermSignature}

/-- **The subterm freshness law.**  A fresh atom occurring in the normal form of an
application occurs in the normal form of one of its arguments: normalization may *expose*
or *move* a fresh atom, never *invent* one.  Generalizes `NormFreshOccurs` from "the result
is `~n`" to "`~n` occurs in the result". -/
def NormFreshSubterm (nrm : GTerm TSig → GTerm TSig) : Prop :=
  ∀ f args n, (GTerm.fresh n).IsSubterm (nrm (.func f args)) →
    ∃ a ∈ args, (GTerm.fresh n).IsSubterm (nrm a)

end TamaleanCore
