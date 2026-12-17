module

import Tamalean.Engine.Theory.DestructorLayer
import Tamalean.Engine.Theory.Spine
import Tamalean.Engine.Theory.NormalizationSpec
public import Tamalean.Engine.Syntax.Term

/-!
# The subterm freshness law

`NormFreshSubterm`: a fresh atom occurring in the normal form of an application occurs in the normal
form of one of its arguments.  The proofs about these definitions are in `FreshSubtermSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

open Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

/-- **The subterm freshness law.**  A fresh atom occurring in the normal form of an
application occurs in the normal form of one of its arguments: normalization may *expose*
or *move* a fresh atom, never *invent* one.  Generalizes `NormFreshOccurs` from "the result
is `~n`" to "`~n` occurs in the result". -/
def NormFreshSubterm (nrm : GTerm TSig → GTerm TSig) : Prop :=
  ∀ f args n, (GTerm.fresh n).IsSubterm (nrm (.func f args)) →
    ∃ a ∈ args, (GTerm.fresh n).IsSubterm (nrm a)

end Tamalean.Engine
