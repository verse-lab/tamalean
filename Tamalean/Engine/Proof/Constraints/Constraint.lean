import Tamalean.Engine.Normalized.ConstraintLanguage
import Tamalean.Engine.Proof.Matching.Unify

/-!
# The ceilings of a refutation context

The first slot and the first term meta a context leaves unused (`ctxSlotCeil`,
`ctxTermCeil`), from which reductions take fresh ones.  The constraints themselves, and what
they mean on a trace, are in `ConstraintLanguage.lean`.

The proofs about these definitions are in `ConstraintSound.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

def ctxSlotCeil (ctx : Ctx Sig) : Nat :=
  (ctx.flatMap (fun c => c.timeMetas.map TimeMetaId.val)).foldr
    (fun v acc => max (v + 1) acc) 0

def ctxTermCeil (ctx : Ctx Sig) : Nat :=
  metaCeil (ctx.flatMap Constraint.termMetas)

end Tamalean.Core.Refutation.Checker
