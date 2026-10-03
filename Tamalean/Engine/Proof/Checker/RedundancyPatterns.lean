import Tamalean.Engine.NonRedundant.GuardedInvariance
import Tamalean.Engine.Normalized.ModuloTheory
import Tamalean.Engine.Normalized.ConstraintLanguage

/-!
# Forbidden patterns: the step shapes

What a forbidden pattern of a criterion on steps reads off a context: the premise and conclusion
patterns it records at a slot (`premisesAt`, `conclusionsAt`), and the step shapes the patterns are
given by (`StepShape`).  The proofs about these definitions are in `RedundancyPatternsSound.lean`.
-/

namespace Tamalean.Core

open Refutation.Checker

variable {Sig : GProtocolSignature} {registry : GRuleRegistry Sig}

namespace ForbiddenPattern

/-- The premise patterns a context records at slot `j` (`premiseAt P j`). -/
def premisesAt (ctx : Ctx Sig) (j : TimeMetaId) : List (GFactPattern Sig) :=
  ctx.filterMap fun c => match c with
    | .premiseAt P j' => if j' = j then some P else none
    | _ => none

/-- The conclusion patterns a context records at slot `j` (`conclusionAt C j`). -/
def conclusionsAt (ctx : Ctx Sig) (j : TimeMetaId) : List (GFactPattern Sig) :=
  ctx.filterMap fun c => match c with
    | .conclusionAt C j' => if j' = j then some C else none
    | _ => none

/-- A shape of steps: a rule, with premise and conclusion patterns. -/
abbrev StepShape (Sig : GProtocolSignature) :=
  GLawfulProtocolRule Sig → List (GFactPattern Sig) → List (GFactPattern Sig) → Bool

end ForbiddenPattern

end Tamalean.Core
