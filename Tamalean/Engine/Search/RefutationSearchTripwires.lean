import Tamalean.Engine.Search.RefutationSearch

/-!
# The plan search's leaf test: tripwires

The leaf test of the plan search (`Tamalean/Engine/Search/RefutationSearch.lean`) is the checker's
closer, definitionally.
-/

namespace Tamalean.Engine.Search.RefutationSearchTripwires

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Search
variable {Sig : GProtocolSignature}

/-- **Tripwire.**  `leafCloses` is `checkCloserT` written out (calling `checkCloserT` itself
from the interpreted search measured 14% slower on MinimalPSK); if the checker's closer
changes, this stops being `rfl`. -/
example (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    leafCloses registry ctx = Checker.checkCloserT registry ctx .contra := rfl

/-- The leaf test of `goGreedyMin` is the closer of the checker over non-redundant traces. -/
example (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    (leafCloses registry ctx || patternCloses D ctx) = Checker.checkCloserR registry D ctx := rfl

end Tamalean.Engine.Search.RefutationSearchTripwires
