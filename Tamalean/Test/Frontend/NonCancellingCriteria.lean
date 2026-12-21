module

public import Tamalean
public import Tamalean.Test.Theories.PerSymbolNonCancelling
meta import Tamalean
meta import Tamalean.Test.Theories.PerSymbolNonCancelling

/-!
# The built-in criteria over a supplied theory that cancels at most to an argument

A model over `MSum` (`Test/Theories/PerSymbolNonCancelling.lean`), an associative and commutative sum
and a kept tag described per symbol, gets the built-in redundancy criteria: its table passes the
non-cancelling check, which the kernel decides, so the frontend gives it the non-cancelling slice
(`Theories.NonCancelling.slice`).  No deconstruction at the theory's symbols is admitted, so the
search drops the chains `KD(x)` → `KD(msum(x, y))` → ….
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.NonCancellingCriteria

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Test.Theories.PerSymbolNonCancelling (MSum.normalized)

tamarin_theory_file "../Spthy/spthy/msum_secret.spthy" with_theories [MSum.normalized]

/-- The frontend gives the model the slice, with its order closure. -/
example : MSumSecret.registrySlices.order.isSome := rfl

/-- The model has the built-in criteria, and the checker's evidence for them. -/
example : HasRedundancyCriteria MSumSecret.registry := inferInstance

example : Refutation.Checker.ReductionEvidenceSound
    (HasRedundancyCriteria.criteria (registry := MSumSecret.registry)) := inferInstance

end Tamalean.Test.Frontend.NonCancellingCriteria
