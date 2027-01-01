module

public import Tamalean
public import Tamalean.Test.Theories.SymbolNormalizerNonCancelling
meta import Tamalean
meta import Tamalean.Test.Theories.SymbolNormalizerNonCancelling

/-!
# The built-in criteria over a supplied theory that cancels at most to an argument

A model over `MSum` (`Test/Theories/SymbolNormalizerNonCancelling.lean`), an associative and
commutative sum and a kept tag described per symbol, gets the built-in redundancy criteria: its
table is one theory, which the kernel finds to cancel at most to an argument, so the frontend
declares the theory's slice (`NonCancelling.slice`) for the registry.  No deconstruction at the
theory's symbols is admitted, so the search drops the chains `KD(x)` → `KD(msum(x, y))` → ….
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.NonCancellingCriteria

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Test.Theories.SymbolNormalizerNonCancelling (MSum.theory)

tamarin_theory_file "../Spthy/spthy/msum_secret.spthy" with_theories [MSum.theory]

/-- The frontend declares the theory's slice for the registry. -/
example : Slice MSumSecret.registry [MSumSecret.registryPairingHead] := MSumSecret.registrySlices

/-- The model has the built-in criteria, and the checker's evidence for them. -/
example : HasRedundancyCriteria MSumSecret.registry := inferInstance

example : Refutation.Checker.ReductionEvidenceSound
    (HasRedundancyCriteria.criteria (registry := MSumSecret.registry)) := inferInstance

end Tamalean.Test.Frontend.NonCancellingCriteria
