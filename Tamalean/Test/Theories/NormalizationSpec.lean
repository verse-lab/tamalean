module

public import Tamalean.Core.Theory.NormalizationSpecSound

/-!
# Normalization specifications: the free theory

Modulo the empty theory, equality modulo the equations is syntactic equality
(`Tamalean/Core/Theory/NormalizationSpecSound.lean`).
-/

@[expose] public section

namespace Tamalean.Test.Theories.NormalizationSpec

open Tamalean.Core Tamalean.Core.Normalization
variable {TSig : GTermSignature}

/-- Modulo the empty theory, `≈` is `=`. -/
example (s t : GTerm TSig) : EquationalEq ([] : Equations TSig) s t ↔ s = t := by
  have h := isNormalizingFor (cert_free (TSig := TSig)) s t
  simpa [norm_freeNorm] using h

end Tamalean.Test.Theories.NormalizationSpec
