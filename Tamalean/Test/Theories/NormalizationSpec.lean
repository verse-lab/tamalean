module

public import Tamalean.Metatheory.Theory.NormalizationSpecSound
import Tamalean.Metatheory

/-!
# Normalization specifications: the free theory

Modulo the empty theory, equality modulo the equations is syntactic equality
(`Tamalean/Metatheory/Theory/NormalizationSpecSound.lean`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.NormalizationSpec

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]

/-- Modulo the empty theory, `≈` is `=`. -/
example (s t : GTerm TSig) : EquationalEq ([] : Equations TSig) s t ↔ s = t := by
  have h := isNormalizingFor (cert_free (TSig := TSig)) s t
  simpa [norm_freeNorm] using h

end Tamalean.Test.Theories.NormalizationSpec
