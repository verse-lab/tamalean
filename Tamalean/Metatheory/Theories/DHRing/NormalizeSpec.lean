module

public import Tamalean.Metatheory.Theories.DHRing.Steps
import Tamalean.Metatheory.Theories.DHRing.Polynomial
import Tamalean.Metatheory.Theory.NormalizationSpecSound

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# Exponentiation over the exponent ring, against the specification

`top_cert : NormalizerCert (eqs S) (top S)`: the normalizer decides equality modulo the ring and the
four equations of exponentiation (`dhrNorm_isNormalizingFor`), from the distinctness of the seven
symbols alone.  The three conditions:

* `stays_equal` — every step of `top` is an equation of the theory (`top_stays_equal`,
  `Steps.lean`);
* `output_normal` — `top` sends canonical arguments to a canonical result (`top_output_normal`,
  `NormalForm.lean`);
* `equations_agree` — both sides of every equation normalize alike (`top_equations_agree`,
  `Polynomial.lean`, imported privately: it brings Mathlib's `MvPolynomial` notation).
-/

namespace Tamalean.Metatheory.Theories.DHRing
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHRing

open Tamalean.Spec.Theories.DHModule.DHRing
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

section Cert

variable (S : Symbols TSig)

/-- **`top` is a certified normalizing constructor for exponentiation over the exponent ring**:
sound and faithful to AC for `add` and `mult`, the ring's four rules and the four rules of
exponentiation, from the distinctness of the seven symbols alone. -/
theorem top_cert : NormalizerCert (eqs S) (top S) where
  equations_agree := top_equations_agree S
  stays_equal := top_stays_equal S
  output_normal := top_output_normal S

/-- **Equality of normal forms is equality modulo the theory.** -/
theorem dhrNorm_isNormalizingFor : IsNormalizingFor (eqs S) (dhrNorm S) :=
  isNormalizingFor (top_cert S)

theorem dhrNorm_idempotent (t : GTerm TSig) : dhrNorm S (dhrNorm S t) = dhrNorm S t :=
  norm_idempotent (top_cert S).toSoundNormalizer t

end Cert

end Tamalean.Metatheory.Theories.DHRing
