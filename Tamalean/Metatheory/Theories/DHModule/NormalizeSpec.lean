module

public import Tamalean.Metatheory.Theories.DHModule.Steps
import Tamalean.Metatheory.Theories.DHModule.Polynomial
import Tamalean.Metatheory.Theory.NormalizationSpecSound

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The module, against the specification

`top_cert : NormalizerCert (eqs S) (top S)`: the normalizer decides equality modulo the ring, the
equations of exponentiation and those of the module (`modNorm_isNormalizingFor`), from the
distinctness of the eight symbols alone.  The three conditions:

* `stays_equal` — every step of `top` is an equation of the theory (`top_stays_equal`,
  `Steps.lean`);
* `output_normal` — `top` sends canonical arguments to a canonical result (`top_output_normal`,
  `NormalForm.lean`);
* `equations_agree` — both sides of every equation normalize alike (`top_equations_agree`,
  `Polynomial.lean`, imported privately: it brings Mathlib's `MvPolynomial` notation).
-/

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule

open Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

section Cert

variable (S : Symbols TSig)

/-- **`top` is a certified normalizing constructor for the module**: sound and faithful to AC for
`add`, `mult` and `gmult`, the ring's four rules, the four rules of exponentiation and the module's
three, from the distinctness of the eight symbols alone. -/
theorem top_cert : NormalizerCert (EquationalTheory.equations S) (top S) where
  equations_agree := top_equations_agree S
  stays_equal := top_stays_equal S
  output_normal := top_output_normal S

/-- **Equality of normal forms is equality modulo the theory.** -/
theorem modNorm_isNormalizingFor : IsNormalizingFor (EquationalTheory.equations S) (modNorm S) :=
  isNormalizingFor (top_cert S)

theorem modNorm_idempotent (t : GTerm TSig) : modNorm S (modNorm S t) = modNorm S t :=
  norm_idempotent (top_cert S).toSoundNormalizer t

end Cert

end Tamalean.Metatheory.Theories.DHModule
