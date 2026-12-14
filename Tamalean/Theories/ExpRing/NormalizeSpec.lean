module

public import Tamalean.Theories.ExpRing.Steps
import Tamalean.Theories.ExpRing.Polynomial
import Tamalean.Core.Theory.NormalizationSpecSound

@[expose] public section

open Tamalean.Core
open Tamalean.Spec Tamalean.Spec.Syntax

/-!
# The exponent ring, against the specification

`top_cert : NormalizerCert (eqs S) (top S)`: the normalizer of the exponent ring decides equality
modulo the axioms of a commutative ring (`ringNorm_isNormalizingFor`), from the distinctness of the
five symbols alone.  The three conditions:

* `stays_equal` — every step of `top` is an equation of the ring (`top_stays_equal`, `Steps.lean`);
* `output_normal` — `top` returns polynomial normal forms, which are canonical
  (`top_output_normal`, `NormalForm.lean`);
* `equations_agree` — both sides of every equation normalize to polynomial normal forms with the
  same denotation in `MvPolynomial`, and such normal forms are equal (`top_equations_agree`,
  `Polynomial.lean`, imported privately: see there).
-/

namespace Tamalean.Theories.ExpRing

open Tamalean.Spec.Syntax.Theories.ExpRing
open Tamalean.Core.Normalization

variable {TSig : GTermSignature}

section Cert

variable (S : Symbols TSig)

/-- **`top` is a certified normalizing constructor for the exponent ring**: sound and faithful to
AC for `add` and `mult` and the four ring rules, from the distinctness of the five symbols
alone. -/
theorem top_cert : NormalizerCert (eqs S) (top S) where
  equations_agree := top_equations_agree S
  stays_equal := top_stays_equal S
  output_normal := top_output_normal

/-- **Equality of normal forms is equality modulo the ring axioms.** -/
theorem ringNorm_isNormalizingFor : IsNormalizingFor (eqs S) (ringNorm S) :=
  isNormalizingFor (top_cert S)

theorem ringNorm_idempotent (t : GTerm TSig) : ringNorm S (ringNorm S t) = ringNorm S t :=
  norm_idempotent (top_cert S).toSoundNormalizer t

end Cert

end Tamalean.Theories.ExpRing
