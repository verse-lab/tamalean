module

public import Tamalean.Metatheory.Theories.ExpRing.Steps
import Tamalean.Metatheory.Theories.ExpRing.Polynomial
import Tamalean.Metatheory.Theory.NormalizationSpecSound

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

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

namespace Tamalean.Metatheory.Theories.ExpRing
open Tamalean.Engine.Theories Tamalean.Engine.Theories.ExpRing

open Tamalean.Spec.Theories.DHModule.ExpRing
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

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

end Tamalean.Metatheory.Theories.ExpRing
