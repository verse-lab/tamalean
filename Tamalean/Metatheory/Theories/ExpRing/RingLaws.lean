module

public import Tamalean.Metatheory.Theories.ExpRing.NormalForm
import Tamalean.Metatheory.Theories.ExpRing.Polynomial

public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The exponent ring: the ring laws of the product on normal forms

The product `rmul` is associative and commutative on polynomial normal forms, with `one` as its
unit and `zero` absorbing, and a product of two non-zero normal forms is not zero: integer
polynomials have no zero divisors.  Each law is an identity of the denotations (`den_rmul`,
`den_one`, `den_zero`), carried back by `den_injective`.

The laws hold for the normal forms of every constructor that computes the ring's operations
(`IsPoly S nm`): a theory built over the ring, such as exponentiation over it, reads them where its
own normal forms meet the ring's product (the tower law).

`Polynomial.lean` is imported privately, as everywhere: its notation must not reach the models.
-/

namespace Tamalean.Metatheory.Theories.ExpRing
open Tamalean.Engine.Theories Tamalean.Engine.Theories.ExpRing

open Tamalean.Spec.Theories.DHModule.ExpRing
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {TSig : GTermSignature} {S : Symbols TSig} {nm : NormConstructor TSig}

theorem rmul_comm {a b : GTerm TSig} (ha : IsPoly S nm a) (hb : IsPoly S nm b) :
    rmul S a b = rmul S b a :=
  den_injective (isPoly_rmul ha hb) (isPoly_rmul hb ha) (by
    rw [den_rmul ha hb, den_rmul hb ha, mul_comm])

theorem rmul_assoc {a b c : GTerm TSig} (ha : IsPoly S nm a) (hb : IsPoly S nm b)
    (hc : IsPoly S nm c) : rmul S (rmul S a b) c = rmul S a (rmul S b c) :=
  den_injective (isPoly_rmul (isPoly_rmul ha hb) hc) (isPoly_rmul ha (isPoly_rmul hb hc)) (by
    rw [den_rmul (isPoly_rmul ha hb) hc, den_rmul ha hb, den_rmul ha (isPoly_rmul hb hc),
      den_rmul hb hc, mul_assoc])

theorem rmul_one_left {a : GTerm TSig} (ha : IsPoly S nm a) : rmul S (.func S.one []) a = a :=
  den_injective (isPoly_rmul isPoly_one ha) ha (by rw [den_rmul isPoly_one ha, den_one, one_mul])

theorem rmul_one_right {a : GTerm TSig} (ha : IsPoly S nm a) : rmul S a (.func S.one []) = a :=
  den_injective (isPoly_rmul ha isPoly_one) ha (by rw [den_rmul ha isPoly_one, den_one, mul_one])

theorem rmul_zero_left {a : GTerm TSig} (ha : IsPoly S nm a) :
    rmul S (.func S.zero []) a = .func S.zero [] :=
  den_injective (isPoly_rmul isPoly_zero ha) isPoly_zero (by
    rw [den_rmul isPoly_zero ha, den_zero, zero_mul])

theorem rmul_zero_right {a : GTerm TSig} (ha : IsPoly S nm a) :
    rmul S a (.func S.zero []) = .func S.zero [] :=
  den_injective (isPoly_rmul ha isPoly_zero) isPoly_zero (by
    rw [den_rmul ha isPoly_zero, den_zero, mul_zero])

/-- **No zero divisors**: a product of two normal forms is `zero` only if one of them is. -/
theorem rmul_eq_zero {a b : GTerm TSig} (ha : IsPoly S nm a) (hb : IsPoly S nm b)
    (h : rmul S a b = .func S.zero []) : a = .func S.zero [] ∨ b = .func S.zero [] := by
  have hd := congrArg (den S) h
  rw [den_rmul ha hb, den_zero] at hd
  rcases mul_eq_zero.mp hd with h' | h'
  · exact Or.inl (den_injective ha isPoly_zero (by rw [h', den_zero]))
  · exact Or.inr (den_injective hb isPoly_zero (by rw [h', den_zero]))

theorem rmul_ne_zero {a b : GTerm TSig} (ha : IsPoly S nm a) (hb : IsPoly S nm b)
    (ha0 : a ≠ .func S.zero []) (hb0 : b ≠ .func S.zero []) : rmul S a b ≠ .func S.zero [] :=
  fun h => (rmul_eq_zero ha hb h).elim ha0 hb0

end Tamalean.Metatheory.Theories.ExpRing
