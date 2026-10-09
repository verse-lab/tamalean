import Tamalean.Engine.Syntax.Term

/-!
# The variants of Diffie–Hellman exponentiation, as a law of a normalizer

Tamarin's `diffie-hellman` theory normalizes an exponentiation `exp(b, e)` of two normal forms
in one of five ways, which are the cases of its variants of `exp` together with the normal-form
condition (`DHGroup.canon_expTop`):

1. the exponent is `one`: `exp(b, one) = b`;
2. the base is `DH-neutral`: `exp(DH-neutral, e) = DH-neutral`;
3. the base is itself an exponentiation `exp(b', e')`, and the product `e'·e` of the two
   exponents is `one`: the tower collapses to `b'`;
4. the base is an exponentiation `exp(b', e')`, and `e'·e` is not `one`: the result is
   `exp(b', e'·e)`, a normal form;
5. otherwise `exp(b, e)` is a normal form itself.

`ExpVariants nrm S` states this of a normalizer `nrm` at the symbols `S` (`ExpSymbols`).  The plan
checker splits an equation whose side is an exponentiation on the five cases
(`Reduction.expVariants`).  The carrier records the symbols when it has the law
(`GTheory.expSyms`); a carrier over Tamarin's DH theory has it
(`Tamalean.Theories.DHGroup.rtheory`, through every layer the frontend puts on it).

Only the normalizer is mentioned: no definition of the DH group is needed to state the law, so
it sits in the engine, below the carrier.
-/

namespace Tamalean.Core

variable {TSig : GTermSignature}

/-- The symbols of Diffie–Hellman exponentiation: `exp`, the product of exponents `mult`, its
unit `one`, and the absorbing base `DH-neutral`. -/
structure ExpSymbols (TSig : GTermSignature) where
  /-- exponentiation, binary -/
  exp : TSig.FunSym
  /-- the product of exponents, binary -/
  mult : TSig.FunSym
  /-- the unit of `mult`, 0-ary -/
  one : TSig.FunSym
  /-- `DH-neutral`, the absorbing base, 0-ary -/
  neutral : TSig.FunSym

namespace ExpSymbols

/-- `exp(b, e)`. -/
abbrev expT (S : ExpSymbols TSig) (b e : GTerm TSig) : GTerm TSig := .func S.exp [b, e]

/-- `mult(a, b)`. -/
abbrev multT (S : ExpSymbols TSig) (a b : GTerm TSig) : GTerm TSig := .func S.mult [a, b]

/-- `one`. -/
abbrev oneT (S : ExpSymbols TSig) : GTerm TSig := .func S.one []

/-- `DH-neutral`. -/
abbrev neutralT (S : ExpSymbols TSig) : GTerm TSig := .func S.neutral []

end ExpSymbols

/-- **The five cases of exponentiation**, at two normal forms `b` and `e`: the value of
`nrm (exp(b, e))` in each, as Tamarin's variants of `exp` with the normal-form condition give it
(see the module documentation). -/
def ExpCases (nrm : GTerm TSig → GTerm TSig) (S : ExpSymbols TSig) (b e : GTerm TSig) : Prop :=
  (e = S.oneT ∧ nrm (S.expT b e) = b) ∨
  (b = S.neutralT ∧ nrm (S.expT b e) = b) ∨
  (∃ b' e', b = S.expT b' e' ∧ nrm b' = b' ∧ nrm e' = e' ∧
    ((nrm (S.multT e' e) = S.oneT ∧ nrm (S.expT b e) = b') ∨
     (nrm (S.expT b' (nrm (S.multT e' e))) = S.expT b' (nrm (S.multT e' e)) ∧
      nrm (S.expT b e) = S.expT b' (nrm (S.multT e' e))))) ∨
  nrm (S.expT b e) = S.expT b e

/-- **The law of exponentiation's variants** for the normalizer `nrm` at the symbols `S`:
`exp(b, e)` of two normal forms normalizes by one of the five cases (`ExpCases`). -/
structure ExpVariants (nrm : GTerm TSig → GTerm TSig) (S : ExpSymbols TSig) : Prop where
  cases : ∀ b e, nrm b = b → nrm e = e → ExpCases nrm S b e

end Tamalean.Core
