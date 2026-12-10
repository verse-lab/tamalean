module

public import Tamalean.Engine.Theory.DHGroupNormalize

@[expose] public section

open Tamalean.Core

/-!
# The exponent ring: `+`, `neg`, `zero`, `*`, `one`

The commutative ring of exponents, with integer coefficients.  Its equations (`eqs S`) are the
axioms of a commutative ring, read as equations (`x y z` are metavariables 0, 1, 2):

    AC of `+`        x + zero = x        x + neg(x) = zero
    AC of `*`        x * one = x         x * (y + z) = x * y + x * z

`eqs S` is AC for `+` (the engine's one-declaration spec `AC.acSpec₁ add`), AC for `*`
(`AC.acSpec₁ mult`), then these four rules, in this order.  The other ring laws
(`neg(neg(x)) = x`, `x * zero = zero`, `x * neg(y) = neg(x * y)`, …) follow from them.

The five symbols are bundled with their distinctness (`Symbols`), which a concrete signature
discharges by `decide`.  `zero` and `one` are **0-ary function symbols**, not `.const`s.  Terms
are untyped: any term may stand where an exponent is expected, and one that is not built from the
five symbols is an atom.

## The normal form

A normal form is an integer polynomial over atoms, written with the five symbols:

* a **monomial** is a sorted `*`-comb of atoms (`one` when empty), as the DH monoid writes an
  exponent product (`DHMonoid.mulN`);
* a **polynomial** is DH-group's Lankford normal form at `(+, neg, zero)` of a signed bag of
  monomials: a coefficient `c > 0` is `c` copies of the monomial, a coefficient `c < 0` puts `-c`
  copies under the one `neg` of the sum, and `zero` is the empty polynomial.

For example, `(x + y) * (x + y)` normalizes to a sum of `x * x`, two copies of `x * y` and `y * y`,
and `(x + y) * (x + neg(y))` to a sum of `x * x` and `neg(y * y)`, each sum in the term order.

One bottom-up normalizing constructor, `top`, as for the DH group:

* `+` and `neg` are the DH group's signed bags at `(+, neg, zero)`: `gmul` and `ginv`, whose atoms
  are now monomials;
* `*` multiplies the two signed bags of monomials term by term (`bagMul`): every monomial of one
  argument with every monomial of the other (`DHMonoid.mulN`), with the product of the signs, and
  writes the result back with the group's normal form `gNF`, which cancels and sorts.

Structural recursion only (`gflat`, `List.flatMap`, `List.map`, `insertAll`, `cancelCommon`,
`norm`), so the kernel evaluates `ringNorm` under `decide`.  The proofs are in
`Tamalean/Theories/ExpRing/`.
-/

namespace Tamalean.Theories.ExpRing

open Tamalean.Core Tamalean.Core.Normalization
open Tamalean.Theories.DHGroup (SBag gflat gNF gmul ginv)
open Tamalean.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature}

/-- The five symbols of the exponent ring, and their distinctness (`by decide` at a concrete
signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- addition, binary, associative-commutative -/
  add : TSig.FunSym
  /-- the additive inverse, unary -/
  neg : TSig.FunSym
  /-- the unit of `add`, 0-ary -/
  zero : TSig.FunSym
  /-- multiplication, binary, associative-commutative -/
  mult : TSig.FunSym
  /-- the unit of `mult`, 0-ary -/
  one : TSig.FunSym
  /-- the five symbols are pairwise distinct -/
  distinct : [add, neg, zero, mult, one].Nodup

/-- The product of every element of `P` with every element of `Q`, as monomials. -/
def pairs (mult one : TSig.FunSym) (P Q : List (GTerm TSig)) : List (GTerm TSig) :=
  P.flatMap fun m => Q.map (mulN mult one m)

/-- The product of two signed bags of monomials: numerator times numerator and denominator times
denominator are positive, the mixed products negative. -/
def bagMul (mult one : TSig.FunSym) (X Y : SBag TSig) : SBag TSig :=
  (pairs mult one X.1 Y.1 ++ pairs mult one X.2 Y.2,
    pairs mult one X.1 Y.2 ++ pairs mult one X.2 Y.1)

/-- **The ring product** of two terms: multiply their signed bags of monomials, then cancel and
sort. -/
def rmul (S : Symbols TSig) (a b : GTerm TSig) : GTerm TSig :=
  gNF S.add S.neg S.zero
    (bagMul S.mult S.one (gflat S.add S.neg S.zero a) (gflat S.add S.neg S.zero b))

/-- **The normalizing constructor.**  Unary `neg`, binary `add` and binary `mult` nodes are
rewritten; everything else is `GTerm.func`. -/
@[noinline] def top (S : Symbols TSig) : NormConstructor TSig := fun f args =>
  match args with
  | [a] => if f = S.neg then ginv S.add S.neg S.zero a else .func f [a]
  | [a, b] =>
      if f = S.add then gmul S.add S.neg S.zero a b
      else if f = S.mult then rmul S a b
      else .func f [a, b]
  | _ => .func f args

/-- **The normalizer.** -/
def ringNorm (S : Symbols TSig) : GTerm TSig → GTerm TSig := norm (top S)

/-- The four rules of a commutative ring besides AC (`x, y, z` = metavariables 0, 1, 2). -/
def rules (S : Symbols TSig) : Equations TSig :=
  [ -- x + zero = x
    ((.func S.add [.metaVar ⟨0⟩, .func S.zero []] : GTermPattern TSig),
      (.metaVar ⟨0⟩ : GTermPattern TSig)),
    -- x + neg(x) = zero
    ((.func S.add [.metaVar ⟨0⟩, .func S.neg [.metaVar ⟨0⟩]] : GTermPattern TSig),
      (.func S.zero [] : GTermPattern TSig)),
    -- x * one = x
    ((.func S.mult [.metaVar ⟨0⟩, .func S.one []] : GTermPattern TSig),
      (.metaVar ⟨0⟩ : GTermPattern TSig)),
    -- x * (y + z) = x * y + x * z
    ((.func S.mult [.metaVar ⟨0⟩, .func S.add [.metaVar ⟨1⟩, .metaVar ⟨2⟩]] : GTermPattern TSig),
      (.func S.add [.func S.mult [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
        .func S.mult [.metaVar ⟨0⟩, .metaVar ⟨2⟩]] : GTermPattern TSig)) ]

/-- **The exponent ring theory**: AC for `add`, AC for `mult`, then the four rules. -/
def eqs (S : Symbols TSig) : Equations TSig :=
  (AC.acSpec₁ S.add).equations ++ (AC.acSpec₁ S.mult).equations ++ rules S

end Tamalean.Theories.ExpRing
