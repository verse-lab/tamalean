module

public import Tamalean.Engine.Theory.ExpRingNormalize
public import Tamalean.Engine.Theory.Groups

@[expose] public section

open Tamalean.Core

/-!
# Exponentiation over the exponent ring: `exp`, `DH-neutral`, and the ring of exponents

The exponent ring (`ExpRing`: `+`, `neg`, `zero`, `*`, `one`) with exponentiation on top.  Its
equations (`eqs S`, `x y z` are metavariables 0, 1, 2) are the ring's and four for `exp`:

    the commutative ring (`ExpRing.eqs`)
    exp(x, one) = x                         exp(DH-neutral, x) = DH-neutral
    exp(exp(x, y), z) = exp(x, y * z)       exp(x, zero) = DH-neutral

The first three `exp` equations are rules 1–3 of Tamarin's Diffie–Hellman theory
(`Term.Builtin.Rules.dhRules`), with Tamarin's exponent product now the ring's product.  The
fourth says that `x^0` is the group's unit; it is what `zero` adds.  There is no product of group
elements: `exp(x, y + z)` and `exp(x, y) * exp(x, z)` are different terms (the latter is the ring's
product of two exponentiations, two ring atoms).

`eqs S` is AC for `+` and `*` (`acSpec S`, one specification with two declarations), the ring's four
rules (`ExpRing.rules`), then the four `exp` rules, in this order.

The seven symbols are bundled with their distinctness (`Symbols`), which a concrete signature
discharges by `decide`.  `zero`, `one` and `DH-neutral` are **0-ary function symbols**.  Terms are
untyped: any term may be a base or an exponent.

## The normal form

A normal form is a polynomial normal form of the ring (`ExpRing.IsPoly`) whose ring atoms are
names, constants, applications of other symbols, `DH-neutral`, and exponentiations `exp(B, p)`
whose base `B` is a normal form that is neither `DH-neutral` nor an exponentiation, and whose
exponent `p` is a normal form other than `zero` and `one`.

`top` is the ring's constructor (`ExpRing.top`) everywhere but at a binary `exp` node, where it
is `expTop`:
* `exp(b, zero) ↦ DH-neutral`;
* otherwise the DH monoid's exponent layer (`DHMonoid.expTop`) with the ring's product:
  `exp(b, one) ↦ b`, `exp(DH-neutral, e) ↦ DH-neutral`,
  `exp(exp(b', e'), e) ↦ exp(b', e' * e)` (or `b'` when that product is `one`, as for
  `e' = e = neg(one)`), and `exp(b, e)` otherwise.

The tower's product `e' * e` is never `zero` when neither factor is: integer polynomials have no
zero divisors (`ExpRing.rmul_ne_zero`).  So the DH monoid's layer needs no branch for it, and it is
reused unchanged; the DH monoid and the DH group are untouched.

Structural recursion only, so the kernel evaluates `dhrNorm` under `decide`.  The proofs are in
`Tamalean/Theories/DHRing/`.
-/

namespace Tamalean.Theories.DHRing

open Tamalean.Core Tamalean.Core.Normalization

variable {TSig : GTermSignature}

/-- The seven symbols: the exponent ring's five, exponentiation and `DH-neutral`, and their
distinctness (`by decide` at a concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- exponent addition, binary, associative-commutative -/
  add : TSig.FunSym
  /-- the additive inverse, unary -/
  neg : TSig.FunSym
  /-- the unit of `add`, 0-ary -/
  zero : TSig.FunSym
  /-- exponent multiplication, binary, associative-commutative -/
  mult : TSig.FunSym
  /-- the unit of `mult`, 0-ary -/
  one : TSig.FunSym
  /-- exponentiation, binary -/
  exp : TSig.FunSym
  /-- `DH-neutral`, the group's unit, 0-ary -/
  neutral : TSig.FunSym
  /-- the seven symbols are pairwise distinct -/
  distinct : [add, neg, zero, mult, one, exp, neutral].Nodup

/-- The exponent ring's five symbols. -/
def Symbols.toRing (S : Symbols TSig) : ExpRing.Symbols TSig where
  add := S.add
  neg := S.neg
  zero := S.zero
  mult := S.mult
  one := S.one
  distinct := S.distinct.sublist (List.sublist_append_left _ [S.exp, S.neutral])

/-- **The exponentiation layer.**  `exp(b, zero) ↦ DH-neutral`; otherwise the DH monoid's layer
over the ring's product. -/
def expTop (S : Symbols TSig) (b e : GTerm TSig) : GTerm TSig :=
  if e = .func S.zero [] then .func S.neutral []
  else DHMonoid.expTop S.exp S.one S.neutral (ExpRing.rmul S.toRing) b e

/-- **The normalizing constructor.**  A binary `exp` node is `expTop`; everything else is the
exponent ring's constructor. -/
@[noinline] def top (S : Symbols TSig) : NormConstructor TSig := fun f args =>
  match args with
  | [a, b] => if f = S.exp then expTop S a b else ExpRing.top S.toRing f [a, b]
  | _ => ExpRing.top S.toRing f args

/-- **The normalizer.** -/
def dhrNorm (S : Symbols TSig) : GTerm TSig → GTerm TSig := norm (top S)

/-- AC for `add` and for `mult`: one specification, two declarations. -/
def acSpec (S : Symbols TSig) : AC.ACSpec TSig where
  decls := [⟨S.add⟩, ⟨S.mult⟩]
  decls_nodup := List.pairwise_pair.mpr
    ((List.pairwise_cons.mp S.distinct).1 S.mult (by simp))

/-- The four rules of exponentiation. -/
def expRules (S : Symbols TSig) : Equations TSig :=
  [ -- exp(x, one) = x
    ((.func S.exp [.metaVar ⟨0⟩, .func S.one []] : GTermPattern TSig),
      (.metaVar ⟨0⟩ : GTermPattern TSig)),
    -- exp(DH-neutral, x) = DH-neutral
    ((.func S.exp [.func S.neutral [], .metaVar ⟨0⟩] : GTermPattern TSig),
      (.func S.neutral [] : GTermPattern TSig)),
    -- exp(exp(x, y), z) = exp(x, y * z)
    ((.func S.exp [.func S.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩] :
        GTermPattern TSig),
      (.func S.exp [.metaVar ⟨0⟩, .func S.mult [.metaVar ⟨1⟩, .metaVar ⟨2⟩]] :
        GTermPattern TSig)),
    -- exp(x, zero) = DH-neutral
    ((.func S.exp [.metaVar ⟨0⟩, .func S.zero []] : GTermPattern TSig),
      (.func S.neutral [] : GTermPattern TSig)) ]

/-- The rules besides AC: the ring's four, then exponentiation's four. -/
def rules (S : Symbols TSig) : Equations TSig :=
  ExpRing.rules S.toRing ++ expRules S

/-- **The theory**: AC for `add` and `mult`, then the eight rules. -/
def eqs (S : Symbols TSig) : Equations TSig :=
  (acSpec S).equations ++ rules S

/-- Argument-wise heads: everything but the seven symbols. -/
@[noinline] def opaqueGate (S : Symbols TSig) (f : TSig.FunSym) : Bool :=
  !decide (f = S.add) && !decide (f = S.neg) && !decide (f = S.zero) && !decide (f = S.mult) &&
    !decide (f = S.one) && !decide (f = S.exp) && !decide (f = S.neutral)

/-- Shape-preserving heads: everything but `add`, `neg`, `mult` and `exp` (`zero`, `one` and
`DH-neutral` are never rewritten). -/
@[noinline] def shapeGate (S : Symbols TSig) (f : TSig.FunSym) : Bool :=
  !decide (f = S.add) && !decide (f = S.neg) && !decide (f = S.mult) && !decide (f = S.exp)

/-- The additive group of exponents: `add`, `neg` and `zero`, whose atoms are the monomials
(`RTheory.groups`). -/
def addGroup (S : Symbols TSig) : SymbolGroup TSig := ⟨S.add, some S.neg, S.zero⟩

/-- The torsion-free groups: the additive group, the theory's only one
(`RTheory.torsionFree`). -/
@[noinline] def torsionFreeGate (_ : SymbolGroup TSig) : Bool := true

end Tamalean.Theories.DHRing
