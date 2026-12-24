module

public import Tamalean.Engine.Theory.DHMonoidNormalize
public import Tamalean.Engine.Theory.Groups
public import Tamalean.Engine.Theory.Builtins

@[expose] public section

open Tamalean.Engine
open Tamalean.Spec

/-!
# The Diffie–Hellman group: `exp`, AC `mult`, `inv`, `one`, `DH-neutral`

Tamarin's `builtins: diffie-hellman` is the theory of Lankford's presentation of abelian
groups (`Term.Builtin.Rules.dhRules`, `MSG.maude`): AC for `mult` and thirteen rewrite
rules.  Read as equations (Maude flattens `mult`; a three-argument `mult` is written here
as a left-nested binary one, which is immaterial because AC is part of the theory):

     1. exp(x, one) = x
     2. exp(DH-neutral, x) = DH-neutral
     3. exp(exp(x, y), z) = exp(x, mult(y, z))
     4. inv(inv(x)) = x
     5. inv(one) = one
     6. inv(mult(x, inv(y))) = mult(y, inv(x))
     7. mult(mult(x, y), inv(x)) = y
     8. mult(x, inv(x)) = one
     9. mult(x, one) = x
    10. mult(mult(x, y), inv(mult(x, z))) = mult(y, inv(z))
    11. mult(x, inv(mult(x, y))) = inv(y)
    12. mult(mult(x, inv(y)), inv(z)) = mult(x, inv(mult(y, z)))
    13. mult(inv(x), inv(y)) = inv(mult(x, y))

`EquationalTheory.equations S` is AC for `mult` (the engine's one-declaration spec `AC.acSpec₁ mult`)
followed by exactly these thirteen, in this order.  Rules 1, 2, 3 and 9 are written with the very
patterns of the DH monoid (`DHMonoid.eqsWithoutAC`), so the monoid theory is literally a
sub-list (`DHGroup/Conservative.lean`).

The five symbols are bundled with their distinctness (`Symbols`), which a concrete
signature discharges by `decide`.  `one` and `DH-neutral` are **0-ary function
symbols**, not `.const`s.

## The normal form

One bottom-up normalizing constructor, `top` (plan decision D4: no rewrite loop, no
unification).  Two layers:

* **the group layer** (`mult`, `inv`, `one`).  A group expression is read as a
  *signed bag* of atoms (`gflat`): a pair `(P, Q)` of numerator and denominator atom
  lists, where an atom is anything that is not a binary `mult`, a unary `inv`, or `one`.
  `gflat` flattens `mult` into concatenation, `inv` into swapping the two lists, and
  `one` into `([], [])`.  A normal form is determined by the atoms' integer coefficients
  (`count a P − count a Q`): `nfPair` cancels common atoms (`cancelCommon`) and sorts
  both lists; `genc` writes a pair back in **Lankford normal form** — `one`; a sorted
  `mult`-comb of the numerator; `inv` of the comb of the denominator; or, when both are
  nonempty, the numerator comb with the *single* element `inv(comb Q)` inserted at its
  sorted position (so that the result is also AC-normal for `mult`).  At a binary `mult`
  node `top` returns `gmul a b := gNF (gflat a ⊎ gflat b)`, at a unary `inv` node
  `ginv a := gNF (swap (gflat a))`; `one` is left alone.
* **the exponent layer** — the DH monoid's `DHMonoid.expTop`, generic in the exponent
  product, instantiated with `gmul`.  Its `m = one` branch, dead in the monoid, is live
  here: `exp(exp(g, a), inv(a)) = g`.

Structural recursion only (`gflat`, `cancelCommon`, `insertAll`, `sortedInsert`,
`norm`), so the kernel evaluates `dhgNorm` under `decide`.
-/

namespace Tamalean.Engine.Theories.DHGroup

open Tamalean.Engine.Theories.DHGroup
open Tamalean.Engine Tamalean.Engine.Sorted Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (encode)

variable {TSig : GTermSignature}

/-- The theory's equations in the form of the engine's AC declarations. -/
theorem eqs_eq (S : Symbols TSig) :
    EquationalTheory.equations S = (AC.acSpec₁ S.mult).equations ++ eqsWithoutAC S := rfl

end Tamalean.Engine.Theories.DHGroup

namespace Tamalean.Engine.Theories.DHGroup

open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup
open Tamalean.Engine Tamalean.Engine.Sorted Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (encode)
variable {TSig : GTermSignature}

/-- The DH monoid's four symbols, inside a DH group signature. -/
def Symbols.toMonoid (S : Symbols TSig) : DHMonoid.Symbols TSig where
  exp := S.exp
  mult := S.mult
  one := S.one
  neutral := S.neutral
  distinct := S.distinct.sublist (.cons_cons _ (.cons_cons _ (.cons _ (.refl _))))
  arities := by have h := S.arities; simp_all

end Tamalean.Engine.Theories.DHGroup

namespace Tamalean.Engine.Theories.DHGroup

open Tamalean.Engine.Theories.DHGroup
open Tamalean.Engine Tamalean.Engine.Sorted Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (encode)
variable {TSig : GTermSignature}

/-! ## The group layer -/

/-- A **signed bag** of atoms: numerator and denominator lists. -/
abbrev SBag (TSig : GTermSignature) : Type := List (GTerm TSig) × List (GTerm TSig)

/-- The product of two signed bags: concatenate numerators and denominators. -/
def gadd (X Y : SBag TSig) : SBag TSig := (X.1 ++ Y.1, X.2 ++ Y.2)

/-- The signed atoms of a group expression: a binary `mult` concatenates, a unary `inv`
swaps numerator and denominator, `one` is empty, and anything else is a numerator
atom. -/
def gflat (mult inv one : TSig.FunSym) : GTerm TSig → SBag TSig
  | .func f [a, b] =>
      if f = mult then gadd (gflat mult inv one a) (gflat mult inv one b)
      else ([.func f [a, b]], [])
  | .func f [a] => if f = inv then (gflat mult inv one a).swap else ([.func f [a]], [])
  | .func f [] => if f = one then ([], []) else ([.func f []], [])
  | t => ([t], [])

/-- Cancel the atoms common to the two lists, with multiplicity: the survivors of `P`
and of `Q`.  Structural in `P`. -/
def cancelCommon : List (GTerm TSig) → List (GTerm TSig) → SBag TSig
  | [], qs => ([], qs)
  | p :: ps, qs =>
      if p ∈ qs then cancelCommon ps (qs.erase p)
      else (p :: (cancelCommon ps qs).1, (cancelCommon ps qs).2)

/-- The canonical signed bag of a signed bag: cancel, then sort both lists. -/
def nfPair (X : SBag TSig) : SBag TSig :=
  (insertAll (cancelCommon X.1 X.2).1 [], insertAll (cancelCommon X.1 X.2).2 [])

/-- The `mult`-atoms of the Lankford normal form of `(P, Q)`: `P` itself when `Q` is
empty, else `P` with the single element `inv(comb Q)` inserted in sorted position. -/
def gList (mult inv one : TSig.FunSym) (P : List (GTerm TSig)) :
    List (GTerm TSig) → List (GTerm TSig)
  | [] => P
  | q :: qs => sortedInsert (.func inv [encode mult one (q :: qs)]) P

/-- **Lankford normal form** of a (sorted, disjoint) signed bag: the `mult`-comb of
`gList P Q` (`one` when empty). -/
def genc (mult inv one : TSig.FunSym) (P Q : List (GTerm TSig)) : GTerm TSig :=
  encode mult one (gList mult inv one P Q)

/-- The group normal form of a signed bag. -/
def gNF (mult inv one : TSig.FunSym) (X : SBag TSig) : GTerm TSig :=
  genc mult inv one (nfPair X).1 (nfPair X).2

/-- **The group product** of two terms. -/
def gmul (mult inv one : TSig.FunSym) (a b : GTerm TSig) : GTerm TSig :=
  gNF mult inv one (gadd (gflat mult inv one a) (gflat mult inv one b))

/-- **The group inverse** of a term. -/
def ginv (mult inv one : TSig.FunSym) (a : GTerm TSig) : GTerm TSig :=
  gNF mult inv one (gflat mult inv one a).swap

/-! ## The normalizing constructor -/

/-- **The normalizing constructor.**  Unary `inv`, binary `mult` and binary `exp` nodes
are rewritten; everything else is `GTerm.func`. -/
@[noinline] def top (S : Symbols TSig) : NormConstructor TSig := fun f args =>
  match args with
  | [a] => if f = S.inv then ginv S.mult S.inv S.one a else .func f [a]
  | [a, b] =>
      if f = S.mult then gmul S.mult S.inv S.one a b
      else if f = S.exp then
        DHMonoid.expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) a b
      else .func f [a, b]
  | _ => .func f args

/-- **The normalizer.** -/
def dhgNorm (S : Symbols TSig) : GTerm TSig → GTerm TSig := norm (top S)

/-! ## The equations -/

/-- Argument-wise heads: everything but the five DH symbols. -/
@[noinline] def opaqueGate (S : Symbols TSig) (f : TSig.FunSym) : Bool :=
  !decide (f = S.exp) && !decide (f = S.mult) && !decide (f = S.inv) &&
    !decide (f = S.one) && !decide (f = S.neutral)

/-- Shape-preserving heads: everything but `exp`, `mult` and `inv`. -/
@[noinline] def shapeGate (S : Symbols TSig) (f : TSig.FunSym) : Bool :=
  !decide (f = S.exp) && !decide (f = S.mult) && !decide (f = S.inv)

/-- The tower head: `exp` (`RTheory.towerHead`). -/
@[noinline] def towerGate (S : Symbols TSig) (f : TSig.FunSym) : Bool := decide (f = S.exp)

/-- The torsion-free groups: the group of exponents, the theory's only one
(`RTheory.torsionFree`). -/
@[noinline] def torsionFreeGate (_ : SymbolGroup TSig) : Bool := true

end Tamalean.Engine.Theories.DHGroup
