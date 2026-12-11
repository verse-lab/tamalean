module

public import Tamalean.Engine.Theory.DHRingNormalize
public import Tamalean.Engine.Theory.Groups

@[expose] public section

open Tamalean.Core

/-!
# The module: a product of group elements over the exponent ring

Exponentiation over the exponent ring (`DHRing`: `+`, `neg`, `zero`, `*`, `one`, `exp`,
`DH-neutral`) with a product of group elements, `gmult`, associative and commutative with unit
`DH-neutral`.  The group elements form a module over the ring of exponents, with `exp` the scalar
action.  Its equations (`eqs S`, `x y z` are metavariables 0, 1, 2) are those of exponentiation over
the ring (`DHRing.rules`) and three more:

    exp(gmult(x, y), z) = gmult(exp(x, z), exp(y, z))
    gmult(exp(x, y), exp(x, z)) = exp(x, y + z)
    gmult(x, DH-neutral) = x

The last one is derivable from the others (`x = exp(x, one)` and `exp(x, zero) = DH-neutral`), and
is listed because the steps on `gmult`-combs read it (`ACU.HasACU`).  There is no inverse symbol:
the inverse of `a` is `exp(a, neg(one))`.

`eqs S` is AC for `+`, `*` and `gmult` (`acSpec S`, one specification with three declarations),
the rules of exponentiation over the ring, then the three above, in this order.

The eight symbols are bundled with their distinctness (`Symbols`), which a concrete signature
discharges by `decide`.  `zero`, `one` and `DH-neutral` are **0-ary function symbols**.  Terms are
untyped: any term may be a base, a factor or an exponent.

## The normal form

A group element is a finite map from bases to nonzero exponent polynomials.  A **base** is a normal
form headed by none of `gmult`, `exp` and `DH-neutral`; there may be several, and none is singled
out as the generator.  A **factor** is `b` when its exponent is `one`, and `exp(b, p)` otherwise
(`mkF`).  A normal form is the `gmult`-comb of the factors over distinct bases, sorted in the term
order (`DH-neutral` when there is none, the factor itself when there is one).  A term without
`gmult` has the normal form of exponentiation over the ring.

For example, `gmult(exp(g, x), exp(g, y))` normalizes to `exp(g, x + y)`, and
`exp(gmult(exp(g, x), exp(h, y)), z)` to the comb of `exp(g, x * z)` and `exp(h, y * z)`.

`top` is exponentiation over the ring's constructor everywhere but at a binary `gmult` or `exp`
node:
* `gmult(a, b)` (`gmultTop`): the factors of both arguments (`xflat` at `(gmult, DH-neutral)`) are
  merged by base, adding exponents with the ring's sum and dropping a factor whose sum is `zero`
  (`ins`); the result is sorted and written back;
* `exp(b, e)` (`expTop`): `DH-neutral` when `e` is `zero`; otherwise exponentiation over the ring's
  layer (`DHRing.expTop`) applied to every factor of `b`, sorted and written back.

Structural recursion only (`xflat`, `List.foldr`, `List.map`, `insertAll`, `norm`), so the kernel
evaluates `modNorm` under `decide`.  The proofs are in `Tamalean/Theories/DHModule/`.
-/

namespace Tamalean.Theories.DHModule

open Tamalean.Core Tamalean.Core.Sorted Tamalean.Core.Normalization
open Tamalean.Theories.Xor (xflat encode)
open Tamalean.Theories.DHGroup (gmul)

variable {TSig : GTermSignature}

/-- The eight symbols: exponentiation over the exponent ring's seven and the product of group
elements, and their distinctness (`by decide` at a concrete signature). -/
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
  /-- `DH-neutral`, the unit of `gmult`, 0-ary -/
  neutral : TSig.FunSym
  /-- the product of group elements, binary, associative-commutative -/
  gmult : TSig.FunSym
  /-- the eight symbols are pairwise distinct -/
  distinct : [add, neg, zero, mult, one, exp, neutral, gmult].Nodup

/-- Exponentiation over the exponent ring: the seven symbols but `gmult`. -/
abbrev Symbols.toDHRing (S : Symbols TSig) : DHRing.Symbols TSig where
  add := S.add
  neg := S.neg
  zero := S.zero
  mult := S.mult
  one := S.one
  exp := S.exp
  neutral := S.neutral
  distinct := S.distinct.sublist (List.sublist_append_left _ [S.gmult])

/-- The exponent ring's five symbols. -/
abbrev Symbols.toRing (S : Symbols TSig) : ExpRing.Symbols TSig := S.toDHRing.toRing

/-- The base of a factor: `b` for `exp(b, p)`, the term itself otherwise. -/
def fbase (exp : TSig.FunSym) : GTerm TSig → GTerm TSig
  | .func f [b, p] => if f = exp then b else .func f [b, p]
  | t => t

/-- The exponent of a factor: `p` for `exp(b, p)`, `one` otherwise. -/
def fexp (exp one : TSig.FunSym) : GTerm TSig → GTerm TSig
  | .func f [_, p] => if f = exp then p else .func one []
  | _ => .func one []

/-- The factor over `b` with exponent `p`: `b` when `p` is `one`, `exp(b, p)` otherwise. -/
def mkF (exp one : TSig.FunSym) (b p : GTerm TSig) : GTerm TSig :=
  if p = .func one [] then b else .func exp [b, p]

/-- **Insert a factor** into a list of factors: merged with the factor over the same base, by the
ring's sum of the two exponents, and dropped when that sum is `zero`; appended when no factor has
its base. -/
def ins (S : Symbols TSig) (f : GTerm TSig) : List (GTerm TSig) → List (GTerm TSig)
  | [] => [f]
  | g :: gs =>
      if fbase S.exp f = fbase S.exp g then
        let s := gmul S.add S.neg S.zero (fexp S.exp S.one f) (fexp S.exp S.one g)
        if s = .func S.zero [] then gs else mkF S.exp S.one (fbase S.exp g) s :: gs
      else g :: ins S f gs

/-- **The product of group elements**: merge the factors of `b` into those of `a`, sort, and write
the result back. -/
def gmultTop (S : Symbols TSig) (a b : GTerm TSig) : GTerm TSig :=
  encode S.gmult S.neutral
    (insertAll ((xflat S.gmult S.neutral b).foldr (ins S) (xflat S.gmult S.neutral a)) [])

/-- **The scalar action**: `exp(b, zero) ↦ DH-neutral`; otherwise exponentiation over the ring's
layer on every factor of `b`, sorted and written back. -/
def expTop (S : Symbols TSig) (b e : GTerm TSig) : GTerm TSig :=
  if e = .func S.zero [] then .func S.neutral []
  else encode S.gmult S.neutral
    (insertAll ((xflat S.gmult S.neutral b).map (fun c => DHRing.expTop S.toDHRing c e)) [])

/-- **The normalizing constructor.**  A binary `gmult` node is `gmultTop`, a binary `exp` node is
`expTop`; everything else is the exponent ring's constructor. -/
@[noinline] def top (S : Symbols TSig) : NormConstructor TSig := fun f args =>
  match args with
  | [a, b] =>
      if f = S.gmult then gmultTop S a b
      else if f = S.exp then expTop S a b
      else ExpRing.top S.toRing f [a, b]
  | _ => ExpRing.top S.toRing f args

/-- **The normalizer.** -/
def modNorm (S : Symbols TSig) : GTerm TSig → GTerm TSig := norm (top S)

/-- AC for `add`, `mult` and `gmult`: one specification, three declarations. -/
def acSpec (S : Symbols TSig) : AC.ACSpec TSig where
  decls := [⟨S.add⟩, ⟨S.mult⟩, ⟨S.gmult⟩]
  decls_nodup := by
    have h := S.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, ne_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
    exact ⟨⟨h.1.2.2.1, h.1.2.2.2.2.2.2⟩, h.2.2.2.1.2.2.2⟩

/-- The three rules of the module besides those of exponentiation over the ring. -/
def modRules (S : Symbols TSig) : Equations TSig :=
  [ -- exp(gmult(x, y), z) = gmult(exp(x, z), exp(y, z))
    ((.func S.exp [.func S.gmult [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩] : GTermPattern TSig),
      (.func S.gmult [.func S.exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩],
        .func S.exp [.metaVar ⟨1⟩, .metaVar ⟨2⟩]] : GTermPattern TSig)),
    -- gmult(exp(x, y), exp(x, z)) = exp(x, y + z)
    ((.func S.gmult [.func S.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
        .func S.exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩]] : GTermPattern TSig),
      (.func S.exp [.metaVar ⟨0⟩, .func S.add [.metaVar ⟨1⟩, .metaVar ⟨2⟩]] : GTermPattern TSig)),
    -- gmult(x, DH-neutral) = x
    ((.func S.gmult [.metaVar ⟨0⟩, .func S.neutral []] : GTermPattern TSig),
      (.metaVar ⟨0⟩ : GTermPattern TSig)) ]

/-- The rules besides AC: those of exponentiation over the ring, then the module's three. -/
def rules (S : Symbols TSig) : Equations TSig :=
  DHRing.rules S.toDHRing ++ modRules S

/-- **The theory**: AC for `add`, `mult` and `gmult`, then the eleven rules. -/
def eqs (S : Symbols TSig) : Equations TSig :=
  (acSpec S).equations ++ rules S

/-- Argument-wise heads: everything but the eight symbols. -/
@[noinline] def opaqueGate (S : Symbols TSig) (f : TSig.FunSym) : Bool :=
  !decide (f = S.add) && !decide (f = S.neg) && !decide (f = S.zero) && !decide (f = S.mult) &&
    !decide (f = S.one) && !decide (f = S.exp) && !decide (f = S.neutral) && !decide (f = S.gmult)

/-- Shape-preserving heads: everything but `add`, `neg`, `mult`, `exp` and `gmult` (`zero`, `one`
and `DH-neutral` are never rewritten). -/
@[noinline] def shapeGate (S : Symbols TSig) (f : TSig.FunSym) : Bool :=
  !decide (f = S.add) && !decide (f = S.neg) && !decide (f = S.mult) && !decide (f = S.exp) &&
    !decide (f = S.gmult)

/-- The additive group of exponents: `add`, `neg` and `zero`, whose atoms are the monomials
(`RTheory.groups`). -/
def addGroup (S : Symbols TSig) : SymbolGroup TSig := ⟨S.add, some S.neg, S.zero⟩

/-- The torsion-free groups: the additive group, the theory's only one
(`RTheory.torsionFree`). -/
@[noinline] def torsionFreeGate (_ : SymbolGroup TSig) : Bool := true

end Tamalean.Theories.DHModule
