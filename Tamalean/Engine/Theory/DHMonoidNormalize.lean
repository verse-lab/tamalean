module

public import Tamalean.Engine.Theory.XorNormalize
public import Tamalean.Spec.Model.Theories.AC

@[expose] public section

open Tamalean.Engine
open Tamalean.Spec

/-!
# The Diffie–Hellman monoid: `exp`, AC `mult`, `one`, `DH-neutral`

Tamarin's `builtins: diffie-hellman` is the theory of Lankford's presentation
(`Term.Builtin.Rules.dhRules`, `MSG.maude`): AC for `mult` and thirteen rewrite rules.
The four of them that do not mention `inv` are

    exp(x, one) = x          exp(DH-neutral, x) = DH-neutral
    exp(exp(x, y), z) = exp(x, mult(y, z))          mult(x, one) = x

and this module is that **inverse-free fragment**, `eqs S`: AC for `mult` (as the
engine's one-declaration spec `AC.acSpec₁ mult` states it) followed by those four rules,
in that order.  The full DH theory identifies two `inv`-free terms exactly when this one
does: that is proved as `Tamalean.Metatheory.Theories.DHGroup.conservative` (DHGroup/Conservative.lean),
together with the syntactic coincidence of the two normal forms on `inv`-free terms
(`dhgNorm_eq_dhmNorm`).

The four symbols are bundled with their distinctness (`Symbols`), which a concrete
signature discharges by `decide`.  `one` and `DH-neutral` are **0-ary function
symbols** (`.func one []`), not `.const`s.

One bottom-up normalizing constructor, `top`, handles the whole theory (plan decision
D4: no rewrite loop, no unification).  At a binary node whose arguments are already
normal:

* `mult` — `mulN`: flatten both arguments' `mult`-spines into their atoms dropping
  `one` (xor's generic `xflat` at `(mult, one)`), sort the combined list, rebuild a left
  comb (`encode`; the empty product is `one`).  No cancellation: exponents form a
  commutative *monoid* here;
* `exp` — `expTop`: `exp(b, one) ↦ b`; `exp(DH-neutral, e) ↦ DH-neutral`;
  `exp(exp(b', e'), e) ↦ exp(b', e' · e)`; otherwise `exp(b, e)` stays.

`expTop` takes the exponent multiplication as a parameter and keeps a branch for a
product equal to `one`, which is dead here (a product of non-units is never `one` in a
monoid) but live in the group theory with `inv`: the exponent layer is written once.

Structural recursion only (`xflat`, `insertAll`, `norm`), so the kernel evaluates
`dhmNorm` under `decide`.
-/

namespace Tamalean.Engine.Theories.DHMonoid

open Tamalean.Spec.GTermPattern (x y z)

/-- The four symbols of the DH monoid, their distinctness and their arities (`by decide` at a
concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- exponentiation, binary -/
  exp : TSig.FunSym
  /-- exponent multiplication, binary, associative-commutative -/
  mult : TSig.FunSym
  /-- the unit of `mult`, 0-ary -/
  one : TSig.FunSym
  /-- `DH-neutral`, the absorbing base, 0-ary -/
  neutral : TSig.FunSym
  /-- the four symbols are pairwise distinct -/
  distinct : [exp, mult, one, neutral].Nodup
  /-- the arity per symbol -/
  arities : [exp, mult, one, neutral].map TSig.funArity = [2, 2, 0, 0]

/-- The four inverse-free rules of Tamarin's DH theory, read as equations.
Only part of the theory: the theory, `DHMonoid.eqs`, adds AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- exp(x, one) = x
    (.func S.exp [x, .func S.one []], x),
    -- exp(DH-neutral, x) = DH-neutral
    (.func S.exp [.func S.neutral [], x], .func S.neutral []),
    -- exp(exp(x, y), z) = exp(x, mult(y, z))
    (.func S.exp [.func S.exp [x, y], z], .func S.exp [x, .func S.mult [y, z]]),
    -- mult(x, one) = x
    (.func S.mult [x, .func S.one []], x) ]

/-- **The DH monoid theory**: AC for `mult`, then the four rules. -/
def eqs {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  Tamalean.Spec.Theories.AC.equations S.mult ++ eqsWithoutAC S

end Tamalean.Engine.Theories.DHMonoid

namespace Tamalean.Engine.Theories.DHMonoid

open Tamalean.Engine Tamalean.Engine.Sorted Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)

variable {TSig : GTermSignature}

/-- The theory's equations in the form of the engine's AC declarations. -/
theorem eqs_eq (S : Symbols TSig) : eqs S = (AC.acSpec₁ S.mult).equations ++ eqsWithoutAC S := rfl

/-- **The exponent product**: the sorted multiset union of the two arguments' atoms,
`one` dropped, rebuilt as a left comb (`one` when empty). -/
def mulN (mult one : TSig.FunSym) (a b : GTerm TSig) : GTerm TSig :=
  encode mult one (insertAll (xflat mult one a ++ xflat mult one b) [])

/-- **The exponentiation layer**, generic in the exponent product `mul`.  On normal
arguments: `exp(b, one) ↦ b`, `exp(DH-neutral, e) ↦ DH-neutral`,
`exp(exp(b', e'), e) ↦ exp(b', mul e' e)` (or `b'` when that product is `one`), and
`exp(b, e)` otherwise.  The `m = one` branch is dead for the monoid's `mulN`; it is kept
so that the group theory reuses this layer unchanged. -/
def expTop (exp one neutral : TSig.FunSym) (mul : GTerm TSig → GTerm TSig → GTerm TSig)
    (b e : GTerm TSig) : GTerm TSig :=
  if e = .func one [] then b
  else if b = .func neutral [] then .func neutral []
  else
    match b with
    | .func g [b', e'] =>
        if g = exp then
          let m := mul e' e
          if m = .func one [] then b' else .func exp [b', m]
        else .func exp [b, e]
    | _ => .func exp [b, e]

/-- **The normalizing constructor.**  Binary `mult` and `exp` nodes are rewritten;
everything else is `GTerm.func`. -/
@[noinline] def top (S : Symbols TSig) : NormConstructor TSig := fun f args =>
  match args with
  | [a, b] =>
      if f = S.mult then mulN S.mult S.one a b
      else if f = S.exp then expTop S.exp S.one S.neutral (mulN S.mult S.one) a b
      else .func f [a, b]
  | _ => .func f args

/-- **The normalizer.** -/
def dhmNorm (S : Symbols TSig) : GTerm TSig → GTerm TSig := norm (top S)

/-- Argument-wise heads: everything but the four DH symbols. -/
@[noinline] def opaqueGate (S : Symbols TSig) (f : TSig.FunSym) : Bool :=
  !decide (f = S.exp) && !decide (f = S.mult) && !decide (f = S.one) &&
    !decide (f = S.neutral)

/-- Shape-preserving heads: everything but `exp` and `mult`. -/
@[noinline] def shapeGate (S : Symbols TSig) (f : TSig.FunSym) : Bool :=
  !decide (f = S.exp) && !decide (f = S.mult)

end Tamalean.Engine.Theories.DHMonoid
