module

public import Tamalean.Engine.Theory.DHGroupNormalize
public import Tamalean.Engine.Proof.Checker.RedundancyShapes
public import Tamalean.Engine.Proof.Constraints.SortedClash

/-!
# What the built-in criteria test at an abelian group

The tests of normal deduction at a group with the product `op`, the inverse `i` and the unit `u`
(`normalApp`, `admits`, `deduction`, and the test on patterns `unadmitted`), read off the signed
atoms of terms (`DHGroup.gflat`) and their integer coefficients (`gcoefT`).  The search runs them;
they are here, in the precompiled engine, so that it runs them compiled.  What they say, and the
criteria built from them, are in `Metatheory/Theories/Group/`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Theories.Group

open Tamalean.Engine Tamalean.Engine.Theories.DHGroup

variable {TSig : GTermSignature}

section Tests

variable (op i u : TSig.FunSym)

/-- The coefficient of `x` among the signed atoms of `t`. -/
def gcoefT (x t : GTerm TSig) : Int :=
  ((gflat op i u t).1.count x : Int) - ((gflat op i u t).2.count x : Int)

/-- The signed atoms of `t`, numerator and denominator together. -/
def gatoms (t : GTerm TSig) : List (GTerm TSig) := (gflat op i u t).1 ++ (gflat op i u t).2

/-- **No atom cancels in a product of `a` and `b`**: every atom has coefficients of one sign. -/
def noCancel (a b : GTerm TSig) : Bool :=
  (gatoms op i u a).all fun x => decide (0 ≤ gcoefT op i u x a * gcoefT op i u x b)

/-- `t` is a product of atoms without an inverse, other than the unit. -/
def positive (t : GTerm TSig) : Bool := (gflat op i u t).2.isEmpty && !(gflat op i u t).1.isEmpty

/-- `t` is a group atom: neither a product, nor an inverse, nor the unit. -/
def isAtom : GTerm TSig → Bool
  | .func f [_, _] => !decide (f = op)
  | .func f [_] => !decide (f = i)
  | .func f [] => !decide (f = u)
  | _ => true

/-- **A normal application**: a product of two terms other than the unit in which no atom
cancels, and an inverse of a product of atoms without an inverse.  Then the normal form is the
application up to the arrangement of the factors. -/
@[noinline] def normalApp (g : TSig.FunSym) (args : List (GTerm TSig)) : Bool :=
  match args with
  | [a, b] =>
      if g = op then !decide (a = .func u []) && !decide (b = .func u []) && noCancel op i u a b
      else true
  | [a] => if g = i then positive op i u a else true
  | _ => true

/-- **A key that cancels part of the received term and keeps part of it**: an atom has
coefficients of opposite signs in `t` and `k`, and an atom of `t` keeps a coefficient of its sign in
the product.  So a single atom is never deconstructed, as in Tamarin. -/
def admitsKey (t k : GTerm TSig) : Bool :=
  (gatoms op i u t).any (fun x => decide (gcoefT op i u x t * gcoefT op i u x k < 0)) &&
    (gatoms op i u t).any fun y =>
      decide (0 < gcoefT op i u y t * (gcoefT op i u y t + gcoefT op i u y k))

/-- **The admitted deconstructions**: at the first argument of the product with a key that
`admitsKey`, and at the inverse of a term that is no atom. -/
@[noinline] def admits (g : TSig.FunSym) (idx : Nat) (t : GTerm TSig) (keys : List (GTerm TSig)) :
    Bool :=
  if g = op then
    idx == 0 &&
      match keys with
      | [k] => admitsKey op i u t k
      | _ => false
  else if g = i then idx == 0 && !isAtom op i u t
  else false

/-- The deconstruction rules without an admitted instance: at the second argument of the
product. -/
@[noinline] def neverAdmits (g : TSig.FunSym) (idx : Nat) : Bool := decide (g = op) && idx != 0

/-- **The heads of a term an admitted deconstruction reads**: at the product a product or an
inverse (`-(a+b)` is `i(op(a, b))`), at the inverse a symbol of the group. -/
def readHeads (g : TSig.FunSym) : List TSig.FunSym :=
  if g = op then [op, i] else if g = i then [op, i, u] else []

/-- The three symbols of the group. -/
@[noinline] def groupSymbols (g : TSig.FunSym) : Bool :=
  decide (g = op) || decide (g = i) || decide (g = u)

end Tests

/-- **No instance of the pattern is admitted as the `KD` premise of `d_g_i`**: it cannot have a
head `readHeads` allows there (`wrongHead`), the metavariables `sorted` accepts standing for atoms. -/
@[noinline] def unadmitted {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (T : GTheory Sig) (op i u g : Sig.FunSym) (idx : Nat) (sorted : Sig.GTermPattern → Bool)
    (p : Sig.GTermPattern) : Bool :=
  idx == 0 &&
    Refutation.Checker.wrongHead T (readHeads op i u g) (p.metas.filter (sorted <| .metaVar ·)) p

/-- **The tests of normal deduction at a group**: every symbol follows every other. -/
def deduction {Sig : GProtocolSignature} (op i u : Sig.FunSym) : TheoryDeduction Sig where
  inT := groupSymbols op i u
  normalApp := normalApp op i u
  admits := admits op i u
  notFollows := []

end Tamalean.Engine.Theories.Group
