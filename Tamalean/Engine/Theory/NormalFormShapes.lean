module

public import Tamalean.Engine.Proof.Checker.RedundancyShapes

/-!
# A subset of Tamarin's normal-form tests, for any theory

The tests of normal deduction that read nothing of a theory but its carrier and its symbols
(`normalApp`, `admits`, `unadmitted`):

* a normal application is its own normal form up to the arrangement of an associative and
  commutative symbol's arguments (Tamarin's N1 on constructions);
* an admitted deconstruction reads `KD` of a term on the layer, not at the second argument of a
  commutative symbol, and concludes an application that is not normal;
* a deconstruction at the first argument of `h` reads what one at the first argument of `g`
  concluded only where `h` follows `g` (the pairs of deconstructions, Tamarin's `forbiddenEdge`).

The search runs them; they are here, in the precompiled engine, so that it runs them compiled.
What they say, the criteria built from them, and where Tamarin's other conditions come from are
in `Metatheory/Theories/NormalForm/`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Theories.NormalForm

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  (T : GTheory Sig) (inT : Sig.FunSym → Bool)

/-- **A normal application** (Tamarin's N1): the normal form of `g(args)` is its canonical
arrangement. -/
@[noinline] def normalApp (g : Sig.FunSym) (args : List Sig.GTerm) : Bool :=
  decide (T.normTerm (.func g args) = T.acCanon (.func g args))

omit [Destructors Sig.toGTermSignature] in
/-- The arguments of a deconstruction at position `i`: `t` there, the keys around it. -/
def argsAt (i : Nat) (t : Sig.GTerm) (keys : List Sig.GTerm) : List Sig.GTerm :=
  keys.take i ++ t :: keys.drop i

/-- **An admitted deconstruction**: it reads `KD` of an application of a theory symbol, not at
the second argument of a commutative symbol, and the application it concludes is not normal. -/
@[noinline] def admits (g : Sig.FunSym) (i : Nat) (t : Sig.GTerm) (keys : List Sig.GTerm) : Bool :=
  onLayer inT t && !(i == 1 && decide (g ∈ T.commutative)) && !normalApp T g (argsAt i t keys)

/-- **The pattern test**: no deconstruction at a theory symbol reads `KD` of a term off the
layer. -/
@[noinline] def unadmitted (_g : Sig.FunSym) (_i : Nat) : ForbiddenPattern.SortedTermShape Sig :=
  offLayerPattern inT T

end Tamalean.Engine.Theories.NormalForm
