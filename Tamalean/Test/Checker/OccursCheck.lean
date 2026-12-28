module

public import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
public import Tamalean.Metatheory.Proof.Constraints.OccursCheckSound
public import Tamalean.Metatheory.Proof.Leaves.Lemmas
public import Tamalean.Engine.Tactics.LeafAutomation
public import Tamalean.Examples.Minimal.Pattern
public import Tamalean.Test.Checker.OpenEquality
meta import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
meta import Tamalean.Metatheory.Proof.Constraints.OccursCheckSound
meta import Tamalean.Metatheory.Proof.Leaves.Lemmas
meta import Tamalean.Engine.Tactics.LeafAutomation
meta import Tamalean.Examples.Minimal.Pattern
meta import Tamalean.Test.Checker.OpenEquality

/-!
# The occurs check: regression examples

Regression examples for `Tamalean/Engine/Proof/Constraints/OccursCheck.lean`: the search's closer
fires on an equation of a metavariable with a term that has it strictly inside, and only below the
symbols at which the carrier normalizes argument-wise.  The kernel evaluates it as a reflected
closer (`NamedCloser.occurs`): `rclose` closes such a leaf (the last section).

* On MinimalPSK's registry, whose theory has the equations `fst(<x, y>) = x`, `snd(<x, y>) = y`
  and `sdec(senc(m, k), k) = m`: below `h`, `senc` and `pair` it fires, and below a destructor
  it must not, since `?x = sdec(senc(?x, k), k)` holds for every `?x`.
* On the two-symbol signature of `Tamalean/Test/Checker/OpenEquality.lean`: below the AC symbol
  it declines under the AC carrier and fires under the free theory.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.OccursCheck

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-! ## A theory with destructors -/

section Destructors

open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern

private def hP (a : TermPattern) : TermPattern := .func Fun.h [a]

private def sdecP (a k : TermPattern) : TermPattern := .func Fun.sdec [a, k]

private def fstP (a : TermPattern) : TermPattern := .func Fun.fst [a]

/-- The symbols at which MinimalPSK's carrier normalizes argument-wise: the constructors. -/
example :
    protocolSig.funSymbols.filter registry.theory.argwise = [Fun.pair, Fun.h, Fun.senc] := by decide

/-- `?0 = senc(?0, ?1)`: no term is its own encryption. -/
def occursCtx : Ctx protocolSig := [Constraint.eqTerm (mv 0) (sencP (mv 0) (mv 1))]

example : occursClash registry occursCtx = true := by decide

/-- The plan checker's closer closes it.  The definitions refuse the equation (it would make
substitution run on), so no other disjunct reads it. -/
example : checkCloserT registry occursCtx .contra = true := by decide

example : ctxDefs registry.theory occursCtx = [] := by decide

example : sortedClash registry occursCtx = false := by decide

/-- Either orientation. -/
example : occursClash registry [Constraint.eqTerm (sencP (mv 0) (mv 1)) (mv 0)] = true := by
  decide

/-- **A destructor undoes the constructor**: `?0 = sdec(senc(?0, ?1), ?1)` holds for every
`?0`, and the closer declines it. -/
def undoneCtx : Ctx protocolSig :=
  [Constraint.eqTerm (mv 0) (sdecP (sencP (mv 0) (mv 1)) (mv 1))]

example : occursClash registry undoneCtx = false := by decide

example : checkCloserT registry undoneCtx .contra = false := by decide

/-- The equation does hold, at an instance: the two sides have one normal form. -/
example :
    registry.theory.normTerm (.func Fun.sdec [.func Fun.senc [.const "t", .const "k"], .const "k"])
      = registry.theory.normTerm (.const "t") := by decide

/-- The same below the projection of a pair, and with the destructor inside the constructor:
`?0 = senc(sdec(?0, ?1), ?1)` holds at every `?0` that is an encryption under `?1`. -/
example : occursClash registry [Constraint.eqTerm (mv 0) (fstP (pairP (mv 0) (mv 1)))] = false := by
  decide

example :
    occursClash registry [Constraint.eqTerm (mv 0) (sencP (sdecP (mv 0) (mv 1)) (mv 1))]
      = false := by decide

/-- **Through the definitions.**  `?1 = h(?0)`, then `?0 = <?1, 'c'>`: the second equation
resolves to `?0 = <h(?0), 'c'>`. -/
example :
    occursClash registry
      [Constraint.eqTerm (mv 0) (pairP (mv 1) (constP "c")), Constraint.eqTerm (mv 1) (hP (mv 0))]
      = true := by decide

/-- An equation between two metavariables is a definition too: `?0 = ?1`, then `?0 = h(?1)`. -/
example :
    occursClash registry
      [Constraint.eqTerm (mv 0) (hP (mv 1)), Constraint.eqTerm (mv 0) (mv 1)] = true := by decide

/-- **Below a common head**: `<?0, 'a'> = <h(?0), 'a'>` is split at the pair. -/
example :
    occursClash registry
      [Constraint.eqTerm (pairP (mv 0) (constP "a")) (pairP (hP (mv 0)) (constP "a"))]
      = true := by decide

/-- **Not read**: `?1 = h(?0)`, then `?1 = h(h(?0))`.  The second equation resolves to
`h(?0) = h(h(?0))`, neither side of which is a metavariable, and no reduction decomposes an
equation on its resolved sides. -/
example :
    occursClash registry
      [Constraint.eqTerm (mv 1) (hP (hP (mv 0))), Constraint.eqTerm (mv 1) (hP (mv 0))]
      = false := by decide

/-- No occurrence, no clash: `?0 = h(?1)`, and `?0 = ?0`. -/
example : occursClash registry [Constraint.eqTerm (mv 0) (hP (mv 1))] = false := by decide

example : occursClash registry [Constraint.eqTerm (mv 0) (mv 0)] = false := by decide

end Destructors

/-! ## An associative-commutative symbol -/

section AC

open Tamalean.Test.Checker.OpenEquality (sig acReg freeReg)

private def x : sig.GTermPattern := .metaVar ⟨0⟩

private def g : sig.GTermPattern := .const "g"

/-- Under the AC carrier `pair` is argument-wise and `mun` is not. -/
example : occursClash acReg [Constraint.eqTerm x (.func .pair [x, g])] = true := by decide

example : occursClash acReg [Constraint.eqTerm x (.func .mun [x, g])] = false := by decide

/-- One symbol that is not argument-wise on the way is enough to decline. -/
example :
    occursClash acReg [Constraint.eqTerm x (.func .pair [.func .mun [x, g], g])] = false := by
  decide

/-- Under the free theory every symbol is argument-wise. -/
example : occursClash freeReg [Constraint.eqTerm x (.func .mun [x, g])] = true := by decide

end AC

/-! ## A leaf the closer closes

`rclose` closes it by the reflected closer, which the kernel evaluates. -/

open Tamalean.Examples.Minimal.MinimalPSK in
example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt occursCtx → False := by
  rclose

open Tamalean.Examples.Minimal.MinimalPSK in
/-- …and so it is by the closer's soundness, the kernel evaluating the test
(`occursClash_sound`). -/
example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt occursCtx → False :=
  occursClash_sound registry occursCtx (by decide)

end Tamalean.Test.Checker.OccursCheck
