module

public import Tamalean.Examples.DHModule.Model
meta import Tamalean.Examples.DHModule.Model
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The additive module: a tower of exponentiations is apart from other heads, with a sink

Over `diffie-hellman-additive` `exp` is a tower head whose towers over a name normalize to the
name, to an exponentiation of it, or to `DH_neutral` (`exp(a, DH_zero)`).  The carrier records
`exp` as a tower head with the sink `DH_neutral` (`RTheory.towerHead`, `RTheory.towerSinks`), and
its clash test separates such a tower from a free constructor such as `pair` or `format`, and from
a name (`GTermPattern.towerApart`).  The sink changes two cases from plain Diffie–Hellman: a tower
is **not** apart from `DH_neutral`, nor from a tower over another name, since both may be
`DH_neutral`.

What is checked here, by the kernel:

* `'g'^?0` and `('g'^?0)^?1` clash with a signature, a `format`, a pair, another constant and a
  fresh name, either way round, and below a pair;
* they do **not** clash with `DH_neutral`, with a tower over another name, with `'g'` itself, with
  a metavariable, or with the theory's own symbols (`add`, `mult`, `gmult`); and not where the
  base is a metavariable;
* the axioms of the soundness theorems.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHModuleTowerClash

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DHModule.Dh

abbrev G := protocolSig
abbrev P := G.GTermPattern
abbrev T := registry.theory

private def mv (n : Nat) : P := .metaVar ⟨n⟩
private def g : P := .const "g"
private def expP (b e : P) : P := .func .exp [b, e]
private def signP (m k : P) : P := .func .sign [m, k]
private def pairP (a b : P) : P := .func .pair [a, b]
private def formatP : P := .func .format [mv 2, mv 3, mv 4, mv 5, mv 6]
private def neutralP : P := .func .DH_neutral []

/-- **A tower over `'g'` is apart from the free constructors and other names**, either way
round. -/
example : ∀ p ∈ [expP g (mv 0), expP (expP g (mv 0)) (mv 1)],
    ∀ q ∈ [signP (mv 2) (mv 3), formatP, pairP (mv 2) (mv 3), .const "h", .fresh 7],
    T.clashTerm p q = true ∧ T.clashTerm q p = true := by decide +kernel

/-- **Below a pair too**, where the carrier is argument-wise. -/
example : T.clashTerm (pairP (mv 0) (expP g (mv 1))) (pairP (mv 2) (signP (mv 3) (mv 4))) = true :=
  by decide +kernel

/-- **The sink: a tower over `'g'` is not apart from `DH_neutral` or from a tower over another
name** (both may normalize to `DH_neutral`), nor from what it may equal (`'g'`, a metavariable,
the theory's own symbols). -/
example : ∀ q ∈ [neutralP, expP (.const "h") (mv 5), expP (expP (.const "h") (mv 5)) (mv 6),
      g, mv 5, .func .mult [mv 5, mv 6], .func .add [mv 5, mv 6], .func .gmult [mv 5, mv 6]],
    T.clashTerm (expP g (mv 0)) q = false := by decide +kernel

/-- **Nor where the base is a metavariable**: `?0^?1` is a signature where `?1` is `one`. -/
example : T.clashTerm (expP (mv 0) (mv 1)) (signP (mv 2) (mv 3)) = false := by decide +kernel

/-! ## Axioms -/

/--
info: 'Tamalean.Spec.GTermPattern.towerApart_sound' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms GTermPattern.towerApart_sound

/--
info: 'Tamalean.Metatheory.Theories.DHModule.top_towerTopS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Theories.DHModule.top_towerTopS

end Tamalean.Test.Theories.DHModuleTowerClash
