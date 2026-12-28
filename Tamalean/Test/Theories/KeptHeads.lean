module

public import Tamalean.Examples.HEncMonoid.Model
public import Tamalean.Examples.UserTheory.Model

/-!
# Theory symbols whose application keeps its head

A rewrite theory's shape-safe symbols (`RTheory.shapeSafe`, proved by its `gated`) keep their head:
the normal form of `f(t₁, …, tₙ)` is an application of `f` (`GatedShape.keepsHead`).  The model's
carrier takes them as its heads kept (`GTheory.keepsHead`), and the leaf closer reads them
(`Refutation.Checker.sortedClash`) at the declared arity.  Of the homomorphic tally's symbols, all but
`padd`, `hadd` and `hdec` are; in pure AC without a unit (`RTheory.ofAC`), as the comb example's,
every symbol is.

What is checked here, by the kernel:

* a leaf that sorts a ciphertext `henc(?0, pk(?1))` as a public name, or `comb(?0, ?1)` as a fresh
  one, is closed, which it was not when the closer knew only argument-wise heads;
* so is a leaf with an equation of a ciphertext and a name;
* not one that sorts a decryption `hdec(?0, ?1)` as a name, which it may be, nor `comb` applied to
  one argument, outside its declared arity.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.KeptHeads

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation.Checker

/-! ## The homomorphic tally -/

namespace Tally

open Tamalean.Examples.HEncMonoid.HEncTally

abbrev P := protocolSig.GTermPattern

private def mv (n : Nat) : P := .metaVar ⟨n⟩
private def ballot : P := .func Fun.henc [mv 0, .func Fun.pk [mv 1]]

/-- The carrier keeps `henc`, `pk` and the units, not `hdec` nor the sums. -/
example : registry.theory.keepsHead Fun.henc = true ∧ registry.theory.keepsHead Fun.pk = true ∧
    registry.theory.keepsHead Fun.pzero = true ∧ registry.theory.keepsHead Fun.hunit = true ∧
    registry.theory.keepsHead Fun.hdec = false ∧ registry.theory.keepsHead Fun.hadd = false ∧
    registry.theory.keepsHead Fun.padd = false ∧ registry.theory.argwise Fun.henc = false := by
  decide +kernel

/-- **A ballot sorted as a public name**: the leaf is closed. -/
example : sortedClash registry [.termCondition (.isConst ballot)] = true := by decide +kernel

/-- …and through a definition: `?2 = henc(?0, pk(?1))` with `?2` sorted fresh. -/
example : sortedClash registry [.eqTerm (mv 2) ballot, .termCondition (.isFresh (mv 2))] = true :=
  by decide +kernel

/-- **A ballot equal to a name** is no head of it. -/
example : sortedClash registry [.eqTerm ballot (.const "c")] = true := by decide +kernel

/-- **Not a decryption**, which may be the plaintext, a name. -/
example :
    sortedClash registry [.termCondition (.isConst (.func Fun.hdec [mv 0, mv 1]))] = false := by
  decide +kernel

end Tally

/-! ## The comb -/

namespace Comb

open Tamalean.Examples.UserTheory.CombKey

abbrev P := protocolSig.GTermPattern

private def mv (n : Nat) : P := .metaVar ⟨n⟩

/-- **A sum sorted as a fresh name**: the leaf is closed. -/
example :
    sortedClash registry [.termCondition (.isFresh (.func Fun.comb [mv 0, mv 1]))] = true := by
  decide +kernel

/-- **Not outside the declared arity.** -/
example : sortedClash registry [.termCondition (.isFresh (.func Fun.comb [mv 0]))] = false := by
  decide +kernel

end Comb

end Tamalean.Test.Theories.KeptHeads
