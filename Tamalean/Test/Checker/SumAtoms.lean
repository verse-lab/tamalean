module

public import Tamalean.Examples.HEncMonoid.Model
meta import Tamalean.Examples.HEncMonoid.Model

/-!
# A name a sum keeps

In the monoid tally (`Tamalean/Examples/HEncMonoid`), `padd` is a sum with the unit `pzero`, and
`hadd` a sum with the unit `hunit` whose ciphertexts under one key merge by adding their
plaintexts.  Neither cancels, so a name among a part's atoms stays:

1. **the chains** the carrier records (`GTheory.sums`): `hadd`, then inside `henc` at the plaintext,
   `padd`; and `padd`;
2. **the closer** (`sumAtomClash`) refutes a sum with the ballot `henc(~v, pk(~s))` equal to
   `henc(pzero, pk(~s))`, and `padd(~v, ?x) = pzero`; it leaves `henc(?y, pk(~s))`, whose plaintext
   may hold `~v`, and a sum whose name is not known to be one.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.SumAtoms

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Examples.HEncMonoid HEncTally

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
private def hadd (a b : Pat) : Pat := .func Fun.hadd [a, b]
private def henc (a b : Pat) : Pat := .func Fun.henc [a, b]
private def padd (a b : Pat) : Pat := .func Fun.padd [a, b]
private def pk (a : Pat) : Pat := .func Fun.pk [a]
private def pzero : Pat := .func Fun.pzero []

/-! ## 1. The chains -/

example : registry.theory.sums.map (·.map fun L => (L.sum, L.unit, L.inner)) =
    [[(Fun.hadd, Fun.hunit, some (Fun.henc, 0)), (Fun.padd, Fun.pzero, none)],
      [(Fun.padd, Fun.pzero, none)]] := by
  decide +kernel

/-! ## 2. The closer -/

/-- The ballot `henc(~v, pk(~s))`. -/
private def ballot : Pat := henc (mv 4) (pk (mv 5))

private def sorted : Ctx S := [isFresh (mv 4), isFresh (mv 5), .last ⟨0⟩]

-- a sum of three parts with the ballot, against a ciphertext of `pzero` under the ballot's key
example : sumAtomClash registry
    (.eqTerm (hadd (hadd (mv 6) (mv 7)) ballot) (henc pzero (pk (mv 5))) :: sorted) = true := by
  decide +kernel

-- the plaintexts of a merge
example : sumAtomClash registry (.eqTerm (padd (mv 4) (mv 6)) pzero :: sorted) = true := by
  decide +kernel

-- the ciphertext's plaintext `?9` may hold `~v`
example : sumAtomClash registry
    (.eqTerm (hadd (mv 6) ballot) (henc (mv 9) (pk (mv 5))) :: sorted) = false := by
  decide +kernel

-- `?7` is not known to be a name
example : sumAtomClash registry [.eqTerm (padd (mv 7) (mv 6)) pzero, .last ⟨0⟩] = false := by
  decide +kernel

end Tamalean.Test.Checker.SumAtoms
