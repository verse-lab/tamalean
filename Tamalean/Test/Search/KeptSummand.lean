module

public import Tamalean.Examples.HEncMonoid.Model
meta import Tamalean.Examples.HEncMonoid.Model

/-!
# A sum whose last part has a kept head

In the monoid tally (`Tamalean/Examples/HEncMonoid`), `hadd` merges `henc` linearly and keeps it
at its arity.  In `vote_counted`, where `hdec`'s rule fires, a sum whose last part is a ballot
equals `henc(pzero, pk(~s))`:

1. **the split is bounded** (`Search.boundedPart`): a part at a head the carrier keeps at its
   arity counts, so the search splits the sum on its table;
2. **the closer by heads reads the arrangement** (`irreducibleHead`): the case that keeps the sum
   writes it irreducible in its canonical order, next to the equation as written, whose other side
   keeps the head `henc` (`knownHead`).

The other cases keep the vote, which `pzero` does not have (`Test/Checker/SumAtoms.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.KeptSummand

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Examples.HEncMonoid HEncTally

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
private def hadd (a b : Pat) : Pat := .func Fun.hadd [a, b]
private def henc (a b : Pat) : Pat := .func Fun.henc [a, b]
private def pk (a : Pat) : Pat := .func Fun.pk [a]
private def pzero : Pat := .func Fun.pzero []

/-- The tags of the moves the search accepts. -/
private def tags (ctx : Ctx S) : List String :=
  (Search.acceptedMoves registry {} ctx {}).map (Search.reductionTag ·.1)

/-- The open leaves of the search from a context with fuel `10`, by the moves of their paths. -/
private def ends (ctx : Ctx S) : List (List String) :=
  match Search.synthPlanE registry {} 10 ctx with
  | .ok _ => []
  | .error ls => ls.map fun l => l.path.map (Search.reductionTag ·.move)

/-- The ballot `henc(~v, pk(~s))`. -/
private def ballot : Pat := henc (mv 4) (pk (mv 5))

/-- A sum with the ballot as its last part decrypts to `pzero`. -/
private def leaf : Ctx S :=
  [isFresh (mv 4), isFresh (mv 5), .eqTerm (hadd (mv 2) ballot) (henc pzero (pk (mv 5))),
    .last ⟨0⟩]

/-! ## 1. The split -/

#guard tags leaf == ["variants"]

/-- Five cases: the unit, a sum on the left, two atoms in order and out of order, and the merge. -/
example : (checkReduction registry leaf
    (.variants (hadd (mv 2) ballot) (henc pzero (pk (mv 5))))).map List.length = some 5 := by
  decide +kernel

/-! ## 2. The case of two atoms out of order

`hadd(?7, ?2)` is irreducible, the equation reads `hadd(?2, ?7)`, and `henc(pzero, pk(?5))` keeps
its head. -/

private def outOfOrder : Ctx S :=
  [.eqTerm ballot (mv 7), .irreducible (hadd (mv 7) (mv 2)),
    .eqTerm (hadd (mv 2) (mv 7)) (henc pzero (pk (mv 5))), isFresh (mv 4), isFresh (mv 5),
    .last ⟨0⟩]

example : irreducibleHead registry outOfOrder = true := by decide +kernel

-- the other cases, a sum of more parts than two and the merge, whose plaintext is a sum with `?4`,
-- keep the name `?4` that `henc(pzero, pk(?5))` does not have (`sumAtomClash`)
#guard ends leaf == []

end Tamalean.Test.Search.KeptSummand
