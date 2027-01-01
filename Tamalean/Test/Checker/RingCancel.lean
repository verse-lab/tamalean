module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHModule
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHModule
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Cancelling a factor of a ring product that is never zero

The carrier's record of its commutative rings (`GTheory.rings`), `Reduction.cancel`
(`Tamalean/Engine/Proof/Checker/GroupMoves.lean`) and the search's move with it
(`Search.ringCancelMoves`), on `Shares`, a model over `diffie-hellman-additive`:

1. **the carrier's record**: the exponents' ring, through the destructor layer of implicit pairing;
2. **the reduction**, by the kernel: `~b·?y = ~a·~b` becomes `?y = ~a`, and a factor whose table
   of variants, at its arguments, has no result headed by the zero cancels too (`'g'^?5`,
   `~1·~2`); a factor that may be zero (an unsorted metavariable, the sum `~1 + ?4`) is not
   cancelled, nor a factor that does not divide a side;
3. **the search**: it cancels a name, a sorted metavariable, and a factor of a sum of monomials or
   of both sides' negations, and leaves a factor that may be zero; it does not factor a sum out
   (`(~1 + ~2)·?0 = (~1 + ~2)·?3`, a limit LIMITATIONS records).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.RingCancel

open Tamalean.Engine.Frontend

tamarin_theory Shares

builtins: diffie-hellman-additive

rule Init:
  [ Fr(~x), In(Y) ] --[ IKey(Y^~x) ]-> [ Out('g'^~x) ]

end

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

open Shares

/-! ## 1. The carrier's record -/

/-- The exponents' ring, with its product and its zero. -/
example : registry.theory.rings.map (fun R => (R.mul, R.zero)) = [(Fun.mult, Fun.DH_zero)] := by
  decide +kernel

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def multP (a b : Pat) : Pat := .func Fun.mult [a, b]
private def addP (a b : Pat) : Pat := .func Fun.add [a, b]
private def negP (a : Pat) : Pat := .func Fun.neg [a]
private def expP (a b : Pat) : Pat := .func Fun.exp [a, b]
private def zeroP : Pat := .func Fun.DH_zero []
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)

/-- `~b·?0 = ~a·~b`, with `~b` and `~a` the sorted `?1` and `?2`. -/
private def shared : Ctx S :=
  [isFresh (mv 1), isFresh (mv 2), eq (multP (mv 1) (mv 0)) (multP (mv 2) (mv 1))]

/-- The same with the names `~1` and `~2`. -/
private def sharedNames : Ctx S := [eq (multP (.fresh 1) (mv 0)) (multP (.fresh 2) (.fresh 1))]

/-- `?3·?0 = ?3·?2`: `?3` may be zero. -/
private def unsorted : Ctx S := [isFresh (mv 2), eq (multP (mv 3) (mv 0)) (multP (mv 3) (mv 2))]

/-- `'g'^?5·?0 = 'g'^?5·~2`: `'g'^?5` is `'g'`, `DH_neutral` or an exponentiation. -/
private def expFactor : Ctx S :=
  [eq (multP (expP (.const "g") (mv 5)) (mv 0)) (multP (expP (.const "g") (mv 5)) (.fresh 2))]

/-- `(~1·~2)·?0 = (~1·~2)·~3`. -/
private def productFactor : Ctx S :=
  [eq (multP (multP (.fresh 1) (.fresh 2)) (mv 0))
    (multP (multP (.fresh 1) (.fresh 2)) (.fresh 3))]

/-- `?6·?0 = ?6·~2`, where the context defines `?6` as `~7`. -/
private def definedFactor : Ctx S :=
  [eq (mv 6) (.fresh 7), eq (multP (mv 6) (mv 0)) (multP (mv 6) (.fresh 2))]

/-- `(~1 + ?4)·?0 = (~1 + ?4)·?3`: the sum is zero at `?4 = neg(~1)`. -/
private def sumFactor : Ctx S :=
  [eq (multP (addP (.fresh 1) (mv 4)) (mv 0)) (multP (addP (.fresh 1) (mv 4)) (mv 3))]

/-- `(~1 + ~2)·?0 = (~1 + ~2)·?3`: the sum is never zero, but no factor of every monomial. -/
private def closedSumFactor : Ctx S :=
  [eq (multP (addP (.fresh 1) (.fresh 2)) (mv 0)) (multP (addP (.fresh 1) (.fresh 2)) (mv 3))]

/-- `neg(~1·?0) = neg(~2·~1)`: `sharedNames` negated on both sides. -/
private def negated : Ctx S :=
  [eq (negP (multP (.fresh 1) (mv 0))) (negP (multP (.fresh 2) (.fresh 1)))]

/-- `~1·?0 + ~1·~2 = ~1·?3`: `~1` divides every monomial. -/
private def sumOfMonomials : Ctx S :=
  [eq (addP (multP (.fresh 1) (mv 0)) (multP (.fresh 1) (.fresh 2))) (multP (.fresh 1) (mv 3))]

/-- `~1·?0 = DH_zero`. -/
private def zeroSide : Ctx S := [eq (multP (.fresh 1) (mv 0)) zeroP]

/-! ## 2. The reduction -/

/-- **Cancelled**: `~b·?0 = ~a·~b` becomes `?0 = ~a`. -/
example : checkReduction registry shared
    (.cancel (multP (mv 1) (mv 0)) (multP (mv 2) (mv 1)) (mv 1) (mv 0) (mv 2)) =
    some [[eq (mv 0) (mv 2), isFresh (mv 1), isFresh (mv 2)]] := by decide +kernel

/-- **Cancelled**: a factor the context defines as a name, and factors whose table of variants, at
their arguments, has no result headed by the zero. -/
example : checkReduction registry definedFactor
    (.cancel (multP (mv 6) (mv 0)) (multP (mv 6) (.fresh 2)) (mv 6) (mv 0) (.fresh 2)) =
    some [[eq (mv 0) (.fresh 2), eq (mv 6) (.fresh 7)]] := by decide +kernel
example : checkReduction registry expFactor
    (.cancel (multP (expP (.const "g") (mv 5)) (mv 0)) (multP (expP (.const "g") (mv 5)) (.fresh 2))
      (expP (.const "g") (mv 5)) (mv 0) (.fresh 2)) = some [[eq (mv 0) (.fresh 2)]] := by
  decide +kernel
example : checkReduction registry productFactor
    (.cancel (multP (multP (.fresh 1) (.fresh 2)) (mv 0))
      (multP (multP (.fresh 1) (.fresh 2)) (.fresh 3)) (multP (.fresh 1) (.fresh 2)) (mv 0)
      (.fresh 3)) = some [[eq (mv 0) (.fresh 3)]] := by
  decide +kernel

/-- **Rejected**: a factor that may be zero, an unsorted metavariable or a sum… -/
example : checkReduction registry unsorted
    (.cancel (multP (mv 3) (mv 0)) (multP (mv 3) (mv 2)) (mv 3) (mv 0) (mv 2)) = none := by
  decide +kernel
example : checkReduction registry sumFactor
    (.cancel (multP (addP (.fresh 1) (mv 4)) (mv 0)) (multP (addP (.fresh 1) (mv 4)) (mv 3))
      (addP (.fresh 1) (mv 4)) (mv 0) (mv 3)) = none := by decide +kernel

/-- …and quotients that are not the sides' (`~b·?0` is not `~a·?0`). -/
example : checkReduction registry shared
    (.cancel (multP (mv 1) (mv 0)) (multP (mv 2) (mv 1)) (mv 2) (mv 0) (mv 1)) = none := by
  decide +kernel

/-! ## 3. The search -/

/-- The tags of the moves the search accepts. -/
private def tags (ctx : Ctx S) : List String :=
  (Search.acceptedMoves registry {} ctx {}).map (Search.reductionTag ·.1)

/-- What the search does from a context with fuel `10`: closed, or the open leaves, each with the
moves on its path (the last one first) and its constraints. -/
private def run (ctx : Ctx S) : String :=
  match Search.synthPlanE registry {} 10 ctx with
  | .ok p => s!"closed: {Search.planRender p}"
  | .error ls => String.intercalate " || " (ls.map fun l =>
      s!"{(l.path.reverse.map (Search.reductionTag ·.move))} {
        l.ctx.map (Search.constraintText Graph.Printer.plain)}")

-- `~b·?0 = ~a·~b`: cancelled, the leaf's one solution
#guard tags shared == ["cancel"]
#guard run shared == "[cancel] [?0 = ?2, isFresh(?1), isFresh(?2)]"
#guard run sharedNames == "[cancel] [?0 = ~2]"
-- both sides negated: cancelled, then solved
#guard run negated == "[solveFor, cancel] [?0 = ~2]"
-- `'g'^?5`, whose table allows no zero, and `~1·~2`, one factor at a time
#guard run expFactor == "[cancel] [?0 = ~2]"
#guard run productFactor == "[cancel, cancel] [?0 = ~3]"
-- `?3·?0 = ?3·?2`: the factor may be zero, no cancellation
#guard !(tags unsorted).contains "cancel"
-- `(~1 + ?4)·?0 = (~1 + ?4)·?3` and `(~1 + ~2)·?0 = (~1 + ~2)·?3`: no factor of every monomial,
-- no move
#guard tags sumFactor == []
#guard tags closedSumFactor == []
-- a factor of every monomial of a sum, and of the product equal to zero
#guard run sumOfMonomials == "[cancel] [add(?0, ~2) = ?3]"
#guard run zeroSide == "[cancel] [?0 = DH_zero()]"

end Tamalean.Test.Checker.RingCancel
