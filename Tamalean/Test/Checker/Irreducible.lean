import Tamalean.Test.Spthy.DHExponent
import Tamalean.Examples.Minimal.Pattern
import Tamalean.Engine.Tactics.LeafAutomation
import Tamalean.Engine.Search.SolvedCheck

/-!
# The normal-form condition, the variants of an exponentiation, and decomposition

Checker-level examples for `Tamalean/Engine/Proof/Constraints/Irreducible.lean`, on the registry
of `spthy/dh_exponent.spthy` (Tamarin's Diffie–Hellman theory under implicit pairing):

1. what `Constraint.irreducible p` means, decided on valuations (`Constraint.holdsB`): the
   instance of `p` under the normal forms of the values is a normal form;
2. the split on the variants of an exponentiation (`Reduction.expVariants`): its five cases, the
   cases the sorts leave out, and what it rejects;
3. decomposition under irreducibility (`Reduction.irreducibleEq`): what it adds, through the
   context's definitions and the open comparison too, and what it rejects;
4. a plan of the two with an explicit leaf for every case (`checkLeafPlan`);
5. the leaves of the search's irreducibility test (`irreducibleClash`), closed in Lean's
   context by `grind_leaf`: an irreducible exponentiation against a term with another head, and
   one whose arguments no normal form has, with the Diffie–Hellman group's lemma set
   (`Tamalean/Theories/DHGroup/Leaves.lean`);
6. the solved check's condition on an irreducible pattern.

`Tamalean/Test/Spthy/DHExponent.lean` has the two lemmas `certify` proves with these.
-/

namespace Tamalean.Test.Checker.Irreducible

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Test.Spthy.DHExponent

set_option maxRecDepth 8000

/-- A term pattern of the model. -/
abbrev Pat := protocolSig.GTermPattern

def mv (k : Nat) : Pat := .metaVar ⟨k⟩
def g : Pat := .concrete (.const "g")
def expP (b e : Pat) : Pat := .func .exp [b, e]
def multP (a b : Pat) : Pat := .func .mult [a, b]
def oneP : Pat := .func .one []
def neutralP : Pat := .func .DH_neutral []
def pairP (a b : Pat) : Pat := .func .pair [a, b]

/-- `?k` is a fresh name. -/
def isFresh (k : Nat) : Constraint protocolSig := .termCondition (.isFresh (mv k))

/-- `a = b`. -/
abbrev eq (a b : Pat) : Constraint protocolSig := Constraint.eqTerm a b

/-! ## 1. The normal-form condition -/

section Meaning

/-- `?0 ↦ ~0`, `?1 ↦ ~1`, `?2 ↦ exp(~0, one)`, which is not a normal form: its normal form is
`~0`. -/
def tv : protocolSig.TermValuation := fun m =>
  match m.val with
  | 0 => .fresh 0
  | 1 => .fresh 1
  | 2 => .func .exp [.fresh 0, .func .one []]
  | _ => .const "c"

def iv : TimeValuation := fun _ => 0

/-- An exponentiation of two names is a normal form. -/
example : (Constraint.irreducible (expP (mv 0) (mv 1))).holdsB registry [] tv iv = true := by
  decide

/-- With the exponent `one` it is not: `exp(b, one) = b`. -/
example : (Constraint.irreducible (expP (mv 0) oneP)).holdsB registry [] tv iv = false := by
  decide

/-- Nor over `DH-neutral`, nor over an exponentiation (the tower law). -/
example : (Constraint.irreducible (expP neutralP (mv 1))).holdsB registry [] tv iv = false := by
  decide

example :
    (Constraint.irreducible (expP (expP (mv 0) (mv 1)) (mv 1))).holdsB registry [] tv iv
      = false := by decide

/-- **The values are normalized first**: `?2`'s value is no normal form, and the condition reads
its normal form `~0`, as every constraint reads a valuation. -/
example : (Constraint.irreducible (expP (mv 2) (mv 1))).holdsB registry [] tv iv = true := by
  decide

/-- A product of two names in one order only: normal forms are sorted, so the condition is about
the pattern as it is written.  The split names such an argument by a metavariable (§2). -/
example :
    ((Constraint.irreducible (multP (mv 0) (mv 1))).holdsB registry [] tv iv,
     (Constraint.irreducible (multP (mv 1) (mv 0))).holdsB registry [] tv iv)
      = (true, false) := by decide

end Meaning

/-! ## 2. The variants of an exponentiation -/

section Variants

/-- `exp(?0, ?1) = ?2`, with nothing known of the three. -/
def openCtx : Ctx protocolSig := [eq (expP (mv 0) (mv 1)) (mv 2)]

/-- **The five cases**, with the new metavariables `?3`, `?4`, `?5`: the exponent is `one`; the
base is `DH-neutral`; the base is the irreducible `exp(?3, ?4)` and the tower collapses to `?3`,
or is the irreducible `exp(?3, ?5)` with `?5 = ?4·?1`; or `exp(?0, ?1)` is irreducible. -/
example :
    checkReduction registry [] openCtx (.expVariants (expP (mv 0) (mv 1)) (mv 2)) = some
      [ [eq (mv 1) oneP, eq (mv 0) (mv 2)] ++ openCtx,
        [eq (mv 0) neutralP, eq neutralP (mv 2)] ++ openCtx,
        [eq (mv 0) (expP (mv 3) (mv 4)), .irreducible (expP (mv 3) (mv 4)),
          eq (multP (mv 4) (mv 1)) oneP, eq (mv 3) (mv 2)] ++ openCtx,
        [eq (mv 0) (expP (mv 3) (mv 4)), .irreducible (expP (mv 3) (mv 4)),
          eq (mv 5) (multP (mv 4) (mv 1)), .irreducible (expP (mv 3) (mv 5)),
          eq (expP (mv 3) (mv 5)) (mv 2)] ++ openCtx,
        [.irreducible (expP (mv 0) (mv 1))] ++ openCtx ] := by decide

/-- The equation may be recorded the other way round. -/
example :
    (checkReduction registry [] [eq (mv 2) (expP (mv 0) (mv 1))]
      (.expVariants (expP (mv 0) (mv 1)) (mv 2))).map (·.length) = some 5 := by decide

/-- **The sorts leave cases out.**  A fresh exponent is not `one`: four cases. -/
example :
    (checkReduction registry [] (isFresh 1 :: openCtx)
      (.expVariants (expP (mv 0) (mv 1)) (mv 2))).map (·.length) = some 4 := by decide

/-- A public name as the base is neither `DH-neutral` nor an exponentiation: two cases, the
exponent `one` and irreducible. -/
example :
    checkReduction registry [] [eq (expP g (mv 1)) (mv 2)] (.expVariants (expP g (mv 1)) (mv 2))
      = some
        [ [eq (mv 1) oneP, eq g (mv 2)] ++ [eq (expP g (mv 1)) (mv 2)],
          [.irreducible (expP g (mv 1))] ++ [eq (expP g (mv 1)) (mv 2)] ] := by decide

/-- An exponentiation of two atoms is irreducible: one case. -/
example :
    checkReduction registry [] [isFresh 1, eq (expP g (mv 1)) (mv 2)]
      (.expVariants (expP g (mv 1)) (mv 2))
      = some [[.irreducible (expP g (mv 1)), isFresh 1, eq (expP g (mv 1)) (mv 2)]] := by decide

/-- **An argument that need not evaluate to a normal form is named**: the product `?1·?2` as
the exponent becomes `?7` in the last case, with its equation. -/
example :
    ((checkReduction registry [] [eq (expP g (multP (mv 1) (mv 2))) (mv 3)]
      (.expVariants (expP g (multP (mv 1) (mv 2))) (mv 3))).map (·.getLast?))
      = some (some [.irreducible (expP g (mv 8)), eq (mv 8) (multP (mv 1) (mv 2)),
          eq (expP g (multP (mv 1) (mv 2))) (mv 3)]) := by decide

/-- **The side is read after the context's definitions**: `?0 = ?2` with `?0` defined as
`exp('g', ?1)`. -/
example :
    (checkReduction registry [] [eq (mv 0) (mv 2), eq (mv 0) (expP g (mv 1))]
      (.expVariants (mv 0) (mv 2))).map (·.length) = some 2 := by decide

/-- Rejected: the equation is not the context's. -/
example :
    checkReduction registry [] openCtx (.expVariants (expP (mv 0) (mv 1)) (mv 3)) = none := by
  decide

/-- Rejected: the side is no exponentiation. -/
example :
    checkReduction registry [] [eq (pairP (mv 0) (mv 1)) (mv 2)]
      (.expVariants (pairP (mv 0) (mv 1)) (mv 2)) = none := by decide

/-- Rejected under a carrier that records no symbols of exponentiation (MinimalPSK's). -/
example :
    checkReduction Tamalean.Examples.Minimal.MinimalPSK.registry []
      [Constraint.eqTerm (Tamalean.Examples.Minimal.Pattern.mv 0)
        (Tamalean.Examples.Minimal.Pattern.mv 1)]
      (.expVariants (Tamalean.Examples.Minimal.Pattern.mv 0)
        (Tamalean.Examples.Minimal.Pattern.mv 1)) = none := by decide

end Variants

/-! ## 3. Decomposition under irreducibility -/

section Decomposition

/-- `'g'^?0 = 'g'^?1`, both irreducible. -/
def twoExp : Ctx protocolSig :=
  [.irreducible (expP g (mv 0)), .irreducible (expP g (mv 1)), eq (expP g (mv 0)) (expP g (mv 1))]

/-- **The arguments are equal.**  (The checker's own decomposition refuses the equation:
normalization is not argument-wise at `exp`.) -/
example :
    checkReduction registry [] twoExp
      (.irreducibleEq (expP g (mv 0)) (expP g (mv 1)) (expP g (mv 0)) (expP g (mv 1)))
      = some [[eq g g, eq (mv 0) (mv 1)] ++ twoExp] := by decide

example :
    checkReduction registry [] twoExp (.decomposeTermEq (expP g (mv 0)) (expP g (mv 1))) = none := by
  decide

/-- **Through the definitions and the tower law**: the side `exp(?2, ?1)`, with `?2` defined as
`exp(?3, ?4)`, denotes the irreducible `exp(?3, ?5)`, with `?5` defined as `?4·?1`: the fourth
case of the variants, read back. -/
def towerCtx : Ctx protocolSig :=
  [.irreducible (expP (mv 3) (mv 5)), .irreducible (expP g (mv 6)),
    eq (mv 5) (multP (mv 4) (mv 1)), eq (mv 2) (expP (mv 3) (mv 4)),
    eq (expP (mv 2) (mv 1)) (expP g (mv 6))]

example :
    checkReduction registry [] towerCtx
      (.irreducibleEq (expP (mv 2) (mv 1)) (expP g (mv 6)) (expP (mv 3) (mv 5)) (expP g (mv 6)))
      = some [[eq (mv 3) g, eq (mv 5) (mv 6)] ++ towerCtx] := by decide

/-- At any symbol: two irreducible pairs. -/
example :
    (checkReduction registry []
      [.irreducible (pairP (mv 0) (mv 1)), .irreducible (pairP (mv 2) (mv 3)),
        eq (pairP (mv 0) (mv 1)) (pairP (mv 2) (mv 3))]
      (.irreducibleEq (pairP (mv 0) (mv 1)) (pairP (mv 2) (mv 3)) (pairP (mv 0) (mv 1))
        (pairP (mv 2) (mv 3)))).map (·.map (·.take 2))
      = some [[eq (mv 0) (mv 2), eq (mv 1) (mv 3)]] := by decide

/-- Rejected: one side is not said to be irreducible.  (`'g'^?0 = 'g'^?1` has the solution
`?0 = ?1` only, but `exp(?2, ?0) = 'g'^?1` has others.) -/
example :
    checkReduction registry []
      [.irreducible (expP g (mv 1)), eq (expP (mv 2) (mv 0)) (expP g (mv 1))]
      (.irreducibleEq (expP (mv 2) (mv 0)) (expP g (mv 1)) (expP (mv 2) (mv 0)) (expP g (mv 1)))
      = none := by decide

/-- Rejected: the irreducible pattern is not what the side denotes. -/
example :
    checkReduction registry [] (.irreducible (expP g (mv 7)) :: twoExp)
      (.irreducibleEq (expP g (mv 0)) (expP g (mv 1)) (expP g (mv 7)) (expP g (mv 1)))
      = none := by decide

/-- Rejected: applications of two symbols. -/
example :
    checkReduction registry []
      [.irreducible (expP g (mv 0)), .irreducible (pairP (mv 1) (mv 2)),
        eq (expP g (mv 0)) (pairP (mv 1) (mv 2))]
      (.irreducibleEq (expP g (mv 0)) (pairP (mv 1) (mv 2)) (expP g (mv 0)) (pairP (mv 1) (mv 2)))
      = none := by decide

/-- Rejected: the equation is not the context's. -/
example :
    checkReduction registry [] [.irreducible (expP g (mv 0)), .irreducible (expP g (mv 1))]
      (.irreducibleEq (expP g (mv 0)) (expP g (mv 1)) (expP g (mv 0)) (expP g (mv 1)))
      = none := by decide

end Decomposition

/-! ## 4. A plan with an explicit leaf for every case -/

section Plans

/-- `'g'^~0 = 'g'^?1`: the equation a producer of `!Pk(owner, 'g'^e)` leaves. -/
def keyCtx : Ctx protocolSig := [isFresh 0, eq (expP g (mv 0)) (expP g (mv 1))]

/-- The variants of both sides, then the decomposition: three leaves, which the checker returns
as obligations.  The first has `?1 = one` and `'g' = 'g'^~0`; the last has `~0 = ?1`. -/
def keyPlan : LeafPlan protocolSig :=
  .reduce (.expVariants (expP g (mv 0)) (expP g (mv 1)))
    [.reduce (.expVariants (expP g (mv 1)) (expP g (mv 0)))
      [.leaf .lean,
       .reduce (.irreducibleEq (expP g (mv 0)) (expP g (mv 1)) (expP g (mv 0)) (expP g (mv 1)))
        [.leaf .lean]]]

example : (checkLeafPlan registry [] {} keyCtx keyPlan).map (·.length) = some 2 := by decide

/-- The last obligation is the context with what the three steps added, the definition
`~0 = ?1` in front. -/
example :
    (checkLeafPlan registry [] {} keyCtx keyPlan).bind (·.getLast?) = some
      ([eq g g, eq (mv 0) (mv 1), .irreducible (expP g (mv 1)), .irreducible (expP g (mv 0))]
        ++ keyCtx) := by decide

/-- A plan with a case missing is rejected: the variants of `'g'^?1` have two. -/
example :
    checkLeafPlan registry [] {} keyCtx
      (.reduce (.expVariants (expP g (mv 0)) (expP g (mv 1)))
        [.reduce (.expVariants (expP g (mv 1)) (expP g (mv 0))) [.leaf .lean]]) = none := by
  decide

end Plans

/-! ## 5. Leaves closed in Lean's context

The search judges these leaves closed by its irreducibility test (`irreducibleClash`), which the
kernel does not run, and `certify` closes them in Lean's context: `grind_leaf` states an
irreducible pattern as the hypothesis that its instance is its own normal form, and `grind`
refutes the leaf by the distinctness of constructor applications or by the Diffie–Hellman
group's lemmas on an irreducible exponentiation. -/

section Leaves

/-- An irreducible exponentiation is no public name. -/
def vsName : Ctx protocolSig := [.irreducible (expP (mv 0) (mv 1)), eq (expP (mv 0) (mv 1)) g]

example : irreducibleClash registry vsName = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt vsName → False := by
  grind_leaf

/-- Nor a fresh name. -/
def vsFresh : Ctx protocolSig :=
  [.irreducible (expP (mv 0) (mv 1)), eq (expP (mv 0) (mv 1)) (mv 2), isFresh 2]

example : irreducibleClash registry vsFresh = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt vsFresh → False := by
  grind_leaf

/-- Nor a pair. -/
def vsPair : Ctx protocolSig :=
  [.irreducible (expP (mv 0) (mv 1)), eq (expP (mv 0) (mv 1)) (pairP (mv 2) (mv 3))]

example : irreducibleClash registry vsPair = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt vsPair → False := by
  grind_leaf

/-- Nor `DH-neutral`. -/
def vsNeutral : Ctx protocolSig :=
  [.irreducible (expP (mv 0) (mv 1)), eq neutralP (expP (mv 0) (mv 1))]

example : irreducibleClash registry vsNeutral = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt vsNeutral → False := by
  grind_leaf

/-- Its exponent is not `one`. -/
def expOne : Ctx protocolSig := [.irreducible (expP (mv 0) (mv 1)), eq (mv 1) oneP]

example : irreducibleClash registry expOne = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt expOne → False := by
  grind_leaf

/-- Its base is not `DH-neutral`. -/
def baseNeutral : Ctx protocolSig := [.irreducible (expP (mv 0) (mv 1)), eq (mv 0) neutralP]

example : irreducibleClash registry baseNeutral = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt baseNeutral → False := by
  grind_leaf

/-- Its base is no irreducible exponentiation: the third case of the variants, when the tower
collapses onto an exponentiation. -/
def baseExp : Ctx protocolSig :=
  [.irreducible (expP (mv 0) (mv 1)), .irreducible (expP g (mv 2)), eq (mv 0) (expP g (mv 2))]

example : irreducibleClash registry baseExp = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt baseExp → False := by
  grind_leaf

/-- **A context the test leaves open**: two irreducible exponentiations may be equal. -/
example :
    irreducibleClash registry
      [.irreducible (expP (mv 0) (mv 1)), .irreducible (expP (mv 2) (mv 3)),
        eq (expP (mv 0) (mv 1)) (expP (mv 2) (mv 3))] = false := by decide

/-- A context without an irreducible pattern is none of its business. -/
example : irreducibleClash registry openCtx = false := by decide

end Leaves

/-! ## 6. The solved check

A leaf with an irreducible pattern is solved only if the pattern's instance is a normal form
under the values the leaf's definitions give its variables, normalized, with a name for each
variable they leave open: the trace the construction builds gives such names
(`SolvedForm.firstFailure`, the condition on equations and sorts). -/

section Solved

open Tamalean.Core.Refutation.SolvedForm

-- an exponentiation of two open variables is a normal form over names
#guard (firstFailure registry {} [] [.irreducible (expP (mv 0) (mv 1))] {}).isNone

-- with its exponent defined as `one` it is not
#guard firstFailure registry {} [] [.irreducible (expP (mv 0) (mv 1)), eq (mv 1) oneP] {}
  matches some (.reducible _)

-- an exponent defined as a product has the product's normal form as its value, whatever the
-- order the definition writes it in
#guard (firstFailure registry {} []
  [.irreducible (expP (mv 0) (mv 1)), eq (mv 1) (multP (mv 3) (mv 2))] {}).isNone

end Solved

/-! ## The axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.checkExpVariantsReduction_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkExpVariantsReduction_sound

/--
info: 'Tamalean.Core.Refutation.Checker.checkIrreducibleEqReduction_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkIrreducibleEqReduction_sound

/--
info: 'Tamalean.Theories.DHGroup.top_expVariants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Theories.DHGroup.top_expVariants

end Tamalean.Test.Checker.Irreducible
