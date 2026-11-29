module

public import Tamalean.Test.Spthy.DHExponent
public import Tamalean.Examples.Minimal.Pattern
public import Tamalean.Engine.Tactics.LeafAutomation
public import Tamalean.Engine.Search.SolvedCheck
meta import Tamalean.Test.Spthy.DHExponent
meta import Tamalean.Examples.Minimal.Pattern
meta import Tamalean.Engine.Tactics.LeafAutomation
meta import Tamalean.Engine.Search.SolvedCheck
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# The normal-form condition, the variants of a symbol, and decomposition

Checker-level examples for `Tamalean/Engine/Proof/Constraints/Irreducible.lean`, on the registry
of `spthy/dh_exponent.spthy` (Tamarin's Diffie–Hellman theory under implicit pairing):

1. what `Constraint.irreducible p` means, decided on valuations (`Constraint.holdsB`): the
   instance of `p` under the normal forms of the values is a normal form;
2. the split on the variants of a symbol (`Reduction.variants`), at Diffie–Hellman's table for
   `exp` (`Tamalean.Theories.DHGroup.expVariants`): its five cases, the cases the sorts and the
   heads leave out, the split of an application where it stands, and what it rejects;
3. decomposition under irreducibility (`Reduction.irreducibleEq`): what it adds, through the
   context's definitions and the open comparison too, and what it rejects;
4. a plan of the two with an explicit leaf for every case (`checkLeafPlan`);
5. the leaves of the search's irreducibility test (`irreducibleClash`), closed by its reflected
   closer and, in Lean's context, by `grind_leaf`: an irreducible exponentiation against a term
   with another head, and one whose arguments are those of a variant that rewrites it, with the
   Diffie–Hellman group's lemma set (`Tamalean/Theories/DHGroup/Leaves.lean`);
6. the solved check's condition on an irreducible pattern;
7. a table of variants of a symbol other than `exp`, on a carrier of its own: `fst`, whose
   argument is a pair or whose application is irreducible;
8. the occurs check inside an irreducible exponentiation (§12).

`Tamalean/Test/Spthy/DHExponent.lean` has the two lemmas `certify` proves with these.
-/

public section

namespace Tamalean.Test.Checker.Irreducible

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Test.Spthy.DHExponent

/-- A term pattern of the model. -/
abbrev Pat := protocolSig.GTermPattern

def mv (k : Nat) : Pat := .metaVar ⟨k⟩
def g : Pat := .const "g"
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

/-- No step of the empty trace has a premise, so no premise has a provider; the condition reads
no provider. -/
def π : Nat → Nat → Option (Nat × Nat) := fun _ _ => none

/-- An exponentiation of two names is a normal form. -/
example : (Constraint.irreducible (expP (mv 0) (mv 1))).holdsB registry [] tv iv π = true := by
  decide

/-- With the exponent `one` it is not: `exp(b, one) = b`. -/
example : (Constraint.irreducible (expP (mv 0) oneP)).holdsB registry [] tv iv π = false := by
  decide

/-- Nor over `DH-neutral`, nor over an exponentiation (the tower law). -/
example : (Constraint.irreducible (expP neutralP (mv 1))).holdsB registry [] tv iv π = false := by
  decide

example :
    (Constraint.irreducible (expP (expP (mv 0) (mv 1)) (mv 1))).holdsB registry [] tv iv π
      = false := by decide

/-- **The values are normalized first**: `?2`'s value is no normal form, and the condition reads
its normal form `~0`, as every constraint reads a valuation. -/
example : (Constraint.irreducible (expP (mv 2) (mv 1))).holdsB registry [] tv iv π = true := by
  decide

/-- A product of two names in one order only: normal forms are sorted, so the condition is about
the pattern as it is written.  The split names such an argument by a metavariable (§2). -/
example :
    ((Constraint.irreducible (multP (mv 0) (mv 1))).holdsB registry [] tv iv π,
     (Constraint.irreducible (multP (mv 1) (mv 0))).holdsB registry [] tv iv π)
      = (true, false) := by decide

end Meaning

/-! ## 2. The variants of an exponentiation

The carrier's table for `exp` has five cases, each over metavariables of its own; a split
instantiates them above the context's (`?3` on here), except one that is an argument pattern by
itself, which stands for the argument. -/

section Variants

/-- `exp(?0, ?1) = ?2`, with nothing known of the three. -/
def openCtx : Ctx protocolSig := [eq (expP (mv 0) (mv 1)) (mv 2)]

/-- **The five cases**, with the new metavariables `?3`, `?4`, `?6`: the exponent is `one`; the
base is `DH-neutral`; the base is the irreducible `exp(?3, ?4)` and the tower collapses to `?3`,
or is the irreducible `exp(?3, ?6)` with `?6 = ?1·?4` (in normal form, its factors in the
carrier's order); or `exp(?0, ?1)` is irreducible. -/
example :
    checkReduction registry openCtx (.variants (expP (mv 0) (mv 1)) (mv 2)) = some
      [ [eq (mv 1) oneP, eq (mv 0) (mv 2)] ++ openCtx,
        [eq (mv 0) neutralP, eq neutralP (mv 2)] ++ openCtx,
        [eq (mv 0) (expP (mv 3) (mv 4)), eq (multP (mv 1) (mv 4)) oneP,
          .irreducible (expP (mv 3) (mv 4)), eq (mv 3) (mv 2)] ++ openCtx,
        [eq (mv 0) (expP (mv 3) (mv 4)), eq (mv 6) (multP (mv 1) (mv 4)),
          .irreducible (expP (mv 3) (mv 4)), .irreducible (expP (mv 3) (mv 6)),
          eq (expP (mv 3) (mv 6)) (mv 2)] ++ openCtx,
        [.irreducible (expP (mv 0) (mv 1))] ++ openCtx ] := by decide

/-- The equation may be recorded the other way round. -/
example :
    (checkReduction registry [eq (mv 2) (expP (mv 0) (mv 1))]
      (.variants (expP (mv 0) (mv 1)) (mv 2))).map (·.length) = some 5 := by decide

/-- **The sorts leave cases out.**  A fresh exponent is not `one`: four cases.  (The case's
argument pattern `one` has a head, which a fresh name never has: `variantPruned`.) -/
example :
    (checkReduction registry (isFresh 1 :: openCtx)
      (.variants (expP (mv 0) (mv 1)) (mv 2))).map (·.length) = some 4 := by decide

/-- A public name as the base is neither `DH-neutral` nor an exponentiation: two cases, the
exponent `one` and irreducible. -/
example :
    checkReduction registry [eq (expP g (mv 1)) (mv 2)] (.variants (expP g (mv 1)) (mv 2))
      = some
        [ [eq (mv 1) oneP, eq g (mv 2)] ++ [eq (expP g (mv 1)) (mv 2)],
          [.irreducible (expP g (mv 1))] ++ [eq (expP g (mv 1)) (mv 2)] ] := by decide

/-- An exponentiation of two atoms is irreducible: one case. -/
example :
    checkReduction registry [isFresh 1, eq (expP g (mv 1)) (mv 2)]
      (.variants (expP g (mv 1)) (mv 2))
      = some [[.irreducible (expP g (mv 1)), isFresh 1, eq (expP g (mv 1)) (mv 2)]] := by decide

/-- **An argument that need not evaluate to a normal form is named**: the product `?1·?2` as
the exponent becomes `?5` in the last case, with its equation. -/
example :
    ((checkReduction registry [eq (expP g (multP (mv 1) (mv 2))) (mv 3)]
      (.variants (expP g (multP (mv 1) (mv 2))) (mv 3))).map (·.getLast?))
      = some (some [eq (multP (mv 1) (mv 2)) (mv 5), .irreducible (expP g (mv 5)),
          eq (expP g (mv 5)) (mv 3), eq (expP g (multP (mv 1) (mv 2))) (mv 3)]) := by decide

/-- **The side is read after the context's definitions**: `?0 = ?2` with `?0` defined as
`exp('g', ?1)`. -/
example :
    (checkReduction registry [eq (mv 0) (mv 2), eq (mv 0) (expP g (mv 1))]
      (.variants (mv 0) (mv 2))).map (·.length) = some 2 := by decide

/-- Rejected: the equation is not the context's. -/
example :
    checkReduction registry openCtx (.variants (expP (mv 0) (mv 1)) (mv 3)) = none := by
  decide

/-- Rejected: the side is no exponentiation. -/
example :
    checkReduction registry [eq (pairP (mv 0) (mv 1)) (mv 2)]
      (.variants (pairP (mv 0) (mv 1)) (mv 2)) = none := by decide

/-- Rejected under a carrier with no table of variants (MinimalPSK's). -/
example :
    checkReduction Tamalean.Examples.Minimal.MinimalPSK.registry
      [Constraint.eqTerm (Tamalean.Examples.Minimal.Pattern.mv 0)
        (Tamalean.Examples.Minimal.Pattern.mv 1)]
      (.variants (Tamalean.Examples.Minimal.Pattern.mv 0)
        (Tamalean.Examples.Minimal.Pattern.mv 1)) = none := by decide

/-! ### An application where it stands

The split needs no equation: `variants t t` splits the application `t` where the context has it,
the attacker's knowledge of `exp(?0, ?1)` say, and each case equates `t` with the variant's result
(and, in the case that keeps the application, says only that it is irreducible). -/

/-- `KU(exp(?0, ?1))` logged at `#0`. -/
def knownCtx : Ctx protocolSig := [.observed (.KU (expP (mv 0) (mv 1))) ⟨0⟩]

/-- **The five cases**, each with the equation of its result with the application. -/
example :
    checkReduction registry knownCtx (.variants (expP (mv 0) (mv 1)) (expP (mv 0) (mv 1))) = some
      [ [eq (mv 1) oneP, eq (mv 0) (expP (mv 0) (mv 1))] ++ knownCtx,
        [eq (mv 0) neutralP, eq neutralP (expP (mv 0) (mv 1))] ++ knownCtx,
        [eq (mv 0) (expP (mv 2) (mv 3)), eq (multP (mv 1) (mv 3)) oneP,
          .irreducible (expP (mv 2) (mv 3)), eq (mv 2) (expP (mv 0) (mv 1))] ++ knownCtx,
        [eq (mv 0) (expP (mv 2) (mv 3)), eq (mv 5) (multP (mv 1) (mv 3)),
          .irreducible (expP (mv 2) (mv 3)), .irreducible (expP (mv 2) (mv 5)),
          eq (expP (mv 2) (mv 5)) (expP (mv 0) (mv 1))] ++ knownCtx,
        [.irreducible (expP (mv 0) (mv 1))] ++ knownCtx ] := by decide

/-- **One case where the sorts leave one**: `'g'^?1` with `?1` a fresh name is irreducible, and
the split says nothing more. -/
example :
    checkReduction registry [isFresh 1, .observed (.KU (expP g (mv 1))) ⟨0⟩]
      (.variants (expP g (mv 1)) (expP g (mv 1)))
      = some [[.irreducible (expP g (mv 1)), isFresh 1, .observed (.KU (expP g (mv 1))) ⟨0⟩]] := by
  decide

/-- The test that the table leaves an application one case, its own (`oneCase`), which the search
reads to leave such an application unsplit: `'g'^?1` with `?1` fresh; not where the exponent may
be `one`, nor where the base may be `DH-neutral` or an exponentiation. -/
example :
    (oneCase registry.theory [⟨1⟩] .exp [g, mv 1], oneCase registry.theory [] .exp [g, mv 1],
      oneCase registry.theory [⟨1⟩] .exp [mv 0, mv 1],
      oneCase registry.theory [⟨1⟩] .exp [expP g (mv 1), mv 2]) = (true, false, false, false) := by
  decide

/-- The test where the exponent is a product: `'g'^(?1·?2)` with `?1` and `?2` fresh names is one
case, the product's degree `2` ruling out the exponent `one` (`unitApart`); not where a factor may
be anything, nor where it is an inverse, `?1·?2⁻¹` having degree `0`. -/
example :
    (oneCase registry.theory [⟨1⟩, ⟨2⟩] .exp [g, .func .mult [mv 1, mv 2]],
      oneCase registry.theory [⟨1⟩] .exp [g, .func .mult [mv 1, mv 2]],
      oneCase registry.theory [⟨1⟩, ⟨2⟩] .exp [g, .func .mult [mv 1, .func .inv [mv 2]]]) =
      (true, false, false) := by
  decide

/-- **The split of `'g'^(?1·?2)`** with `?1` and `?2` fresh names has one case, which keeps the
application: none for an exponent `one`. -/
example :
    (checkReduction registry [isFresh 1, isFresh 2,
        .observed (.KU (expP g (.func .mult [mv 1, mv 2]))) ⟨0⟩]
      (.variants (expP g (.func .mult [mv 1, mv 2])) (expP g (.func .mult [mv 1, mv 2])))).map
      (·.length) = some 1 := by
  decide

/-- Rejected: two patterns with no equation between them. -/
example : checkReduction registry knownCtx (.variants (expP (mv 0) (mv 1)) (mv 2)) = none := by
  decide

end Variants

/-! ## 3. Decomposition under irreducibility -/

section Decomposition

/-- `'g'^?0 = 'g'^?1`, both irreducible. -/
def twoExp : Ctx protocolSig :=
  [.irreducible (expP g (mv 0)), .irreducible (expP g (mv 1)), eq (expP g (mv 0)) (expP g (mv 1))]

/-- **The arguments are equal.**  (The checker's own decomposition refuses the equation:
normalization is not argument-wise at `exp`.) -/
example :
    checkReduction registry twoExp
      (.irreducibleEq (expP g (mv 0)) (expP g (mv 1)) (expP g (mv 0)) (expP g (mv 1)))
      = some [[eq g g, eq (mv 0) (mv 1)] ++ twoExp] := by decide

example :
    checkReduction registry twoExp (.decomposeTermEq (expP g (mv 0)) (expP g (mv 1))) = none := by
  decide

/-- **Through the definitions and the tower law**: the side `exp(?2, ?1)`, with `?2` defined as
`exp(?3, ?4)`, denotes the irreducible `exp(?3, ?5)`, with `?5` defined as `?4·?1`: the fourth
case of the variants, read back. -/
def towerCtx : Ctx protocolSig :=
  [.irreducible (expP (mv 3) (mv 5)), .irreducible (expP g (mv 6)),
    eq (mv 5) (multP (mv 4) (mv 1)), eq (mv 2) (expP (mv 3) (mv 4)),
    eq (expP (mv 2) (mv 1)) (expP g (mv 6))]

example :
    checkReduction registry towerCtx
      (.irreducibleEq (expP (mv 2) (mv 1)) (expP g (mv 6)) (expP (mv 3) (mv 5)) (expP g (mv 6)))
      = some [[eq (mv 3) g, eq (mv 5) (mv 6)] ++ towerCtx] := by decide

/-- At any symbol: two irreducible pairs. -/
example :
    (checkReduction registry
      [.irreducible (pairP (mv 0) (mv 1)), .irreducible (pairP (mv 2) (mv 3)),
        eq (pairP (mv 0) (mv 1)) (pairP (mv 2) (mv 3))]
      (.irreducibleEq (pairP (mv 0) (mv 1)) (pairP (mv 2) (mv 3)) (pairP (mv 0) (mv 1))
        (pairP (mv 2) (mv 3)))).map (·.map (·.take 2))
      = some [[eq (mv 0) (mv 2), eq (mv 1) (mv 3)]] := by decide

/-- Rejected: one side is not said to be irreducible.  (`'g'^?0 = 'g'^?1` has the solution
`?0 = ?1` only, but `exp(?2, ?0) = 'g'^?1` has others.) -/
example :
    checkReduction registry
      [.irreducible (expP g (mv 1)), eq (expP (mv 2) (mv 0)) (expP g (mv 1))]
      (.irreducibleEq (expP (mv 2) (mv 0)) (expP g (mv 1)) (expP (mv 2) (mv 0)) (expP g (mv 1)))
      = none := by decide

/-- Rejected: the irreducible pattern is not what the side denotes. -/
example :
    checkReduction registry (.irreducible (expP g (mv 7)) :: twoExp)
      (.irreducibleEq (expP g (mv 0)) (expP g (mv 1)) (expP g (mv 7)) (expP g (mv 1)))
      = none := by decide

/-- Rejected: applications of two symbols. -/
example :
    checkReduction registry
      [.irreducible (expP g (mv 0)), .irreducible (pairP (mv 1) (mv 2)),
        eq (expP g (mv 0)) (pairP (mv 1) (mv 2))]
      (.irreducibleEq (expP g (mv 0)) (pairP (mv 1) (mv 2)) (expP g (mv 0)) (pairP (mv 1) (mv 2)))
      = none := by decide

/-- Rejected: the equation is not the context's. -/
example :
    checkReduction registry [.irreducible (expP g (mv 0)), .irreducible (expP g (mv 1))]
      (.irreducibleEq (expP g (mv 0)) (expP g (mv 1)) (expP g (mv 0)) (expP g (mv 1)))
      = none := by decide

/-- **A side irreducible by the sorts of its arguments**: `'g'^(?1·?2)` with `?1` and `?2` fresh
names is a normal form at its root, the table leaving it one case (`normalAt`), so it decomposes
against the irreducible `?3^?4` with no condition of its own; not where a factor may be anything,
nor where the pattern is not the side itself. -/
example :
    ((checkReduction registry
      [.irreducible (expP (mv 3) (mv 4)), isFresh 1, isFresh 2,
        eq (expP g (multP (mv 1) (mv 2))) (expP (mv 3) (mv 4))]
      (.irreducibleEq (expP g (multP (mv 1) (mv 2))) (expP (mv 3) (mv 4))
        (expP g (multP (mv 1) (mv 2))) (expP (mv 3) (mv 4)))).map (·.map (·.take 2)),
    checkReduction registry
      [.irreducible (expP (mv 3) (mv 4)), isFresh 1,
        eq (expP g (multP (mv 1) (mv 2))) (expP (mv 3) (mv 4))]
      (.irreducibleEq (expP g (multP (mv 1) (mv 2))) (expP (mv 3) (mv 4))
        (expP g (multP (mv 1) (mv 2))) (expP (mv 3) (mv 4))),
    checkReduction registry
      [.irreducible (expP (mv 3) (mv 4)), isFresh 1, isFresh 2,
        eq (expP g (multP (mv 1) (mv 2))) (expP (mv 3) (mv 4))]
      (.irreducibleEq (expP g (multP (mv 1) (mv 2))) (expP (mv 3) (mv 4))
        (expP g (multP (mv 2) (mv 1))) (expP (mv 3) (mv 4)))) =
    (some [[eq g (mv 3), eq (multP (mv 1) (mv 2)) (mv 4)]], none, none) := by decide

end Decomposition

/-! ## 4. A plan with an explicit leaf for every case -/

section Plans

/-- `'g'^~0 = 'g'^?1`: the equation a producer of `!Pk(owner, 'g'^e)` leaves. -/
def keyCtx : Ctx protocolSig := [isFresh 0, eq (expP g (mv 0)) (expP g (mv 1))]

/-- The variants of both sides, then the decomposition: three leaves, which the checker returns
as obligations.  The first has `?1 = one` and `'g' = 'g'^~0`; the last has `~0 = ?1`. -/
def keyPlan : LeafPlan protocolSig :=
  .reduce (.variants (expP g (mv 0)) (expP g (mv 1)))
    [.reduce (.variants (expP g (mv 1)) (expP g (mv 0)))
      [.leaf .lean,
       .reduce (.irreducibleEq (expP g (mv 0)) (expP g (mv 1)) (expP g (mv 0)) (expP g (mv 1)))
        [.leaf .lean]]]

example : (checkLeafPlan registry {} keyCtx keyPlan).map (·.length) = some 2 := by decide

/-- The last obligation is the context with what the three steps added, the definition
`~0 = ?1` in front. -/
example :
    (checkLeafPlan registry {} keyCtx keyPlan).bind (·.getLast?) = some
      ([eq g g, eq (mv 0) (mv 1), .irreducible (expP g (mv 1)), .irreducible (expP g (mv 0))]
        ++ keyCtx) := by decide

/-- A plan with a case missing is rejected: the variants of `'g'^?1` have two. -/
example :
    checkLeafPlan registry {} keyCtx
      (.reduce (.variants (expP g (mv 0)) (expP g (mv 1)))
        [.reduce (.variants (expP g (mv 1)) (expP g (mv 0))) [.leaf .lean]]) = none := by
  decide

end Plans

/-! ## 5. The leaves of the irreducibility test

The search judges these leaves closed by its irreducibility test (`irreducibleClash`), and
`certify` closes them by its reflected closer (`NamedCloser.irreducible`), which the kernel
evaluates, sound by the laws of the carrier's tables (`irreducibleClash_sound`).  Lean's context
closes them too: `grind_leaf` states an irreducible pattern as the hypothesis that its instance is
its own normal form, and `grind` refutes the leaf by the distinctness of constructor applications
or by the Diffie–Hellman group's lemmas on an irreducible exponentiation. -/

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

/-- Its base is no irreducible exponentiation: its arguments are those of the third and the
fourth variant, which rewrite it. -/
def baseExp : Ctx protocolSig :=
  [.irreducible (expP (mv 0) (mv 1)), .irreducible (expP g (mv 2)), eq (mv 0) (expP g (mv 2))]

example : irreducibleClash registry baseExp = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt baseExp → False := by
  grind_leaf

/-- **The kernel's closer**: the test, evaluated by the kernel, and its soundness theorem, by
heads and by the rewriting law of `exp`'s table. -/
example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt vsPair → False :=
  irreducibleClash_sound registry vsPair (by decide)

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt baseExp → False :=
  irreducibleClash_sound registry baseExp (by decide)

/-- **A condition on a metavariable says nothing**, whatever the context's definitions make the
metavariable: the instance of `?0` under normal values is a normal form, so `exp(?1, one)`,
which `?0` is defined as, may be the value of `?0` as well.  The test reads only the conditions
on applications (`irreducibleApps`). -/
example :
    irreducibleClash registry [.irreducible (mv 0), eq (mv 0) (expP (mv 1) oneP)] = false := by
  decide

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
  matches some (.equations (.reducible _))

-- an exponent defined as a product has the product's normal form as its value, whatever the
-- order the definition writes it in
#guard (firstFailure registry {} []
  [.irreducible (expP (mv 0) (mv 1)), eq (mv 1) (multP (mv 3) (mv 2))] {}).isNone

end Solved

/-! ## 7. A table of another symbol

Nothing in the split is about exponentiation: a carrier may record a table for any symbol whose
law it proves.  Here the carrier of `dh_exponent.spthy` is given a table for the destructor
`fst` of implicit pairing, proved from its destructor layer, and the split and the search's test
read it as they read `exp`'s.  (The frontend records no such table: the model's own deconstruction
steps solve its destructor equations.) -/

section OtherSymbol

/-- `fst(x)`. -/
def fstP (x : Pat) : Pat := .func .fst [x]

/-- `fst`'s variants: its argument is a pair, and the application is the pair's first
component; or the application is irreducible. -/
def fstVariants : SymbolVariants protocolSig.toGTermSignature where
  sym := .fst
  arity := 1
  cases :=
    [ { args := [pairP (mv 0) (mv 1)], result := mv 0 },
      { args := [mv 0], normal := [fstP (mv 0)], result := fstP (mv 0) } ]

/-- **The law of `fst`'s table**, for the carrier of `dh_exponent.spthy`: the destructor layer's
rule `fst(<x, y>) = x` applies to the argument, or does not and leaves the application as it is
(`destrTop_of_match`, `destrTop_of_nomatch`). -/
theorem fstVariants_cover : fstVariants.Cover registry.theory.normTerm := by
  intro args hl hargs
  match args, hl with
  | [x], _ =>
  have hx := hargs x (by simp)
  have hr : destructors.ruleFor .fst = some fstAxiom.rule := rfl
  have hn : registry.theory.normTerm =
      Normalization.norm (destrTop (Tamalean.Theories.DHGroup.rtheory theorySymbols) destructors) :=
    rfl
  have happ : registry.theory.normTerm (.func .fst [x]) =
      destrTop (Tamalean.Theories.DHGroup.rtheory theorySymbols) destructors .fst [x] := by
    rw [hn, Normalization.norm_func]
    rw [hn] at hx
    simp [hx]
  cases hm : dmatchList fstAxiom.rule.args [x] [] with
  | some σ =>
      -- the argument is a pair of normal forms
      have hs := dmatchList_sound hm σ (DBind.Extends.refl σ)
      simp only [show fstAxiom.rule.args = [pairP (mv 0) (mv 1)] from rfl, List.map_cons,
        List.map_nil, List.cons.injEq, and_true] at hs
      have hpair : registry.theory.normTerm (pairP (mv 0) (mv 1) |>.eval σ.toVal) =
          (pairP (mv 0) (mv 1)).eval σ.toVal := hs ▸ hx
      have hcomp : ∀ m, m = (⟨0⟩ : TermMetaId) ∨ m = ⟨1⟩ →
          registry.theory.normTerm (σ.toVal m) = σ.toVal m := by
        rw [pairP, GTermPattern.eval_func, registry.theory.argwise_sound _ (by decide)] at hpair
        simp only [mv, List.map_cons, List.map_nil, GTermPattern.eval_metaVar, GTerm.func.injEq,
          List.cons.injEq, true_and, and_true] at hpair
        rintro m (rfl | rfl)
        · exact hpair.1
        · exact hpair.2
      refine ⟨_, List.mem_cons_self .., σ.toVal, fun m hm' => hcomp m (by
        simpa [Variant.metas, Variant.patterns, pairP, mv, or_comm] using hm'), ?_⟩
      refine ⟨by simp [hs, hx], by simp, by simp, ?_⟩
      show registry.theory.normTerm (.func .fst [x]) = registry.theory.normTerm (σ.toVal ⟨0⟩)
      rw [happ, destrTop_of_match _ destructors hr hm, hcomp _ (.inl rfl)]
      rfl
  | none =>
      -- the application is irreducible
      have hirr : registry.theory.normTerm (.func .fst [x]) = .func .fst [x] := by
        rw [happ, destrTop_of_nomatch _ destructors hr hm]
        exact Tamalean.Theories.DHGroup.top_id theorySymbols Fun.fst [x] (by simp)
          (by simp [theorySymbols])
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), fun _ => x,
        fun _ _ => hx, ?_⟩
      refine ⟨by simp [mv, hx], by simp, ?_, rfl⟩
      simp only [List.mem_singleton, forall_eq, fstP, mv, GTermPattern.eval_func, List.map_cons,
        List.map_nil, GTermPattern.eval_metaVar]
      exact hirr

/-- **The rewriting law of `fst`'s table**: `fst` of a pair of normal forms is the pair's first
component (`destrTop_of_match`), which is not the application. -/
theorem fstVariants_rewrites : fstVariants.Rewrites registry.theory.normTerm := by
  have hn : registry.theory.normTerm =
      Normalization.norm (destrTop (Tamalean.Theories.DHGroup.rtheory theorySymbols) destructors) :=
    rfl
  have hr : destructors.ruleFor .fst = some fstAxiom.rule := rfl
  intro c hc hk σ _
  simp only [fstVariants, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · -- the argument is a pair: the first component
    simp only [fstVariants, pairP, mv, List.map_cons, List.map_nil, GTermPattern.eval_func,
      GTermPattern.eval_metaVar, registry.theory.argwise_sound Fun.pair (by decide)]
    generalize ha : registry.theory.normTerm (σ ⟨0⟩) = a
    generalize hb : registry.theory.normTerm (σ ⟨1⟩) = b
    have hna : registry.theory.normTerm a = a := ha ▸ registry.theory.normTerm_idempotent _
    have hnb : registry.theory.normTerm b = b := hb ▸ registry.theory.normTerm_idempotent _
    have hx : registry.theory.normTerm (.func .pair [a, b]) = .func .pair [a, b] := by
      rw [registry.theory.argwise_sound Fun.pair (by decide)]
      simp [hna, hnb]
    have hm : dmatchList fstAxiom.rule.args [.func .pair [a, b]] [] =
        some [(⟨1⟩, b), (⟨0⟩, a)] := rfl
    rw [hn, Normalization.norm_func]
    rw [hn] at hx
    simp only [List.map_cons, List.map_nil, hx]
    rw [destrTop_of_match _ destructors hr hm]
    intro h
    have := congrArg sizeOf h
    simp only [show fstAxiom.rule.rhs = mv 0 from rfl, mv, GTermPattern.eval_metaVar,
      show DBind.toVal [((⟨1⟩ : TermMetaId), b), (⟨0⟩, a)] ⟨0⟩ = a from rfl,
      GTerm.func.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at this
    omega
  · -- `fst(?0)` keeps the application
    simp [Variant.keepsApplication, fstVariants, fstP, mv] at hk

/-- The carrier of `dh_exponent.spthy`, with `fst`'s table of variants as well. -/
def fstTheory : GTheory protocolSig :=
  { registry.theory with
    variants := fstVariants :: registry.theory.variants
    variants_sound := fun V h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨fstVariants_cover, fstVariants_rewrites⟩
      · exact registry.theory.variants_sound V h }

/-- The model's registry over that carrier. -/
def fstRegistry : GRuleRegistry protocolSig := { registry with theory := fstTheory }

/-- `fst(?0) = ?1`. -/
def fstCtx : Ctx protocolSig := [eq (fstP (mv 0)) (mv 1)]

/-- **Two cases**: the argument is the pair `<?2, ?3>` and `?2 = ?1`, or `fst(?0)` is
irreducible. -/
example : checkReduction fstRegistry fstCtx (.variants (fstP (mv 0)) (mv 1)) = some
    [ [eq (mv 0) (pairP (mv 2) (mv 3)), eq (mv 2) (mv 1)] ++ fstCtx,
      [.irreducible (fstP (mv 0))] ++ fstCtx ] := by decide

/-- A fresh name is no pair: one case. -/
example :
    (checkReduction fstRegistry (isFresh 0 :: fstCtx) (.variants (fstP (mv 0)) (mv 1))).map
      (·.length) = some 1 := by decide

/-- Rejected under the model's own carrier, which has no table for `fst`. -/
example : checkReduction registry fstCtx (.variants (fstP (mv 0)) (mv 1)) = none := by decide

/-- The search's test: `fst` of a pair is not irreducible, by the table's first variant; without
the table the test does not know it. -/
example :
    irreducibleClash fstRegistry
      [.irreducible (fstP (mv 0)), eq (mv 0) (pairP (mv 1) (mv 2))] = true := by decide

example :
    irreducibleClash registry
      [.irreducible (fstP (mv 0)), eq (mv 0) (pairP (mv 1) (mv 2))] = false := by decide

end OtherSymbol

/-! ## 8. The reflected closer by heads

The part of the search's irreducibility test that compares heads and sorts is a reflected closer
(`NamedCloser.irreducibleHead`): the kernel evaluates it on a leaf hinted to it, and the leaf
needs no proof in Lean's context.  It decides an irreducible application equated with an
argument-wise application of another symbol, a name the context sorts, a name, or
another irreducible application of another symbol.  It normalizes no term, so it leaves to Lean's
context what only a normal form or a variant decides. -/

section Heads

/-- `inv(x)`. -/
def invP (x : Pat) : Pat := .func .inv [x]

/-- **Accepted**: an irreducible exponentiation against a public name, a fresh name and a pair
(`vsName`, `vsFresh`, `vsPair` above). -/
example : (irreducibleHead registry vsName, irreducibleHead registry vsFresh,
    irreducibleHead registry vsPair) = (true, true, true) := by decide

/-- Against another irreducible application of another symbol. -/
def vsInv : Ctx protocolSig :=
  [.irreducible (expP (mv 0) (mv 1)), .irreducible (invP (mv 2)),
    eq (expP (mv 0) (mv 1)) (invP (mv 2))]

example : irreducibleHead registry vsInv = true := by decide

/-- Through the context's definitions: `?2` is defined as a pair. -/
def vsDefined : Ctx protocolSig :=
  [.irreducible (expP (mv 0) (mv 1)), eq (mv 2) (pairP (mv 3) (mv 4)),
    eq (expP (mv 0) (mv 1)) (mv 2)]

example : irreducibleHead registry vsDefined = true := by decide

/-- A sort condition on the irreducible application itself. -/
example : irreducibleHead registry
    [.irreducible (expP (mv 0) (mv 1)), .termCondition (.isFresh (expP (mv 0) (mv 1)))] =
      true := by decide

/-- `DH-neutral` is a theory symbol, at which the carrier does not normalize argument-wise; it is
a constant, whose normal form the closer reads (`knownHead`), so an irreducible exponentiation
equated with it is refuted (`vsNeutral`).  **Refused**: an exponent defined as `one` is no head of
the irreducible application, and the search's test leaves the leaf in Lean's context (`expOne`
above); a variant that rewrites the application is no comparison of heads either (`baseExp`). -/
example : (irreducibleHead registry vsNeutral, irreducibleHead registry expOne,
    irreducibleHead registry baseExp) = (true, false, false) := by decide

/-- Two irreducible exponentiations may be equal, and a context without an irreducible pattern
is none of the closer's business. -/
example : irreducibleHead registry
    [.irreducible (expP (mv 0) (mv 1)), .irreducible (expP (mv 2) (mv 3)),
      eq (expP (mv 0) (mv 1)) (expP (mv 2) (mv 3))] = false := by decide

example : irreducibleHead registry openCtx = false := by decide

/-- A metavariable under a normal-form condition says nothing of its head: `irreducible ?2` holds
of every value, so it is no irreducible application of `pair`, whatever `?2` is defined as. -/
example : irreducibleHead registry
    [.irreducible (expP (mv 0) (mv 1)), .irreducible (mv 2), eq (mv 2) (expP (mv 3) (mv 4)),
      eq (expP (mv 0) (mv 1)) (mv 2)] = false := by decide

/-- **A plan's leaf hinted to the closer**: the kernel evaluates it on the constraints at the
positions the hint names, both here, and the plan leaves no obligation. -/
example : checkLeafPlan registry {} vsPair (.leaf (.closer .irreducibleHead [0, 1])) = some [] :=
  by decide

example :
    checkLeafPlan registry {} vsNeutral (.leaf (.closer .irreducibleHead [0, 1])) = some [] := by
  decide

/-- A leaf the closer does not close rejects the plan. -/
example : checkLeafPlan registry {} expOne (.leaf (.closer .irreducibleHead [0, 1])) = none :=
  by decide

/-- **What the kernel accepts, no trace realizes**, on every trace (`irreducibleHead_sound`). -/
theorem vsPair_unrealized (dt : GDetailedTrace protocolSig) :
    CtxRealized registry dt vsPair → False :=
  irreducibleHead_sound registry vsPair (by decide)

theorem vsInv_unrealized (dt : GDetailedTrace protocolSig) :
    CtxRealized registry dt vsInv → False :=
  irreducibleHead_sound registry vsInv (by decide)

end Heads

/-! ## 9. Construction nodes in normal form

On the traces normal deduction keeps, a construction at `exp` or at `inv` applies its symbol to
normal forms that it does not rewrite (`NormalApplication`), so the node of such a step concludes
an irreducible application (`Reduction.constructionNormal`).  The model's criteria have normal
deduction, and their evidence names the two symbols.  A construction at `mult` concludes a product
in normal form only up to the arrangement of its factors: its node gets the condition up to that
arrangement (§11). -/

section Constructions

open Tamalean.Core.Refutation.Checker (Node)

/-- The construction rule `ku_g`, as a rule of the registry. -/
def kuRule (f : protocolSig.FunSym) : GLawfulProtocolRule protocolSig :=
  { rule := AttackerRules.kuApplyRule protocolSig f, role := .attacker
    valid := AttackerRules.kuApplyRule_valid protocolSig f }

/-- A node of `ku_g` whose `k`-th argument is `args[k]`. -/
def kuNode (f : protocolSig.FunSym) (args : List Pat) : Node protocolSig :=
  Node.ofSubst (kuRule f) fun m => args.getD m.val (.metaVar m)

/-- The model's criteria and their data. -/
abbrev R := HasRedundancyCriteria.criteria (registry := registry)

/-- **The evidence names `exp` and `inv`.** -/
example : R.checkerData.constructionNormal = [.exp, .inv] := by decide

/-- A step of `ku_inv` that would conclude the irreducible exponentiation `exp(?0, ?1)`. -/
def invConcludesExp : Ctx protocolSig :=
  [.node ⟨0⟩ (kuNode .inv [mv 2]), .irreducible (expP (mv 0) (mv 1)),
    eq (expP (mv 0) (mv 1)) (invP (mv 2))]

/-- **Accepted**: one case, with the node's conclusion marked irreducible. -/
example : checkReductionR registry R.checkerData invConcludesExp (.constructionNormal ⟨0⟩) =
    some [.irreducible (invP (mv 2)) :: invConcludesExp] := by decide

/-- The search's closer by heads then closes the case: an irreducible exponentiation is no
irreducible inverse.  It reads the case's two normal-form conditions and its equation, at the
positions 0, 2 and 3. -/
def invPlan : LeafPlan protocolSig :=
  .reduce (.constructionNormal ⟨0⟩) [.leaf (.closer .irreducibleHead [0, 2, 3])]

example : checkLeafPlan registry R.checkerData invConcludesExp invPlan = some [] := by decide

/-- **What the kernel accepts, no trace the criteria keep realizes** (`checkLeafPlan_sound`). -/
theorem invConcludesExp_unrealized {dt : GDetailedTrace protocolSig}
    (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt) :
    CtxRealized registry dt invConcludesExp → False :=
  checkLeafPlan_sound registry R hv hn invPlan invConcludesExp []
    (by decide) (fun _ h => nomatch h)

/-- At a node of `ku_exp` too. -/
example : checkReductionR registry R.checkerData
    [.node ⟨0⟩ (kuNode .exp [mv 0, mv 1])] (.constructionNormal ⟨0⟩) =
      some [[.irreducible (expP (mv 0) (mv 1)), .node ⟨0⟩ (kuNode .exp [mv 0, mv 1])]] := by
  decide

/-- **Refused**: at a node whose argument patterns may have instances that are no normal forms
under normal values (`mult(?2, ?3)`, which is no normal form in the wrong order); at a slot
without a node; and with the data of no criteria, over every trace, where a construction may
cancel. -/
example : checkReductionR registry R.checkerData
    [.node ⟨0⟩ (kuNode .exp [mv 0, multP (mv 2) (mv 3)])] (.constructionNormal ⟨0⟩) = none := by
  decide

example : checkReductionR registry R.checkerData invConcludesExp (.constructionNormal ⟨1⟩) =
    none := by decide

example : checkReductionR registry {} invConcludesExp (.constructionNormal ⟨0⟩) = none := by
  decide

end Constructions

/-! ## 10. A goal in normal form at a use

A source table's entry for `exp` has the goal `KU(exp(?0, ?1))` with `irreducible (exp(?0, ?1))`
(`Search.tableGoals`).  At a use, the condition on a case's pattern is renamed with the use's
patterns.  A metavariable of the goal under the goal's own condition renames safely whatever its
pattern is where the using context has the goal's condition as written (`SourceEntry.normalMetas`,
`knownMetasAt`): a subterm of a normal form is a normal form (`GTheory.subtermNormal`).  Where the
context has it only after its definitions, the entry applies too
(`Test/Sources/NormalFormAfterDefinitions.lean`), and the metavariables are not known so. -/

section Renaming

/-- A use where `?1` is a product, `~x·~y`. -/
def productUse : TermMetaId → Pat := fun m =>
  match m.val with
  | 0 => g
  | 1 => multP (mv 7) (mv 8)
  | _ => .metaVar m

/-- The product is no pattern with normal-form instances by its shape, so the renaming is safe only
where `?1` is known: a metavariable under the goal's condition. -/
example : (Constraint.irreducible (expP (mv 0) (mv 1))).renameSafe registry.theory productUse id
    [] = false := by decide

example : (Constraint.irreducible (expP (mv 0) (mv 1))).renameSafe registry.theory productUse id
    [⟨0⟩, ⟨1⟩] = true := by decide

/-- The goal of `exp`'s entry, and its metavariables under its condition. -/
def expGoal : Ctx protocolSig := Search.bareGoal (expP (mv 0) (mv 1)) (normal := true)

example : expGoal = [Constraint.observed (.KU (expP (mv 0) (mv 1))) ⟨0⟩,
    .irreducible (expP (mv 0) (mv 1))] := by decide

example : (SourceEntry.normalMetas { goal := expGoal, plan := .leaf .lean, leaves := [] }) =
    [⟨0⟩, ⟨1⟩] := by decide

/-- **The table's goals**: `exp` gets the condition, `mult` and `inv` get no entry, and `pair`,
which the criteria split eagerly, none either. -/
example : Search.tableGoals registry.theory R.checkerData =
    [expGoal, Search.bareGoal (mv 0) (fresh := true)] := by decide

end Renaming

/-! ## 11. The normal-form condition up to the arrangement of AC factors

The normal form of a product of two normal forms in which nothing cancels is a product of the
same factors, sorted (`DHCarrier.normal_mult`): `mult(~1, ~0)` normalizes to `mult(~0, ~1)`.  So it
is no normal form (§1), but it meets the condition that ignores the order and the bracketing of
the factors (`Constraint.irreducibleAC`, Tamarin's condition N1, which holds modulo AC): its normal
form is its canonical arrangement (`GTheory.acCanon`, the AC engine at `mult`).  On the traces
normal deduction keeps, a construction at `mult` concludes such a product, so its node gets the
condition (`Reduction.constructionNormal`), and the closer by heads reads it: the case of the
`exp` entry in which the attacker built the exponentiation as a product is refuted by heads. -/

section AC

/-- **What the condition means**, decided on valuations: the product of `~1` and `~0` meets it in
either order, where only one order is a normal form (§1). -/
example :
    ((Constraint.irreducibleAC (multP (mv 0) (mv 1))).holdsB registry [] tv iv π,
     (Constraint.irreducibleAC (multP (mv 1) (mv 0))).holdsB registry [] tv iv π)
      = (true, true) := by decide

/-- A product that cancels does not meet it, `~0 · ~0⁻¹` is `one`; nor does a product of two
inverses, whose normal form has one inverse, `(~0 · ~1)⁻¹`, where the product has two. -/
example :
    ((Constraint.irreducibleAC (multP (mv 0) (invP (mv 0)))).holdsB registry [] tv iv π,
     (Constraint.irreducibleAC (multP (invP (mv 0)) (invP (mv 1)))).holdsB registry [] tv iv π)
      = (false, false) := by decide

/-- A product the condition says is irreducible up to the arrangement of its factors, equated with
the irreducible exponentiation `exp(?0, ?1)`: the normal form of the one is a product, of the
other an exponentiation. -/
def multVsExp : Ctx protocolSig :=
  [.irreducible (expP (mv 0) (mv 1)), .irreducibleAC (multP (mv 2) (mv 3)),
    eq (expP (mv 0) (mv 1)) (multP (mv 2) (mv 3))]

/-- **The closer by heads reads the condition**: against an irreducible exponentiation, a pair,
and a name the context sorts fresh. -/
example : (irreducibleHead registry multVsExp,
    irreducibleHead registry
      [.irreducibleAC (multP (mv 2) (mv 3)), eq (multP (mv 2) (mv 3)) (pairP (mv 0) (mv 1))],
    irreducibleHead registry
      [.irreducibleAC (multP (mv 2) (mv 3)), isFresh 0, eq (multP (mv 2) (mv 3)) (mv 0)]) =
    (true, true, true) := by decide

/-- **Refused**: two such products may be equal; and a condition on a metavariable says nothing of
its head. -/
example : (irreducibleHead registry
      [.irreducibleAC (multP (mv 0) (mv 1)), .irreducibleAC (multP (mv 2) (mv 3)),
        eq (multP (mv 0) (mv 1)) (multP (mv 2) (mv 3))],
    irreducibleHead registry
      [.irreducible (expP (mv 0) (mv 1)), .irreducibleAC (mv 2),
        eq (expP (mv 0) (mv 1)) (mv 2)]) = (false, false) := by decide

/-- The search's irreducibility test reads the condition through the closer by heads. -/
example : irreducibleClash registry multVsExp = true := by decide

theorem multVsExp_unrealized (dt : GDetailedTrace protocolSig) :
    CtxRealized registry dt multVsExp → False :=
  irreducibleHead_sound registry multVsExp (by decide)

/-- **Decomposition does not read it**: two products irreducible up to the arrangement of their
factors are equal with their arguments swapped, `mult(a, b) = mult(b, a)`. -/
example : checkReduction registry
    [.irreducibleAC (multP (mv 0) (mv 1)), .irreducibleAC (multP (mv 2) (mv 3)),
      eq (multP (mv 0) (mv 1)) (multP (mv 2) (mv 3))]
    (.irreducibleEq (multP (mv 0) (mv 1)) (multP (mv 2) (mv 3)) (multP (mv 0) (mv 1))
      (multP (mv 2) (mv 3))) = none := by decide

/-- **The evidence names `mult`** for the condition up to the arrangement of the factors. -/
example : R.checkerData.constructionNormalAC = [.mult] := by decide

/-- A step of `ku_mult` that would conclude the irreducible exponentiation `exp(?0, ?1)`. -/
def multConcludesExp : Ctx protocolSig :=
  [.node ⟨0⟩ (kuNode .mult [mv 2, mv 3]), .irreducible (expP (mv 0) (mv 1)),
    eq (expP (mv 0) (mv 1)) (multP (mv 2) (mv 3))]

/-- **Accepted**: one case, with the node's conclusion irreducible up to the arrangement of its
factors. -/
example : checkReductionR registry R.checkerData multConcludesExp (.constructionNormal ⟨0⟩) =
    some [.irreducibleAC (multP (mv 2) (mv 3)) :: multConcludesExp] := by decide

/-- The closer by heads then closes the case: an irreducible exponentiation is no product. -/
def multPlan : LeafPlan protocolSig :=
  .reduce (.constructionNormal ⟨0⟩) [.leaf (.closer .irreducibleHead [0, 2, 3])]

example : checkLeafPlan registry R.checkerData multConcludesExp multPlan = some [] := by decide

/-- **What the kernel accepts, no trace the criteria keep realizes** (`checkLeafPlan_sound`). -/
theorem multConcludesExp_unrealized {dt : GDetailedTrace protocolSig}
    (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt) :
    CtxRealized registry dt multConcludesExp → False :=
  checkLeafPlan_sound registry R hv hn multPlan multConcludesExp []
    (by decide) (fun _ h => nomatch h)

/-- **Refused**: at a node of `ku_mult` whose argument is a product, which may be no normal form,
and with the data of no criteria. -/
example : checkReductionR registry R.checkerData
    [.node ⟨0⟩ (kuNode .mult [multP (mv 2) (mv 3), mv 1])] (.constructionNormal ⟨0⟩) = none := by
  decide

example : checkReductionR registry {} multConcludesExp (.constructionNormal ⟨0⟩) = none := by
  decide

/-- **The renaming at a use** reads the condition as it reads `irreducible` (§10). -/
example :
    ((Constraint.irreducibleAC (multP (mv 0) (mv 1))).renameSafe registry.theory productUse id [],
     (Constraint.irreducibleAC (multP (mv 0) (mv 1))).renameSafe registry.theory productUse id
        [⟨0⟩, ⟨1⟩]) = (false, true) := by decide

/-- **Over the free carrier**, whose canonicalization is the identity, the condition is the
normal-form condition itself (`irreducibleAC_free_iff`). -/
example (p : protocolSig.GTermPattern) (tv : protocolSig.TermValuation) :
    IrreducibleAC (GTheory.free protocolSig) p tv ↔ Irreducible (GTheory.free protocolSig) p tv :=
  irreducibleAC_free_iff p tv

end AC

/-! ## 12. The occurs check inside an irreducible application

`'g'^?0 = ?0` under the condition that `'g'^?0` is irreducible: the normal form of the left side is
`exp` over the normal forms of `'g'` and of `?0`'s value, which is larger than that value, so the
equation has no solution.  `exp` is no symbol at which the carrier normalizes argument-wise, so
the occurs check finds the clash only through the condition (`occursClash`); without it the
equation is no clash it reads. -/

section Occurs

/-- `'g'^?0` irreducible, and equal to `?0`. -/
def occursExp : Ctx protocolSig := [.irreducible (expP g (mv 0)), eq (expP g (mv 0)) (mv 0)]

example : occursClash registry occursExp = true := by decide

/-- The reflected closer reads it. -/
example : NamedCloser.occurs.check registry {} occursExp = true := by decide

/-- Without the condition, the closer does not look inside `exp`. -/
example : occursClash registry [eq (expP g (mv 0)) (mv 0)] = false := by decide

/-- Nor where the condition is on another application. -/
example :
    occursClash registry [.irreducible (expP g (mv 1)), eq (expP g (mv 0)) (mv 0)] = false := by
  decide

/-- Below an argument-wise symbol and the irreducible application: `?0 = <'g'^?0, 'c'>`. -/
example : occursClash registry
    [.irreducible (expP g (mv 0)), eq (mv 0) (pairP (expP g (mv 0)) (.const "c"))] = true := by
  decide

end Occurs

/-! ## The axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.checkVariantsReduction_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms checkVariantsReduction_sound

/--
info: 'Tamalean.Core.Refutation.Checker.checkIrreducibleEqReduction_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms checkIrreducibleEqReduction_sound

/--
info: 'Tamalean.Theories.DHGroup.top_expVariants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Theories.DHGroup.top_expVariants

/--
info: 'Tamalean.Test.Checker.Irreducible.fstVariants_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fstVariants_cover

/--
info: 'Tamalean.Core.Refutation.Checker.irreducibleHead_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms irreducibleHead_sound

/--
info: 'Tamalean.Core.Refutation.Checker.constructionNormal_extends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms constructionNormal_extends

/--
info: 'Tamalean.Core.Refutation.Checker.SourceEntry.covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SourceEntry.covers

/--
info: 'Tamalean.Theories.DHGroup.DHCarrier.normal_mult_acCanon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Theories.DHGroup.DHCarrier.normal_mult_acCanon

/--
info: 'Tamalean.Core.AC.acNorm_head' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.AC.acNorm_head

/--
info: 'Tamalean.Core.Refutation.Checker.Irreducible.irreducibleAC' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Irreducible.irreducibleAC

/--
info: 'Tamalean.Test.Checker.Irreducible.multVsExp_unrealized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms multVsExp_unrealized

/--
info: 'Tamalean.Test.Checker.Irreducible.multConcludesExp_unrealized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multConcludesExp_unrealized

/--
info: 'Tamalean.Test.Checker.Irreducible.vsPair_unrealized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms vsPair_unrealized

/--
info: 'Tamalean.Test.Checker.Irreducible.invConcludesExp_unrealized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invConcludesExp_unrealized

end Tamalean.Test.Checker.Irreducible
